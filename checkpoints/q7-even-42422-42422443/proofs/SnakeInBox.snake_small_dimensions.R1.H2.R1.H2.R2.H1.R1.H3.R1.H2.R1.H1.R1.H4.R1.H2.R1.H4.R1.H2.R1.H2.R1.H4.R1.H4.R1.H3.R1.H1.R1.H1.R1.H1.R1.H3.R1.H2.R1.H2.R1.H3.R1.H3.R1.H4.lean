import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s26917 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136352327729216) (lf 57349) (lf 57349)) (node (lf 1342130966160048162) (lf 846775145363636232) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 5839151175) (lf 6936768489915630878746) (lf 5839151175) (lf 5839151175)) (lf 114852675792889672658288700)) (node (node (lf 1206988891270258692) (lf 9298122867041077215256) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 132504104607919) (lf 806241101328810020) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510338129) (lf 1062937480238186528) (lf 6510338129) (lf 6510338129)) (lf 3178761)) (node (node (lf 51129505521691) (lf 1117002670025932840) (lf 51129505521691) (lf 51129505521691)) (node (lf 8254873627) (lf 630578722004631560) (lf 8254873627) (lf 8254873627)) (node (lf 893035) (lf 1153024867290447932) (lf 893035) (lf 893035)) (lf 3547567)) (node (node (lf 1008911880453062808) (lf 8486466149786613104704) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 35738221944865) (lf 693631313797922828) (lf 35738221944865) (lf 35738221944865)) (lf 2023635) (lf 3441021))) (node (node (node (lf 1335443) (lf 136354475212896) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 806234502648332300) (lf 26941055082509) (lf 26941055082509)) (node (lf 8120967193) (lf 1062934181703106586) (lf 8120967193) (lf 8120967193)) (lf 2089087)) (node (node (lf 5704687645) (lf 8855211860285916020764) (lf 5704687645) (lf 5704687645)) (node (lf 1466515) (lf 98418102419504) (lf 1466515) (lf 1466515)) (node (lf 17181712604) (lf 990882084149575716) (lf 17181712604) (lf 17181712604)) (lf 3293461)) (node (node (lf 51131384569869) (lf 7084387488397454164012) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860077) (lf 720650712538939400) (lf 68723570860077) (lf 68723570860077)) (node (lf 138554573168812) (lf 129749754937414) (lf 138554573168812) (lf 138554573168812)) (lf 3260753)) (node (node (lf 88255274414894044227608580) (lf 1035945575461994582) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 141300197728417) (lf 8707601870102859120652) (lf 141300197728417) (lf 141300197728417)) (lf 16712114405) (lf 85772107743256))) (node (node (node (lf 1543577607) (lf 8264843990133075312664) (lf 1543577607) (lf 1543577607)) (node (lf 130304812884133) (lf 76973196337164) (lf 130304812884133) (lf 130304812884133)) (node (lf 68725718605853) (lf 738678304516898848) (lf 68725718605853) (lf 68725718605853)) (lf 70927023808577)) (node (node (lf 14429642887) (lf 1135017067730141212) (lf 14429642887) (lf 14429642887)) (node (lf 1564857) (lf 16576659526) (lf 1564857) (lf 1564857)) (node (lf 130307497681061) (lf 846773493277622320) (lf 130307497681061) (lf 130307497681061)) (lf 3195173)) (node (node (lf 18144022454295) (lf 8855473077860397006892) (lf 18144022454295) (lf 18144022454295)) (node (lf 139100906021037) (lf 8707655911099364409352) (lf 139100906021037) (lf 139100906021037)) (node (lf 62129856946257) (lf 1062970465721352284) (lf 62129856946257) (lf 62129856946257)) (lf 3244383)) (node (node (lf 11745435815) (lf 8486511197877514797142) (lf 11745435815) (lf 11745435815)) (node (lf 125358554284164) (lf 76972122750988) (lf 125358554284164) (lf 125358554284164)) (lf 2023655) (lf 117658213859356))) (node (node (node (lf 1188972293469052932) (lf 8855247886883911794712) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1450033) (lf 806234503990509600) (lf 1450033) (lf 1450033)) (node (lf 69825498701911) (lf 846764698258341920) (lf 69825498701911) (lf 69825498701911)) (lf 141303956119745)) (node (node (lf 50031738707987) (lf 7084324435803647606824) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362543145) (lf 135805524607070) (lf 4362543145) (lf 4362543145)) (node (lf 7584145509) (lf 990888682427482160) (lf 7584145509) (lf 7584145509)) (lf 3375413)) (node (node (lf 87046201075363972919820312) (lf 1035937877538422836) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 8523341883) (lf 1062924286098538504) (lf 8523341883) (lf 8523341883)) (lf 7583965233) (lf 3211631)) (node (node (lf 97318121824421) (lf 9372081019704308629600) (lf 97318121824421) (lf 97318121824421)) (node (lf 6107619411) (lf 1152998479011627020) (lf 6107619411) (lf 6107619411)) (lf 8523833403) (lf 131952938975276)))) (node (node (node (node (lf 155655) (lf 16107765872) (lf 155655) (lf 155655)) (node (lf 1417261) (lf 98415418146824) (lf 1417261) (lf 1417261)) (node (lf 135254360342678) (lf 792718203121172506) (lf 135254360342678) (lf 135254360342678)) (lf 141304224768221)) (node (node (lf 11544002701) (lf 9150593950447406153752) (lf 11544002701) (lf 11544002701)) (node (lf 864788446912544936) (lf 90165322604580) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 53332689952801) (lf 1153009474127904800) (lf 53332689952801) (lf 53332689952801)) (lf 3293449)) (node (node (lf 33537051025421) (lf 8486511172588747358248) (lf 33537051025421) (lf 33537051025421)) (node (lf 855787295844221082) (lf 6936669400828223897608) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 68726792429613) (lf 1153024867290562620) (lf 68726792429613) (lf 68726792429613)) (lf 3260743)) (node (node (lf 811043) (lf 8486511185782886891584) (lf 811043) (lf 811043)) (node (lf 70922862469153) (lf 6051252709085342334988) (lf 70922862469153) (lf 70922862469153)) (lf 2056371) (lf 3441023))) (node (node (node (lf 73733) (lf 136354877866086) (lf 73733) (lf 73733)) (node (lf 59926672416781) (lf 98415686500364) (lf 59926672416781) (lf 59926672416781)) (node (lf 1549304248956256280) (lf 1062934181703188506) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 115457138711704186634616894)) (node (node (lf 10182981059645284696068) (lf 8412526031313100505116) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 4094074917) (lf 1062947930162167856) (lf 4094074917) (lf 4094074917)) (node (lf 140752589652128) (lf 990882084149657636) (lf 140752589652128) (lf 140752589652128)) (lf 3244315)) (node (node (lf 103914386186381) (lf 9298023798844391161900) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738221912093) (lf 720650714552205320) (lf 35738221912093) (lf 35738221912093)) (node (lf 69826572574827) (lf 1062970465587003472) (lf 69826572574827) (lf 69826572574827)) (lf 3227993)) (node (node (lf 125905692598437) (lf 1117015866312949856) (lf 125905692598437) (lf 125905692598437)) (node (lf 7121298999747529801888) (lf 8117360102938608271372) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16980549845) (lf 95667712540696))) (node (node (node (lf 4765048839) (lf 7084306412609045069848) (lf 4765048839) (lf 4765048839)) (node (lf 1062952877965025444) (lf 1153019920293822476) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 12839492372788973043740) (lf 8707601881097975398432) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70926889590897)) (node (node (lf 270361) (lf 9371954881531346681884) (lf 270361) (lf 270361)) (node (lf 1564851) (lf 135805524607046) (lf 1564851) (lf 1564851)) (node (lf 15906676901) (lf 990888681219342384) (lf 15906676901) (lf 15906676901)) (lf 3326245)) (node (node (lf 88521357615255) (lf 9372062976718496792620) (lf 88521357615255) (lf 88521357615255)) (node (lf 103915996946589) (lf 8117414143935113560072) (lf 103915996946589) (lf 103915996946589)) (lf 7584210993) (lf 3514795)) (node (node (lf 8486285992611741450374) (lf 8855464093750886432854) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1468229558381068294) (lf 990868890010124300) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 1056889) (lf 94569274638376))) (node (node (node (lf 110511187370117) (lf 1008916277895102488) (lf 110511187370117) (lf 110511187370117)) (node (lf 62126769446959) (lf 135800424022048) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232909938719) (lf 1062937480237989920) (lf 52232909938719) (lf 52232909938719)) (lf 9482770506747171569856)) (node (node (lf 10404369013426366930962) (lf 8486285992607378423848) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12416622745) (lf 135805524623468) (lf 12416622745) (lf 12416622745)) (node (lf 7584145449) (lf 1062946276465541168) (lf 7584145449) (lf 7584145449)) (lf 3408183)) (node (node (lf 88521357631641) (lf 8486511179185817124916) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953575599) (lf 8707854069482969071624) (lf 12953575599) (lf 12953575599)) (lf 16175169712) (lf 3342703)) (node (node (lf 97318121808009) (lf 9150666050922397696102) (lf 97318121808009) (lf 97318121808009)) (node (lf 14430134419) (lf 720660608143589402) (lf 14430134419) (lf 14430134419)) (lf 17114816699) (lf 105565196386356)))) (node (node (node (node (lf 548883) (lf 131955623329876) (lf 548883) (lf 548883)) (node (lf 7315267629) (lf 98415418261512) (lf 7315267629) (lf 7315267629)) (node (lf 8120885333) (lf 846761397710192666) (lf 8120885333) (lf 8120885333)) (lf 141304224653533)) (node (node (lf 188435) (lf 9150666008041444212760) (lf 188435) (lf 188435)) (node (lf 1466419) (lf 990890335318802468) (lf 1466419) (lf 1466419)) (node (lf 70925010313297) (lf 792723700679311396) (lf 70925010313297) (lf 70925010313297)) (lf 3244301)) (node (node (lf 4093911069) (lf 9150611973642008690728) (lf 4093911069) (lf 4093911069)) (node (lf 1548349) (lf 693629115714191368) (lf 1548349) (lf 1548349)) (node (lf 13429788191944845590572) (lf 129749620490310) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3195211)) (node (node (lf 1351717) (lf 9371954901322555981888) (lf 1351717) (lf 1351717)) (node (lf 96718788228421268019740704) (lf 720652912501719052) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 9224480056518695862450) (lf 15033172035))) (node (node (node (lf 303109) (lf 138555109113976) (lf 303109) (lf 303109)) (node (lf 59927477723149) (lf 98415686582284) (lf 59927477723149) (lf 59927477723149)) (node (lf 6241869851) (lf 8707854079378573721626) (lf 6241869851) (lf 6241869851)) (lf 140754603131070)) (node (node (lf 10268893331) (lf 8855274910680699322396) (lf 10268893331) (lf 10268893331)) (node (lf 134702859460773) (lf 135802303152188) (lf 134702859460773) (lf 134702859460773)) (node (lf 15504007331) (lf 1153011673150914596) (lf 15504007331) (lf 15504007331)) (lf 3440927)) (node (node (lf 121506840682637) (lf 8855392013067104190508) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570810925) (lf 738665111048454152) (lf 68723570810925) (lf 68723570810925)) (node (lf 69826438291503) (lf 7382745168) (lf 69826438291503) (lf 69826438291503)) (lf 3178845)) (node (node (lf 6641602578041397330052) (lf 1080990367828803686) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9445602263833815416992) (lf 846753700457709580) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 16443416757) (lf 13423018008))) (node (node (node (lf 1237127) (lf 9150341748868272947224) (lf 1237127) (lf 1237127)) (node (lf 4228259887) (lf 846775146571595802) (lf 4228259887) (lf 4228259887)) (node (lf 139103322218653) (lf 8117360113933724549152) (lf 139103322218653) (lf 139103322218653)) (lf 70926621089889)) (node (node (lf 101715631349897) (lf 9298239962830412316700) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564823) (lf 16576659536) (lf 1564823) (lf 1564823)) (node (lf 7449927751) (lf 1153018270220599344) (lf 7449927751) (lf 7449927751)) (lf 3260715)) (node (node (lf 12819112095) (lf 9372026949020989390894) (lf 12819112095) (lf 12819112095)) (node (lf 9298023808194401697948) (lf 74772159971336) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 8657969261) (lf 3309929)) (node (node (lf 26940786647049) (lf 9298239994716249522262) (lf 26940786647049) (lf 26940786647049)) (node (lf 876635) (lf 1152998479011381260) (lf 876635) (lf 876635)) (lf 136905708437688) (lf 105564391079976))) (node (node (node (lf 900812293645844612) (lf 1117002668952191000) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11216124826914795126824) (lf 135800424103968) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12913153249393756520478) (lf 87967239110688) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3195139)) (node (node (lf 86871888846994) (lf 7822284270745919422504) (lf 86871888846994) (lf 86871888846994)) (node (lf 16711688377) (lf 6051162634893771505672) (lf 16711688377) (lf 16711688377)) (node (lf 8120999977) (lf 103360401817660) (lf 8120999977) (lf 8120999977)) (lf 3440955)) (node (node (lf 106113677893785) (lf 9298194940028278063156) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819325087) (lf 74774173433864) (lf 12819325087) (lf 12819325087)) (lf 111830139851395718072385586) (lf 3506547)) (node (node (lf 828759099802173604) (lf 16576790579) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 6241820755) (lf 6493992588950267789338) (lf 6241820755) (lf 6241820755)) (lf 70926889492573) (lf 105565599039546)))) (node (node (node (node (lf 1204357) (lf 131955757547606) (lf 1204357) (lf 1204357)) (node (lf 4094009357) (lf 74774777544712) (lf 4094009357) (lf 4094009357)) (node (lf 8120885273) (lf 846761399723458586) (lf 8120885273) (lf 8120885273)) (lf 139104127525053)) (node (node (lf 14161207443) (lf 8855193845887406506012) (lf 14161207443) (lf 14161207443)) (node (lf 417811) (lf 98417297440804) (lf 417811) (lf 417811)) (node (lf 6510223393) (lf 846766895268331556) (lf 6510223393) (lf 6510223393)) (lf 3178773)) (node (node (lf 51131384602653) (lf 6862999537914772619308) (lf 51131384602653) (lf 51131384602653)) (node (lf 33539064504365) (lf 6051252706886319079432) (lf 33539064504365) (lf 33539064504365)) (node (lf 139104396091565) (lf 1062970465587003462) (lf 139104396091565) (lf 139104396091565)) (lf 3342667)) (node (node (lf 88253503491431971867082756) (lf 9372026958916594040896) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557171377) (lf 738667309400621068) (lf 106115557171377) (lf 106115557171377)) (lf 8389566549) (lf 109964048228416))) (node (node (node (lf 11074117765) (lf 6641530511643681980440) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511117) (lf 76972122595340) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107586587) (lf 1153006175592890394) (lf 6107586587) (lf 6107586587)) (lf 70927023841393)) (node (node (lf 10671546515) (lf 8486367050803601473564) (lf 10671546515) (lf 10671546515)) (node (lf 1098981675319574692) (lf 12013142086) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 7852630117) (lf 90167336222756) (lf 7852630117) (lf 7852630117)) (lf 3277089)) (node (node (lf 990895282853224602) (lf 8855446056262632734764) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 95509714830349899516968988) (lf 738665113061720072) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 13503584176538450182190) (lf 140746079191120) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3293533)) (node (node (lf 8412526040113556504708) (lf 8855401042256591503444) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369674953) (lf 8707709956493916209164) (lf 15369674953) (lf 15369674953)) (lf 974951) (lf 131951596797976))) (node (node (node (lf 9740061028098481635332) (lf 7895981166252251250712) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11142328850567662002214) (lf 84670381948954) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 138553499295900) (lf 846764695573987360) (lf 138553499295900) (lf 138553499295900)) (lf 141304358772929)) (node (node (lf 101165338640520) (lf 9372080982320913285148) (lf 101165338640520) (lf 101165338640520)) (node (lf 2023575) (lf 16576790608) (lf 2023575) (lf 2023575)) (node (lf 135255434215590) (lf 96764405874736) (lf 135255434215590) (lf 135255434215590)) (lf 3178801)) (node (node (lf 1318945) (lf 7896071253637961613364) (lf 1318945) (lf 1318945)) (node (lf 4362592315) (lf 74774173237256) (lf 4362592315) (lf 4362592315)) (lf 70926084186161) (lf 3260781)) (node (node (lf 2751766537) (lf 9298240000213807661152) (lf 2751766537) (lf 2751766537)) (node (lf 22549495889) (lf 1062926485121908748) (lf 22549495889) (lf 22549495889)) (lf 8389615707) (lf 136350717116456))) (node (node (node (lf 1155085) (lf 9150539907251877609496) (lf 1155085) (lf 1155085)) (node (lf 106114751783085) (lf 87968916946976) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510338141) (lf 990879885260718112) (lf 6510338141) (lf 6510338141)) (lf 3318163)) (node (node (lf 1286173) (lf 9150449844055423057960) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 630578719991365640) (lf 1531963) (lf 1531963)) (node (lf 1621361844068073512) (lf 990895278289190972) (lf 1621361844068073512) (lf 1621361844068073512)) (lf 3277117)) (node (node (lf 1008894837821505688) (lf 1035937878343729216) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1581121) (lf 5903651734897633214476) (lf 1581121) (lf 1581121)) (lf 2007251) (lf 3187075)) (node (node (lf 828759099802157192) (lf 806229004821676040) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14832804051) (lf 8117306067439661121562) (lf 14832804051) (lf 14832804051)) (lf 68727329366077) (lf 116561118134336))))) (node (node (node (node (node (lf 155653) (lf 138551351017536) (lf 155653) (lf 155653)) (node (lf 1342130966965370924) (lf 98415418064904) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 6376054855) (lf 792718201510559770) (lf 6376054855) (lf 6376054855)) (lf 114852675792889672121417788)) (node (node (lf 94568470126724) (lf 9371909843336049639448) (lf 94568470126724) (lf 94568470126724)) (node (lf 106114751766697) (lf 846775147242684452) (lf 106114751766697) (lf 106114751766697)) (node (lf 8657838175) (lf 87968312967200) (lf 8657838175) (lf 8657838175)) (lf 3211529)) (node (node (lf 1946378253) (lf 8412679160297501147176) (lf 1946378253) (lf 1946378253)) (node (lf 94905178124558541550665754) (lf 5903651732698609958920) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 909419) (lf 8707854098070271393852) (lf 909419) (lf 909419)) (lf 3162439)) (node (node (lf 1335331) (lf 8855401031261475225664) (lf 1335331) (lf 1335331)) (node (lf 70922862567473) (lf 8117261023746805940236) (lf 70922862567473) (lf 70922862567473)) (lf 2023603) (lf 3539325))) (node (node (node (lf 89070240841860) (lf 138553498501216) (lf 89070240841860) (lf 89070240841860)) (node (lf 59926672416805) (lf 806241099718197260) (lf 59926672416805) (lf 59926672416805)) (node (lf 1549304248956272724) (lf 84669777887258) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 70927023726687)) (node (node (lf 10182836931263069306884) (lf 9297933718055750565916) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1482805) (lf 98418102501424) (lf 1482805) (lf 1482805)) (node (lf 15101296800) (lf 90166262284324) (lf 15101296800) (lf 15101296800)) (lf 3326229)) (node (node (lf 88521223397517) (lf 8855274919476792344620) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738221977645) (lf 8117288043145546956808) (lf 35738221977645) (lf 35738221977645)) (node (lf 138554371768492) (lf 1153051255569743942) (lf 138554371768492) (lf 138554371768492)) (lf 3293521)) (node (node (lf 125905424130211) (lf 1080981571735781462) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115288670369) (lf 738667312084975628) (lf 106115288670369) (lf 106115288670369)) (lf 16712114389) (lf 86871619387416))) (node (node (node (lf 2617319431) (lf 8486204919017992585240) (lf 2617319431) (lf 2617319431)) (node (lf 130303739076749) (lf 98415686828044) (lf 130303739076749) (lf 130303739076749)) (node (lf 12839492374438441861204) (lf 738678305187987488) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70927023743073)) (node (node (lf 1253401) (lf 9371909845535072895004) (lf 1253401) (lf 1253401)) (node (lf 1515687) (lf 129749620408371) (lf 1515687) (lf 1515687)) (node (lf 15369789605) (lf 8707709976285125509168) (lf 15369789605) (lf 15369789605)) (lf 3227941)) (node (node (lf 34636831121435) (lf 9150666019036560490540) (lf 34636831121435) (lf 34636831121435)) (node (lf 106115557138605) (lf 792708308590264328) (lf 106115557138605) (lf 106115557138605)) (node (lf 62129856946225) (lf 129749754937438) (lf 62129856946225) (lf 62129856946225)) (lf 3277151)) (node (node (lf 15503532199) (lf 8855446079352376918102) (lf 15503532199) (lf 15503532199)) (node (lf 15302557828) (lf 1062926485121712140) (lf 15302557828) (lf 15302557828)) (lf 2023639) (lf 126454307012636))) (node (node (node (lf 92919001325703) (lf 7896071238244798824472) (lf 92919001325703) (lf 92919001325703)) (node (lf 62125695688749) (lf 806241101060374560) (lf 62125695688749) (lf 62125695688749)) (node (lf 53332690001951) (lf 87966299504672) (lf 53332690001951) (lf 53332690001951)) (lf 141303419248833)) (node (node (lf 10404224882845128286226) (lf 7895981175048344272936) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8120639513) (lf 12013387870) (lf 8120639513) (lf 8120639513)) (node (lf 8121016421) (lf 1062946276331208752) (lf 8121016421) (lf 8121016421)) (lf 3424565)) (node (node (lf 10625756967207516225564) (lf 8486466143189543338036) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8523341871) (lf 74774173319176) (lf 8523341871) (lf 8523341871)) (lf 70926083956785) (lf 3244399)) (node (node (lf 92919941079177) (lf 8855473108646722584676) (lf 92919941079177) (lf 92919941079177)) (node (lf 102157552558725185994768402) (lf 6051252716781923729434) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 8255135803) (lf 139649520484396)))) (node (node (node (node (lf 286727) (lf 17047289982) (lf 286727) (lf 286727)) (node (lf 3288703013) (lf 74774777298952) (lf 3288703013) (lf 3288703013)) (node (lf 135254360342678) (lf 8707655920994969059354) (lf 135254360342678) (lf 135254360342678)) (lf 139105067180253)) (node (node (lf 1433759) (lf 9371954879332323426328) (lf 1433759) (lf 1433759)) (node (lf 1080969475564880044) (lf 98417297195044) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 70925010329633) (lf 792723699068698660) (lf 70925010329633) (lf 70925010329633)) (lf 3326217)) (node (node (lf 51129237069837) (lf 8855446054063609479208) (lf 51129237069837) (lf 51129237069837)) (node (lf 1126004373065261234) (lf 693629114103578632) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 13429788193594314408036) (lf 1153024867290693692) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3293511)) (node (node (lf 11208532131) (lf 8855446067257749012544) (lf 11208532131) (lf 11208532131)) (node (lf 96718788228421268288241712) (lf 6493974566855176880140) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1859795) (lf 11274838056))) (node (node (node (lf 2483101701) (lf 136355548954736) (lf 2483101701) (lf 2483101701)) (node (lf 33538124849165) (lf 76973800472588) (lf 33538124849165) (lf 33538124849165)) (node (lf 6376104027) (lf 84669777969178) (lf 6376104027) (lf 6376104027)) (lf 140754603163894)) (node (node (lf 10182981059645553131524) (lf 8855247889082935050268) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 7852171301) (lf 103366106071100) (lf 7852171301) (lf 7852171301)) (node (lf 106993846205060452603936802) (lf 90166262366244) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3277083)) (node (node (lf 121506572230797) (lf 9371810775139363586092) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311917) (lf 6493992579054663139336) (lf 68723839311917) (lf 68723839311917)) (node (lf 62129856897071) (lf 120953661784144) (lf 62129856897071) (lf 62129856897071)) (lf 3277145)) (node (node (lf 125906229469349) (lf 1035953272043389028) (lf 125906229469349) (lf 125906229469349)) (node (lf 9445602264933595545776) (lf 792710506539778060) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16980549813) (lf 98966247473176))) (node (node (node (lf 1122439) (lf 900812294651707416) (lf 1122439) (lf 1122439)) (node (lf 1062946280693858444) (lf 806232304564568090) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12839492374438441811996) (lf 738678307201253408) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70926889590849)) (node (node (lf 204809) (lf 9298185919634883772444) (lf 204809) (lf 204809)) (node (lf 1466535) (lf 16576790598) (lf 1466535) (lf 1466535)) (node (lf 16443547813) (lf 96763332050992) (lf 16443547813) (lf 16443547813)) (lf 3162411)) (node (node (lf 10805829787) (lf 9372080991117006307372) (lf 10805829787) (lf 10805829787)) (node (lf 139100905906333) (lf 846751503045066760) (lf 139100905906333) (lf 139100905906333)) (lf 70926084202577) (lf 3162467)) (node (node (lf 1384489) (lf 8855473100950141190230) (lf 1384489) (lf 1384489)) (node (lf 1646728) (lf 76972122832908) (lf 1646728) (lf 1646728)) (lf 140754200477940) (lf 95668786282536))) (node (node (node (lf 110512261243017) (lf 1026930676404617240) (lf 110512261243017) (lf 110512261243017)) (node (lf 62125695672361) (lf 87966299349024) (lf 62125695672361) (lf 62125695672361)) (node (lf 69825364451359) (lf 87968312770592) (lf 69825364451359) (lf 69825364451359)) (lf 9482770506746634698944)) (node (node (lf 87421711769747) (lf 9150368779262130241576) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711622837) (lf 140749501890670) (lf 16711622837) (lf 16711622837)) (node (lf 8121016361) (lf 1153018270220927024) (lf 8121016361) (lf 8121016361)) (lf 3424567)) (node (node (lf 123705863954589) (lf 9150593965840568942644) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953575583) (lf 990866692194926600) (lf 12953575583) (lf 12953575583)) (lf 140753663525040) (lf 3359091)) (node (node (lf 101716168319113) (lf 9298276037806919712880) (lf 101716168319113) (lf 101716168319113)) (node (lf 117661972979858) (lf 720660609083113498) (lf 117661972979858) (lf 117661972979858)) (lf 139654890217658) (lf 123157382692916)))) (node (node (node (node (lf 548899) (lf 136353669906516) (lf 548899) (lf 548899)) (node (lf 4094009381) (lf 1062947927477813256) (lf 4094009381) (lf 4094009381)) (node (lf 5839167513) (lf 8117414153830718210074) (lf 5839167513) (lf 5839167513)) (lf 141304224653501)) (node (node (lf 221203) (lf 6641584557038233780252) (lf 221203) (lf 221203)) (node (lf 434227) (lf 98417297309732) (lf 434227) (lf 434227)) (node (lf 53332555735073) (lf 8707655926492527198244) (lf 53332555735073) (lf 53332555735073)) (lf 3260685)) (node (node (lf 6241394717) (lf 8855473075661373751336) (lf 6241394717) (lf 6241394717)) (node (lf 35738222026805) (lf 8707556831907562078216) (lf 35738222026805) (lf 35738222026805)) (node (lf 13429788193594314358828) (lf 7382630470) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3244363)) (node (node (lf 55528894275619) (lf 8855473088855513284672) (lf 55528894275619) (lf 55528894275619)) (node (lf 96718788228420168508112928) (lf 720652913575460876) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 8389599349) (lf 16107044931))) (node (node (node (lf 9463472261) (lf 139654620758136) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511141) (lf 76973800554508) (lf 103915728511141) (lf 103915728511141)) (node (lf 6376087635) (lf 990876587799576602) (lf 6376087635) (lf 6376087635)) (lf 140204511772862)) (node (node (lf 10671562903) (lf 900825489059872796) (lf 10671562903) (lf 10671562903)) (node (lf 846777897163571364) (lf 990895280101228604) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1876069) (lf 990882084283973668) (lf 1876069) (lf 1876069)) (lf 3178785)) (node (node (lf 121508719763613) (lf 8486466138791496826924) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570810909) (lf 8117306057544056471560) (lf 68723570810909) (lf 68723570810909)) (node (lf 13503584177088541573222) (lf 140746079060048) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3195229)) (node (node (lf 8412526040113757855906) (lf 1117019164847833190) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 581699) (lf 846753701128798220) (lf 581699) (lf 581699)) (lf 2023543) (lf 116558433779736))) (node (node (node (lf 1368199) (lf 9371702677753190219800) (lf 1368199) (lf 1368199)) (node (lf 7449485359) (lf 98416626024474) (lf 7449485359) (lf 7449485359)) (node (lf 139103053717661) (lf 792721501656055840) (lf 139103053717661) (lf 139103053717661)) (lf 70926621089857)) (node (node (lf 828750302635278472) (lf 9372026939125384740892) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2023615) (lf 129754385449040) (lf 2023615) (lf 2023615)) (node (lf 6912794663) (lf 990888681219424304) (lf 6912794663) (lf 6912794663)) (lf 3309867)) (node (node (lf 10671579287) (lf 7084387492795500675124) (lf 10671579287) (lf 10671579287)) (node (lf 9298023808194401632412) (lf 990866690986786824) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 7584194641) (lf 3178861)) (node (node (lf 3288670245) (lf 9372026971011221946454) (lf 3288670245) (lf 3288670245)) (node (lf 181426532859970) (lf 990868890144440332) (lf 181426532859970) (lf 181426532859970)) (lf 140754200477880) (lf 117659019165736))) (node (node (node (lf 7379454317793297612932) (lf 7896161310237346398232) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11216124835161333678124) (lf 990890335050367008) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12913288357932669026334) (lf 1062937480238071840) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3227907)) (node (node (lf 102265185861787) (lf 7896071247040891846696) (lf 102265185861787) (lf 102265185861787)) (node (lf 12416524441) (lf 6493884492663606050824) (lf 12416524441) (lf 12416524441)) (node (lf 8121098281) (lf 1062952873400778812) (lf 8121098281) (lf 8121098281)) (lf 3522875)) (node (node (lf 123708011454621) (lf 7896071256936496496698) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325179) (lf 1152996279988240392) (lf 17114325179) (lf 17114325179)) (lf 2023669) (lf 3539315)) (node (node (lf 792726454291169416) (lf 630578718045208584) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 761941) (lf 6936714446720102334490) (lf 761941) (lf 761941)) (lf 70926889492541) (lf 123157785346106)))) (node (node (node (node (lf 1335429) (lf 136353804124246) (lf 1335429) (lf 1335429)) (node (lf 7315365933) (lf 806229005090111500) (lf 7315365933) (lf 7315365933)) (node (lf 8120967253) (lf 84667764621338) (lf 8120967253) (lf 8120967253)) (lf 9445872513899808129212)) (node (node (lf 14161240211) (lf 6641602571436743295004) (lf 14161240211) (lf 14161240211)) (node (lf 1482931) (lf 135800692785188) (lf 1482931) (lf 1482931)) (node (lf 8657838113) (lf 8117414159328276348964) (lf 8657838113) (lf 8657838113)) (lf 3195157)) (node (node (lf 4093878285) (lf 7084360466799689891884) (lf 4093878285) (lf 4093878285)) (node (lf 33539064504349) (lf 6493974564656153624584) (lf 33539064504349) (lf 33539064504349)) (node (lf 139104127590573) (lf 120953661784134) (lf 139104127590573) (lf 139104127590573)) (lf 3178833)) (node (node (lf 88255274414894044227608610) (lf 9298276011418640646208) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115557171361) (lf 738667310071709708) (lf 106115557171361) (lf 106115557171361)) (lf 8389566517) (lf 123158724870211))) (node (node (node (lf 1155205) (lf 900805697581842456) (lf 1155205) (lf 1155205)) (node (lf 130304812916909) (lf 98415686696972) (lf 130304812916909) (lf 130304812916909)) (node (lf 8255135771) (lf 1062934181837635610) (lf 8255135771) (lf 8255135771)) (lf 70927023841345)) (node (node (lf 14429642899) (lf 1035937875927810076) (lf 14429642899) (lf 14429642899)) (node (lf 516153) (lf 16576544838) (lf 516153) (lf 516153)) (node (lf 7315693605) (lf 1062939679395774500) (lf 7315693605) (lf 7315693605)) (lf 3293473)) (node (node (lf 990895282651873420) (lf 9150593961442522431532) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115557187757) (lf 792708305905909768) (lf 106115557187757) (lf 106115557187757)) (node (lf 1974385) (lf 1062970465587019868) (lf 1974385) (lf 1974385)) (lf 3342685)) (node (node (lf 8412526040113757855876) (lf 9150548947436481200212) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15302557896) (lf 846753703142064140) (lf 15302557896) (lf 15302557896)) (lf 974935) (lf 136349643374616))) (node (node (node (lf 1188963496369373188) (lf 8855211858086892765208) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11879702695) (lf 135800021565466) (lf 11879702695) (lf 11879702695)) (node (lf 138553297895580) (lf 846764696245076000) (lf 138553297895580) (lf 138553297895580)) (lf 141304224751809)) (node (node (lf 828750302635278472) (lf 8855247890182446678046) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9076653869361316282518) (lf 140749501890640) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 135255434215590) (lf 1153018270220681264) (lf 135255434215590) (lf 135255434215590)) (lf 3211569)) (node (node (lf 35736342749209) (lf 8265006135112823734324) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592303) (lf 1152996279988043784) (lf 4362592303) (lf 4362592303)) (lf 62129722499121) (lf 3309933)) (node (node (lf 3825606697) (lf 9372026976508780085344) (lf 3825606697) (lf 3825606697)) (node (lf 184725470445649) (lf 76973196689420) (lf 184725470445649) (lf 184725470445649)) (lf 8389615675) (lf 98967589650476))) (node (node (node (lf 147336437276676) (lf 8265105198911463276568) (lf 147336437276676) (lf 147336437276676)) (node (lf 132503030849709) (lf 1062947929088426016) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332690051153) (lf 8707854082677108604960) (lf 53332690051153) (lf 53332690051153)) (lf 3326211)) (node (node (lf 2214830107) (lf 1026930677478359080) (lf 2214830107) (lf 2214830107)) (node (lf 4094124059) (lf 8117197971152999383048) (lf 4094124059) (lf 4094124059)) (node (lf 1621361844068057128) (lf 103360401899580) (lf 1621361844068057128) (lf 1621361844068057128)) (lf 3350935)) (node (node (lf 8265006124671624773784) (lf 7896161332227578953792) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 35738356260897) (lf 6493947545257412608012) (lf 35738356260897) (lf 35738356260897)) (lf 2007219) (lf 3219847)) (node (node (lf 3154485283) (lf 806232303356608520) (lf 3154485283) (lf 3154485283)) (node (lf 16443482325) (lf 738675007592628250) (lf 16443482325) (lf 16443482325)) (lf 68726792364093) (lf 117660629778496))))) (node (node (node (node (node (lf 286725) (lf 139650862661696) (lf 286725) (lf 286725)) (node (lf 1342130966965354530) (lf 135798813409288) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 52232641372183) (lf 792718202181648410) (lf 52232641372183) (lf 52232641372183)) (lf 114852565098911132447113276)) (node (node (lf 10470137988) (lf 8486511163792654336024) (lf 10470137988) (lf 10470137988)) (node (lf 132503030833321) (lf 98417297113124) (lf 132503030833321) (lf 132503030833321)) (node (lf 6510338081) (lf 1153009474127773728) (lf 6510338081) (lf 6510338081)) (lf 3227913)) (node (node (lf 4093878299) (lf 8855401018067335692328) (lf 4093878299) (lf 4093878299)) (node (lf 105016045559963) (lf 6051225685288554807304) (lf 105016045559963) (lf 105016045559963)) (node (lf 1007723) (lf 990895279497248828) (lf 1007723) (lf 1007723)) (lf 3211591)) (node (node (lf 303139) (lf 9150548936441364922432) (lf 303139) (lf 303139)) (node (lf 70922862567457) (lf 693631314737446924) (lf 70922862567457) (lf 70922862567457)) (lf 2056419) (lf 3359103))) (node (node (node (lf 1089541) (lf 139653010145376) (lf 1089541) (lf 1089541)) (node (lf 33538393350157) (lf 846775145632071692) (lf 33538393350157) (lf 33538393350157)) (node (lf 1549291054145634328) (lf 990876586591518746) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 69827243663455)) (node (node (lf 10182981046451145162756) (lf 900818891990007836) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 4094107701) (lf 990890336124108848) (lf 4094107701) (lf 4094107701)) (node (lf 140752589652128) (lf 1062939679261245476) (lf 140752589652128) (lf 140752589652128)) (lf 3162395)) (node (node (lf 103914654638235) (lf 9297996777246626889772) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738221977629) (lf 720650713478463496) (lf 35738221977629) (lf 35738221977629)) (node (lf 1135039063399366828) (lf 140746079191110) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3342673)) (node (node (lf 125905692565667) (lf 1117010368754810966) (lf 125905692565667) (lf 125905692565667)) (node (lf 141300197695649) (lf 792710504929165324) (lf 141300197695649) (lf 141300197695649)) (lf 16712114357) (lf 92369177608216))) (node (node (node (lf 4764803079) (lf 8855139800492854706200) (lf 4764803079) (lf 4764803079)) (node (lf 130304812884109) (lf 76973800800268) (lf 130304812884109) (lf 130304812884109)) (node (lf 12839366271999406669852) (lf 8117306070738196004896) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70927023743041)) (node (node (lf 1677910025) (lf 8486511165991677591580) (lf 1677910025) (lf 1677910025)) (node (lf 1515671) (lf 129754385449030) (lf 1515671) (lf 1515671)) (node (lf 16443613413) (lf 846773494351364144) (lf 16443613413) (lf 16443613413)) (lf 3260709)) (node (node (lf 52229017165851) (lf 9372026947921477763116) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557073053) (lf 846751501434454024) (lf 106115557073053) (lf 106115557073053)) (node (lf 8657969263) (lf 1153051255569760364) (lf 8657969263) (lf 8657969263)) (lf 3318163)) (node (node (lf 15503515811) (lf 9150593984532266614870) (lf 15503515811) (lf 15503515811)) (node (lf 1468229559387742274) (lf 76973196492812) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 2039929) (lf 95668115193886))) (node (node (node (lf 110512261111943) (lf 8855301930079440338968) (lf 110512261111943) (lf 110512261111943)) (node (lf 35737416622121) (lf 846775146974248992) (lf 35737416622121) (lf 35737416622121)) (node (lf 69825498701855) (lf 990879885126320160) (lf 69825498701855) (lf 69825498701855)) (lf 9482770506747171700960)) (node (node (lf 10404368998033204142098) (lf 8855211866882985787432) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12953526453) (lf 16576790622) (lf 12953526453) (lf 12953526453)) (node (lf 6913040425) (lf 96764405989424) (lf 6913040425) (lf 6913040425)) (lf 3522869)) (node (node (lf 10625756967207516225560) (lf 8855401024664405458996) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8523341855) (lf 1152996279988125704) (lf 8523341855) (lf 8523341855)) (lf 141303419347121) (lf 3285391)) (node (node (lf 97318121824393) (lf 9150621013826612281444) (lf 97318121824393) (lf 97318121824393)) (node (lf 14430150867) (lf 6493974574551758274586) (lf 14430150867) (lf 14430150867)) (lf 17114833147) (lf 131953073193006)))) (node (node (node (node (lf 548871) (lf 117661971955796) (lf 548871) (lf 548871)) (node (lf 4094042157) (lf 135798813491208) (lf 4094042157) (lf 4094042157)) (node (lf 16510541974) (lf 792718204194914330) (lf 16510541974) (lf 16510541974)) (lf 139105067180221)) (node (node (lf 11678236806) (lf 8855464059666025971736) (lf 11678236806) (lf 11678236806)) (node (lf 1080969475564880040) (lf 90167940087844) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6510321745) (lf 792723699739787300) (lf 6510321745) (lf 6510321745)) (lf 3178765)) (node (node (lf 51131384569883) (lf 8486529186987256873000) (lf 51131384569883) (lf 51131384569883)) (node (lf 1126003273486450842) (lf 693629114774667272) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 13429734148749317144620) (lf 120952453726278) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3342663)) (node (node (lf 15235063971) (lf 9150593972437638709312) (lf 15235063971) (lf 15235063971)) (node (lf 96718788228421268288241696) (lf 720652910891106316) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1859763) (lf 11543273516))) (node (node (node (lf 106501) (lf 138554572243056) (lf 106501) (lf 106501)) (node (lf 59927477723173) (lf 135799081844748) (lf 59927477723173) (lf 59927477723173)) (node (lf 6241869907) (lf 1153006175592775706) (lf 6241869907) (lf 6241869907)) (lf 1153061709118619838)) (node (node (lf 10182981059645553180676) (lf 9150395794262824747036) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 93091568025198314593337380) (lf 135802303070268) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15504023779) (lf 1062939679261327396) (lf 15504023779) (lf 15504023779)) (lf 3293467)) (node (node (lf 121508719730843) (lf 1035937877001551916) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311901) (lf 6936714436824497684488) (lf 68723839311901) (lf 68723839311901)) (node (lf 69826572574767) (lf 1153042459476590672) (lf 69826572574767) (lf 69826572574767)) (lf 3490139)) (node (node (lf 125905424130181) (lf 1080989268317175908) (lf 125905424130181) (lf 125905424130181)) (node (lf 9445602264933595480224) (lf 8707655913298387664908) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 16443547861) (lf 102264782405656))) (node (node (node (lf 10134560903) (lf 8486258962213521129496) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877965025420) (lf 806234503587856410) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 139103322218709) (lf 792721500045443104) (lf 139103322218709) (lf 139103322218709)) (lf 70926889525345)) (node (node (lf 2214797321) (lf 8855473069064303984668) (lf 2214797321) (lf 2214797321)) (node (lf 1466519) (lf 135804450734160) (lf 1466519) (lf 1466519)) (node (lf 1099008066820260004) (lf 1062946276331012144) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3195179)) (node (node (lf 105014166282395) (lf 8855301942174068244526) (lf 105014166282395) (lf 105014166282395)) (node (lf 7084401006900703232156) (lf 8707709954294892953608) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 70926084202545) (lf 3309923)) (node (node (lf 22542605918217) (lf 9150621006130030886998) (lf 22542605918217) (lf 22542605918217)) (node (lf 745539) (lf 1062926485121794060) (lf 745539) (lf 745539)) (lf 1153058410315284664) (lf 98967321215016))) (node (node (node (lf 756688309476966532) (lf 1035937875659374616) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 62126769446957) (lf 98417028759584) (lf 62126769446957) (lf 62126769446957)) (node (lf 69825364418591) (lf 1153009474127577120) (lf 69825364418591) (lf 69825364418591)) (lf 9482761497348356702400)) (node (node (lf 102815008792731) (lf 8412526037910170271784) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526441) (lf 5682227753418909384712) (lf 12953526441) (lf 12953526441)) (node (lf 8121098341) (lf 103359462293564) (lf 8121098341) (lf 8121098341)) (lf 3522871)) (node (node (lf 106113677910169) (lf 9298167918430513791028) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114341567) (lf 9445723832432693313544) (lf 17114341567) (lf 17114341567)) (lf 17181843632) (lf 3391859)) (node (node (lf 101716705222793) (lf 9372063014101892137072) (lf 101716705222793) (lf 101716705222793)) (node (lf 1744981) (lf 8707583863400931000346) (lf 1744981) (lf 1744981)) (lf 2072701) (lf 131953475846196)))) (node (node (node (node (lf 9518817198302440767492) (lf 123159664394326) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3020201997) (lf 74774173081608) (lf 3020201997) (lf 3020201997)) (node (lf 8120967255) (lf 846761398649716762) (lf 8120967255) (lf 8120967255)) (lf 141304224522429)) (node (node (lf 679955) (lf 900812294920142876) (lf 679955) (lf 679955)) (node (lf 483379) (lf 135800692654116) (lf 483379) (lf 483379)) (node (lf 70925010313249) (lf 792723701753053220) (lf 70925010313249) (lf 70925010313249)) (lf 3293453)) (node (node (lf 33537319477261) (lf 9150620980841263448104) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738222026797) (lf 693629116787933192) (lf 35738222026797) (lf 35738222026797)) (node (lf 139104396091621) (lf 140746078945350) (lf 139104396091621) (lf 139104396091621)) (lf 3260747)) (node (node (lf 29140078370853) (lf 9150666030031676768320) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197744829) (lf 9445453618654073847820) (lf 141300197744829) (lf 141300197744829)) (lf 8121131061) (lf 17046683715))) (node (node (node (lf 11074084997) (lf 139654889193596) (lf 11074084997) (lf 11074084997)) (node (lf 97318390243469) (lf 135799081926668) (lf 97318390243469) (lf 97318390243469)) (node (lf 8255168603) (lf 1062934181703303194) (lf 8255168603) (lf 8255168603)) (lf 2105473)) (node (node (lf 10268893319) (lf 7822284264148849655836) (lf 10268893319) (lf 10268893319)) (node (lf 1098981675520925874) (lf 1062952878165819452) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 7315693667) (lf 8707854084876131860516) (lf 7315693667) (lf 7315693667)) (lf 3211553)) (node (node (lf 121508719730829) (lf 8855401020266358947884) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570745373) (lf 738665111987978248) (lf 68723570745373) (lf 68723570745373)) (node (lf 13503521126143666995246) (lf 129749754937424) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3244381)) (node (node (lf 8412490009117514285188) (lf 1117024662405972080) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 680003) (lf 8117414146134136815628) (lf 680003) (lf 680003)) (lf 991351) (lf 117657945423896))) (node (node (node (lf 1122313) (lf 6641602569237720039448) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 135800021368858) (lf 7449468967) (lf 7449468967)) (node (lf 138553499295956) (lf 8707655924293503942688) (lf 138553499295956) (lf 138553499295956)) (lf 70926620958785)) (node (node (lf 87971199107208) (lf 9298275991627431346204) (lf 87971199107208) (lf 87971199107208)) (node (lf 1368215) (lf 135805524607056) (lf 1368215) (lf 1368215)) (node (lf 61029808365639) (lf 96763332132912) (lf 61029808365639) (lf 61029808365639)) (lf 3326251)) (node (node (lf 12819095707) (lf 8855274923874838855732) (lf 12819095707) (lf 12819095707)) (node (lf 9298010295745849426076) (lf 74773099495432) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 7584194609) (lf 3195245)) (node (node (lf 31338833158153) (lf 9150621011627589025888) (lf 31338833158153) (lf 31338833158153)) (node (lf 184725470445649) (lf 8707854071681992327180) (lf 184725470445649) (lf 184725470445649)) (lf 8523849851) (lf 126455112319016))) (node (node (node (lf 900812294652502150) (lf 8265096191712208519192) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11216124835161333661736) (lf 87967238873120) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 12913288357932668993566) (lf 87968312852512) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 3260675)) (node (node (lf 102265051635858) (lf 8412580081105698816040) (lf 102265051635858) (lf 102265051635858)) (node (lf 16711622825) (lf 6936606350433440595976) (lf 16711622825) (lf 16711622825)) (node (lf 1621361844068073572) (lf 103361475559484) (lf 1621361844068073572) (lf 1621361844068073572)) (lf 3178813)) (node (node (lf 123708011454617) (lf 9298023806540972556346) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325167) (lf 1062924286232985608) (lf 17114325167) (lf 17114325167)) (lf 2056437) (lf 3252619)) (node (node (lf 828755251310133384) (lf 806221308240166920) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 958549) (lf 738675005982015514) (lf 958549) (lf 958549)) (lf 70926889361469) (lf 131953878499386)))) (node (node (node (node (lf 1204359) (lf 126458870415456) (lf 1204359) (lf 1204359)) (node (lf 7315234829) (lf 1112473779751305228) (lf 7315234829) (lf 7315234829)) (node (lf 6510256153) (lf 990876586591436826) (lf 6510256153) (lf 6510256153)) (lf 9335178535360133824700)) (node (node (lf 945853788618670227) (lf 7084324429206577840156) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1532083) (lf 1153019921904435236) (lf 1532083) (lf 1532083)) (node (lf 70925010214945) (lf 846766897281597476) (lf 70925010214945) (lf 70925010214945)) (lf 3227925)) (node (node (lf 6241361933) (lf 8855247897879028072492) (lf 6241361933) (lf 6241361933)) (node (lf 68723570860085) (lf 6936696422425988169736) (lf 68723570860085) (lf 68723570860085)) (node (lf 138554573168868) (lf 129749620604998) (lf 138554573168868) (lf 138554573168868)) (lf 3211601)) (node (node (lf 88255274378863047984037892) (lf 9372062987713613070400) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557105825) (lf 8117306059743079727116) (lf 106115557105825) (lf 106115557105825)) (lf 7852433461) (lf 131954818023491))) (node (node (node (lf 1351813) (lf 7822122132363240767512) (lf 1351813) (lf 1351813)) (node (lf 130304007577741) (lf 135799082041356) (lf 130304007577741) (lf 130304007577741)) (node (lf 104576584825608357357961242) (lf 6493992592248802672672) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 70927023808625)) (node (node (lf 10671546503) (lf 1080973872201596956) (lf 10671546503) (lf 10671546503)) (node (lf 93696104730989123072213014) (lf 135804450734150) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 64328745918501) (lf 846773491667009584) (lf 64328745918501) (lf 64328745918501)) (lf 3326241)) (node (node (lf 990895282853224588) (lf 9371954890327439704108) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 103916399665309) (lf 792708306576998408) (lf 103916399665309) (lf 103916399665309)) (node (lf 7584211053) (lf 120953661800540) (lf 7584211053) (lf 7584211053)) (lf 3162463)) (node (node (lf 3154452519) (lf 8855446078252865290324) (lf 3154452519) (lf 3154452519)) (node (lf 14228717700) (lf 76971183226892) (lf 14228717700) (lf 14228717700)) (lf 2040055) (lf 138548666662936))) (node (node (node (lf 1188972292462395396) (lf 900818891721572376) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 12819243183) (lf 1062947928685772826) (lf 12819243183) (lf 12819243183)) (node (lf 1135030266232471708) (lf 846764697184600096) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 141304224686305)) (node (node (lf 101165808427144) (lf 9372026940224896368670) (lf 101165808427144) (lf 101165808427144)) (node (lf 4362543157) (lf 135804450881628) (lf 4362543157) (lf 4362543157)) (node (lf 16510673062) (lf 990888681353740336) (lf 16510673062) (lf 16510673062)) (lf 3244337)) (node (node (lf 35736342732825) (lf 8486367063997741006900) (lf 35736342732825) (lf 35736342732825)) (node (lf 8523358271) (lf 990866690986868744) (lf 8523358271) (lf 8523358271)) (lf 8657969233) (lf 3342701)) (node (node (lf 3288670217) (lf 9298276029010826690656) (lf 3288670217) (lf 3288670217)) (node (lf 184725470445649) (lf 1152998479011495948) (lf 184725470445649) (lf 184725470445649)) (lf 8523833451) (lf 105564659515436))) (node (node (node (lf 147337511018500) (lf 8855401009271242670104) (lf 147337511018500) (lf 147337511018500)) (node (lf 106114751783081) (lf 98417029005344) (lf 106114751783081) (lf 106114751783081)) (node (lf 70925010329693) (lf 990879886334459936) (lf 70925010329693) (lf 70925010329693)) (lf 3547567)) (node (node (lf 18143888236557) (lf 1035937876733116456) (lf 18143888236557) (lf 18143888236557)) (node (lf 8254890043) (lf 630578720930889736) (lf 8254890043) (lf 8254890043)) (node (lf 7449976939) (lf 1062952873400860732) (lf 7449976939) (lf 7449976939)) (lf 3375425)) (node (node (lf 1008911880453079196) (lf 8855392024062220468288) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 35738356162593) (lf 6936669403027247153164) (lf 35738356162593) (lf 35738356162593)) (lf 2056439) (lf 3375485)) (node (node (lf 7181131823) (lf 806234502379896840) (lf 7181131823) (lf 7181131823)) (node (lf 134155184283858) (lf 8707601877799440515098) (lf 134155184283858) (lf 134155184283858)) (lf 114852675792889672658419804) (lf 123158187999296))))) (node (node (node (node (node (lf 548869) (lf 15436677222) (lf 548869) (lf 548869)) (node (lf 1342130966965370914) (lf 74772159815688) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 16510542034) (lf 8117360110635189665818) (lf 16510542034) (lf 16510542034)) (lf 114852675792886373586534460)) (node (node (lf 11543879812) (lf 8855446045267516456984) (lf 11543879812) (lf 11543879812)) (node (lf 132504104607917) (lf 135800692457508) (lf 132504104607917) (lf 132504104607917)) (node (lf 70925010329681) (lf 1062937480372518944) (lf 70925010329681) (lf 70925010329681)) (lf 3260681)) (node (node (lf 6241361947) (lf 9150548923247225389096) (lf 6241361947) (lf 6241361947)) (node (lf 138001394393243) (lf 6493947543058389352456) (lf 138001394393243) (lf 138001394393243)) (node (lf 1941613) (lf 103361475756092) (lf 1941613) (lf 1941613)) (lf 3227975)) (node (node (lf 319523) (lf 9298122889031309770816) (lf 319523) (lf 319523)) (node (lf 35737953509409) (lf 693631315811188748) (lf 35737953509409) (lf 35737953509409)) (lf 2056403) (lf 3383707))) (node (node (node (lf 872488965) (lf 131956831289446) (lf 872488965) (lf 872488965)) (node (lf 59927477755949) (lf 76970511982604) (lf 59927477755949) (lf 59927477755949)) (node (lf 1549304248956272664) (lf 84668704227354) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 115457138711704186634747966)) (node (node (lf 10182981059645553180690) (lf 7896017197248293535772) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 3825639461) (lf 98418102616112) (lf 3825639461) (lf 3825639461)) (node (lf 17181712544) (lf 90167336026148) (lf 17181712544) (lf 17181712544)) (lf 3195163)) (node (node (lf 121506840682651) (lf 9150449846254446313516) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723839311925) (lf 8707583853505326350344) (lf 68723839311925) (lf 68723839311925)) (node (lf 62129856929895) (lf 120952588042320) (lf 62129856929895) (lf 62129856929895)) (lf 3227987)) (node (node (lf 99517413531813) (lf 1080987069293920352) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197630113) (lf 792710505600253964) (lf 141300197630113) (lf 141300197630113)) (lf 16980549861) (lf 94568200896536))) (node (node (node (lf 4764917767) (lf 6420223625954293252120) (lf 4764917767) (lf 4764917767)) (node (lf 846773498580074636) (lf 135799082172428) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12839492374438441861148) (lf 738678306127511584) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70927023611969)) (node (node (lf 2214797321) (lf 9298167905236374257692) (lf 2214797321) (lf 2214797321)) (node (lf 2023609) (lf 129750358917190) (lf 2023609) (lf 2023609)) (node (lf 134706081079461) (lf 96762392526896) (lf 134706081079461) (lf 134706081079461)) (lf 3309861)) (node (node (lf 10551960982613777399830) (lf 9298276000423524368428) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 139101174472877) (lf 846751502105542664) (lf 139101174472877) (lf 139101174472877)) (lf 7584211025) (lf 3342687)) (node (node (lf 15503581351) (lf 8486529212276024311894) (lf 15503581351) (lf 15503581351)) (node (lf 1468220762288046086) (lf 1152998479011299340) (lf 1468220762288046086) (lf 1468220762288046086)) (lf 991349) (lf 131951999451166))) (node (node (node (lf 92919001325701) (lf 963880281621315608) (lf 92919001325701) (lf 92919001325701)) (node (lf 62125695688745) (lf 98417028677664) (lf 62125695688745) (lf 62125695688745)) (node (lf 69825364451415) (lf 87967239028768) (lf 69825364451415) (lf 69825364451415)) (lf 9482770506747171700928)) (node (node (lf 10404369013426501156891) (lf 8412499016312405999656) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12416622761) (lf 129754385465452) (lf 12416622761) (lf 12416622761)) (node (lf 8121098343) (lf 1153018270220795952) (lf 8121098343) (lf 8121098343)) (lf 3359031)) (node (node (lf 10625756967207516209176) (lf 9371909858729212428340) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953575611) (lf 990866691121184776) (lf 12953575611) (lf 12953575611)) (lf 17181843692) (lf 3309935)) (node (node (lf 101716705222821) (lf 9150666049822886068324) (lf 101716705222821) (lf 101716705222821)) (node (lf 14295916691) (lf 720660607472500762) (lf 14295916691) (lf 14295916691)) (lf 16980598971) (lf 102266661453876)))) (node (node (node (node (lf 286739) (lf 123159530176596) (lf 286739) (lf 286739)) (node (lf 3288702989) (lf 990890333439754248) (lf 3288702989) (lf 3288702989)) (node (lf 6510272597) (lf 846761397039104026) (lf 6510272597) (lf 6510272597)) (lf 141304224719069)) (node (node (lf 1204243) (lf 8855473066865280729112) (lf 1204243) (lf 1204243)) (node (lf 1080969475564863656) (lf 135800692539428) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 6510321697) (lf 8117360116132747804708) (lf 6510321697) (lf 6510321697)) (lf 3195149)) (node (node (lf 2214830093) (lf 8855464068462118993960) (lf 2214830093) (lf 2214830093)) (node (lf 1126004372998078618) (lf 8117261021547782684680) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13429788193594314407980) (lf 6308888646) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3162443)) (node (node (lf 1017911383462019235) (lf 9298167925027583557696) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 96718788228421268288176160) (lf 720652911562194956) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 1728691) (lf 12080144436))) (node (node (node (lf 2483134469) (lf 139654083887216) (lf 2483134469) (lf 2483134469)) (node (lf 59926403915789) (lf 76971183071244) (lf 59926403915789) (lf 59926403915789)) (node (lf 8255152219) (lf 990876586725834778) (lf 8255152219) (lf 8255152219)) (lf 1153061709118619838)) (node (node (lf 2080579607) (lf 8412553052910864777244) (lf 2080579607) (lf 2080579607)) (node (lf 103916265447589) (lf 103366106153020) (lf 103916265447589) (lf 103916265447589)) (node (lf 15369789603) (lf 90167336108068) (lf 15369789603) (lf 15369789603)) (lf 3326235)) (node (node (lf 103914654638221) (lf 1080973873275338796) (lf 103914654638221) (lf 103914654638221)) (node (lf 33538661785629) (lf 738665110377365512) (lf 33538661785629) (lf 33538661785629)) (node (lf 69826438324327) (lf 129749620605008) (lf 69826438324327) (lf 69826438324327)) (lf 3539291)) (node (node (lf 125906229502117) (lf 1117018065336205412) (lf 125906229502117) (lf 125906229502117)) (node (lf 9445602264933327044768) (lf 792710507613519884) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 16443547829) (lf 105563317338136))) (node (node (node (lf 11208302727) (lf 8855193843688383250456) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 806241100657721370) (lf 1433647) (lf 1433647)) (node (lf 123709890928797) (lf 792721500716531744) (lf 123709890928797) (lf 123709890928797)) (lf 70926889525313)) (node (node (lf 88520954929289) (lf 9150666010240467468316) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564839) (lf 12013256784) (lf 1564839) (lf 1564839)) (node (lf 6913024071) (lf 96764405792816) (lf 6913024071) (lf 6913024071)) (lf 3244331)) (node (node (lf 10805829783) (lf 1035937877135769646) (lf 10805829783) (lf 10805829783)) (node (lf 9298023808194401697964) (lf 846751504118808584) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 62129856716849) (lf 3228009)) (node (node (lf 2751782949) (lf 9150666042126304673878) (lf 2751782949) (lf 2751782949)) (node (lf 876611) (lf 76973196574732) (lf 876611) (lf 876611)) (lf 1153058410315284664) (lf 102265856147496))) (node (node (node (lf 900803497552822404) (lf 1080973871933161496) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 62126769446953) (lf 87968916832288) (lf 62126769446953) (lf 62126769446953)) (node (lf 12913288357932669026390) (lf 990879885126402080) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 3162371)) (node (node (lf 837756402579759250) (lf 8855247895680004816936) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953526425) (lf 5903588682303826657288) (lf 12953526425) (lf 12953526425)) (node (lf 7584129065) (lf 990895278289109052) (lf 7584129065) (lf 7584129065)) (lf 3359035)) (node (node (lf 123705863954585) (lf 8855473082258443518004) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819325103) (lf 1062924286098653192) (lf 12819325103) (lf 12819325103)) (lf 1007733) (lf 3424627)) (node (node (lf 6789194545579406164104) (lf 9372081028500401651824) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 696403) (lf 720660610156855322) (lf 696403) (lf 696403)) (lf 68727732019293) (lf 138550545711156)))) (node (node (node (node (lf 1106053) (lf 126458199326806) (lf 1106053) (lf 1106053)) (node (lf 7315234853) (lf 98415418392584) (lf 7315234853) (lf 7315234853)) (node (lf 6510272537) (lf 8707709964190497603610) (lf 6510272537) (lf 6510272537)) (lf 139104664527069)) (node (node (lf 10403111059) (lf 8486258964412544385052) (lf 10403111059) (lf 10403111059)) (node (lf 417827) (lf 1062947929356861476) (lf 417827) (lf 417827)) (node (lf 8657838161) (lf 846766894597242916) (lf 8657838161) (lf 8657838161)) (lf 3326221)) (node (node (lf 51129505521677) (lf 9150666016837537234984) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723839311931) (lf 9445426594857286320136) (lf 68723839311931) (lf 68723839311931)) (node (lf 132507057823917) (lf 120952588042310) (lf 132507057823917) (lf 132507057823917)) (lf 3293515)) (node (node (lf 55528894308389) (lf 9298239982621621616704) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115691323553) (lf 6493992581253686394892) (lf 106115691323553) (lf 106115691323553)) (lf 8389566565) (lf 1080962874132160564))) (node (node (node (lf 1122437) (lf 6346382606463792283672) (lf 1122437) (lf 1122437)) (node (lf 130304007577765) (lf 990890333708189708) (lf 130304007577765) (lf 130304007577765)) (node (lf 6376087579) (lf 84669778083866) (lf 6376087579) (lf 6376087579)) (lf 70927023841401)) (node (node (lf 14429659287) (lf 8265006121918684200988) (lf 14429659287) (lf 14429659287)) (node (lf 1098979476296319140) (lf 135802303397948) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 59930162520101) (lf 990882085357715492) (lf 59930162520101) (lf 59930162520101)) (lf 3244321)) (node (node (lf 846764701413228684) (lf 8486511174787770613804) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 95507501207548606221221916) (lf 8707601867903835865096) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 13503584177088541573166) (lf 1153051255569743952) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3277149)) (node (node (lf 8412526037914533249156) (lf 8265105231896812109908) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 811075) (lf 846753702068322316) (lf 811075) (lf 811075)) (lf 1040503) (lf 123155503644696))) (node (node (node (lf 22541666164743) (lf 900814493674995736) (lf 22541666164743) (lf 22541666164743)) (node (lf 7449600047) (lf 84667764465690) (lf 7449600047) (lf 7449600047)) (node (lf 123160135106716) (lf 792721502729797664) (lf 123160135106716) (lf 123160135106716)) (lf 70926084087873)) (node (node (lf 101165808427158) (lf 9372062967922403770396) (lf 101165808427158) (lf 101165808427158)) (node (lf 2023591) (lf 12013387856) (lf 2023591) (lf 2023591)) (node (lf 16510673122) (lf 1062946276331094064) (lf 16510673122) (lf 16510673122)) (lf 3440943)) (node (node (lf 855771900802187414) (lf 9297996781644673400884) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 9298023808193998979228) (lf 1062924286098456584) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 70926084186193) (lf 3244397)) (node (node (lf 3825541157) (lf 9150666047623862812768) (lf 3825541157) (lf 3825541157)) (node (lf 22549364817) (lf 990868891218182156) (lf 22549364817) (lf 22549364817)) (lf 8389615723) (lf 131952670539816))) (node (node (node (lf 900812294652502148) (lf 8855392002071987912728) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 97318524526761) (lf 98417028874272) (lf 97318524526761) (lf 97318524526761)) (node (lf 1843297) (lf 1153009474127659040) (lf 1843297) (lf 1843297)) (lf 3293443)) (node (node (lf 102265185853586) (lf 8855301938875533361192) (lf 102265185853586) (lf 102265185853586)) (node (lf 16711622809) (lf 630578719320277000) (lf 16711622809) (lf 16711622809)) (node (lf 1621357445350457384) (lf 1153024867290366012) (lf 1621357445350457384) (lf 1621357445350457384)) (lf 3195197)) (node (node (lf 864779649745649816) (lf 1035937877941076026) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17114325151) (lf 1152996279988371464) (lf 17114325151) (lf 17114325151)) (lf 2007267) (lf 3449251)) (node (node (lf 828759099802173576) (lf 630578722608611336) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 7852499029) (lf 738675006653104154) (lf 7852499029) (lf 7852499029)) (lf 68727329366109) (lf 138550948364346)))) (node (node (node (node (lf 1335431) (lf 131956428636256) (lf 1335431) (lf 1335431)) (node (lf 33538393350181) (lf 806232303625043980) (lf 33538393350181) (lf 33538393350181)) (node (lf 8120868889) (lf 84668704145434) (lf 8120868889) (lf 8120868889)) (lf 9445872510601273245884)) (node (node (lf 5704687641) (lf 900814493943431196) (lf 5704687641) (lf 5704687641)) (node (lf 1466531) (lf 846775148047990832) (lf 1466531) (lf 1466531)) (node (lf 141302345474209) (lf 90165322760228) (lf 141302345474209) (lf 141302345474209)) (lf 3277077)) (node (node (lf 6241624093) (lf 9297969755648862617644) (lf 6241624093) (lf 6241624093)) (node (lf 33539064438813) (lf 720650711867850760) (lf 33539064438813) (lf 33539064438813)) (node (lf 131957302001836) (lf 7382745158) (lf 131957302001836) (lf 131957302001836)) (lf 3244369)) (node (node (lf 88255274414894044026257412) (lf 1008923977697722454) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197728433) (lf 738667311011233804) (lf 141300197728433) (lf 141300197728433)) (lf 16980582645) (lf 138551887888451))) (node (node (node (lf 1105927) (lf 7895909108658213191704) (lf 1105927) (lf 1105927)) (node (lf 103915460010125) (lf 1062947927746248716) (lf 103915460010125) (lf 103915460010125)) (node (lf 1810525) (lf 6936714450018637217824) (lf 1810525) (lf 1810525)) (lf 70927023808609)) (node (node (lf 14429708439) (lf 1117002669220626460) (lf 14429708439) (lf 14429708439)) (node (lf 1515699) (lf 12013256774) (lf 1515699) (lf 1515699)) (node (lf 15906676963) (lf 846773492338098224) (lf 15906676963) (lf 15906676963)) (lf 3178789)) (node (node (lf 1302559) (lf 8855464070661142249516) (lf 1302559) (lf 1302559)) (node (lf 103916399599773) (lf 8117360100739585015816) (lf 103916399599773) (lf 103916399599773)) (node (lf 70926084202605) (lf 1153042459476607068) (lf 70926084202605) (lf 70926084202605)) (lf 3211615)) (node (node (lf 3154436131) (lf 9150593983432754987092) (lf 3154436131) (lf 3154436131)) (node (lf 15302459524) (lf 990868890010042380) (lf 15302459524) (lf 15302459524)) (lf 2089207) (lf 139648178307096))) (node (node (node (lf 9740061028098481635332) (lf 7896017195049270280216) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 104465417232550) (lf 98416626352154) (lf 104465417232550) (lf 104465417232550)) (node (lf 69825498701915) (lf 8707709967489032486944) (lf 69825498701915) (lf 69825498701915)) (lf 141303956250849)) (node (node (lf 1269787) (lf 6420241649148895789096) (lf 1269787) (lf 1269787)) (node (lf 3825639465) (lf 1153042462899437660) (lf 3825639465) (lf 3825639465)) (node (lf 135255434215590) (lf 8707854091473201627184) (lf 135255434215590) (lf 135255434215590)) (lf 3309873)) (node (node (lf 10625756950164884652056) (lf 9298023803242437673012) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4228341807) (lf 74773099577352) (lf 4228341807) (lf 4228341807)) (lf 8657969201) (lf 3162479)) (node (node (lf 3825541129) (lf 9372063005305799114848) (lf 3825541129) (lf 3825541129)) (node (lf 184725470445649) (lf 1062926485256241164) (lf 184725470445649) (lf 184725470445649)) (lf 8523833435) (lf 126455380754476))) (node (node (node (lf 147337511141389) (lf 9150548914451132366872) (lf 147337511141389) (lf 147337511141389)) (node (lf 132503030849705) (lf 135800424349728) (lf 132503030849705) (lf 132503030849705)) (node (lf 53332690051105) (lf 9445723845626832846880) (lf 53332690051105) (lf 53332690051105)) (lf 3383707)) (node (node (lf 33537319477275) (lf 1080973873006903336) (lf 33537319477275) (lf 33537319477275)) (node (lf 4228341787) (lf 8707493781512778776584) (lf 4228341787) (lf 4228341787)) (node (lf 8255283307) (lf 103361475641404) (lf 8255283307) (lf 8255283307)) (lf 3522881)) (node (node (lf 1008911880453079192) (lf 8265105220901695832128) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 70922862583841) (lf 693631313126834188) (lf 70922862583841) (lf 70922862583841)) (lf 2023651) (lf 3416479)) (node (node (lf 1342104577880981538) (lf 806241099449761800) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1761367) (lf 738675008666370074) (lf 1761367) (lf 1761367)) (lf 114852675792889672658419772) (lf 131954281152576))))))
set_option maxRecDepth 524288 in
private def p26917 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a441f687750d3a02920e4c25b03910e8e0a580f102fa007404b83970746023412d82da8ecf1d143b34e5f99fa35fc5d98e5f074e127c73980f902fa052c7374e739afe2ecc7398e791cf70f2c1df4e79896639de280821d1b59397e6808b47008a33f46bf8bb30766397c07c8e6d078e1c1c3ba87631cde052c078801d011a093c67f8cfb09fa39d631185369cbf340467e8d7f176639cc1e583bd077e397c2418cfa9ce700f4738cc99045e12ec6d684fd19fd39be0818c109cd701347354e6d880633ea735c04f05b539a610e808080ef00a403b4e67826237e2732c0271cc1398e065872500b61a2e37d868a9cc301ec34bc6970df61c941ec4e5f956235c42e488bf089e26a272ec07b0d1f1a3c3bd868300ef032c02d407580ea005c03b4e5b8bf6111a72cc0451ba1357e066848f02cd06ee0228e3883670af42b88d5f0dd1006e0dd801b0365395e0a982da9cab003c0744e53801601626c3c6d30d591bb615e87010dd91a9e3bd86a68e67361c39946b58d6a059a728c1dd00c1393e3418e4d8ef61a3a725c1a903e5392606a87b89c8f00a46b24e45805238e2721c03d077d39067208bd3021a2e12720c109024230ba71fc5fb0a1d38f61f980a49c7712cc0db4e39819a016a352c6a5014a1de434c4e37870209ca71ac11b023e2f22719c13901091db63b685709c5b38b40744e31803e06d2717c0cd0f5d38b600782049c5712cc2864e2987e611126dac0b31b69389e2428d529c4b1114711cde70e3938862598e1f87da0f0a3aac7550ef61c7270ec2730db61dec3478e1b823601fa70cc6830d371dec34d46858eea1a140304e1785a20ea270ac6850eea1b72709c03d0785384606480a49c1f1dd434e4e0d812603a2705c1c104bd38260ee8e0781960186014806086170a7418546b38d4a1de43594e058e4a1af637d86bc9b1b170c6c641638702058a701c24f0405380612982729bff08442874dfd8126028a6fdc5e7061537e601980849bef048c04246f78ef61bda6d2c05f0d9736943654df585de0ea26f9c47d088d37c66b687529bdf09343f04ded801e358a37cc7650df137ae37d86968d731d9435c4de98d961de436c4de78ef61cca205c5c30815379624c83de9bc704642234de1892e0f7a6efc6970df61c941ef4ddd826202126edc02700f937661ef82751baf1b7c3914dd58e3a0f7a26cc2cb0b1a13626e9c2a3036d3746013805c9b9f12646324d9581fa36546db46ab8eca1aaa6e6cdc100f9372e11982889b93143c6a5807e9b8f143c6e2c75b0e71370e150829f004537066a5850e9b7f123424c8c789b7b12345e94d6f804e07746b74dbb8bda143a36fc7450dbd36e639283d69b6f00b4087807a9b6b01c403782f301ad36ce0a7815105b536c601b83be9b5f124c1ef4dad805a02046a5850c8eb71d143ad4dab85e6036a204c0bb081118be2df83730c5d36a62ea85b70c7214b43134da785360ba415a4309853a0c224f4c18513d136963bc86808e331c641e94da380fa36861eb8d9f8d2e1bec392430986e20c226cec05d1b371dd43424d778b7a35da2e9c5bd0ba53666176806c9b2f1dec3aa47878166035a181c29506051e163c387849b2b1a343bc86a51b27024c0724d918e061d4a6c7c0e51a9a1a326c6c3e5081535d639e87790e351bfe37f87010f051b8e3bb86e28ddf1e1c37745cd8b7a17325c1c5630ab2153469a45cf8b7a173a358c2bd1aea1ac2372c11f170519f633e86e48bcb16fc2f2862a89b7170426d4d8b853a17a418742b985360ae26c4c517036d361e3bd86b49b0b19f437f476b8b7a169417585cc8cff19fc3b5857089b712b426d462f8bd218ba373c67f0dce0af20e3c1c709b9355e2c482da972f16bc15b41ad853a06b215bc29b056d23e610a8217175906b62f481ac91e3324c10e8b9690cb0874280850e8d3f02c406c41c98316072230fc7650d3d0ace14d82b28c37187c2ba861a90c3219443083251089169e2de85a110f116162d3861d0b0a13322d4c29d06110bd62de82f4872316a430e435b86b60e4443dc2bd1aae1bf2258c5bd10f507162e081c5096213621d8c8f911e6104447840dd8aea161c1fe40d581ba0b1406a43ad87620b041d642f585ea168c2e84d839322276c32989de9b030b0416781f493d726544f5863b13d935fe0988d7d807602123a8c2f303ed19e633c87509af7090c01c80869af30b3c1d54d7785e2174a36bc03b077d096612c82bd0dae35d63bb86ea911300ec043487f846a021a0fcc1c309b907ce0f982c303f121e617a85d090eb21d443c887f081e22226b9c2f70ba521ee17b85d090eb21cc43d841110e921ce20a841b10e535c62d085ca9adf01f4138868f0ef61b6a6b6c7790d9535ae34987378eca1cda6b4c02b03b20172369c6790da51b1e3a286c68d9b1dec36649e9805e27a403e4d6783a23596022805c9ac7140c12982008b9f167c2e74d6185e607c26afc77f0ed91c0e3bc87029abb1b043bd86829ab7150c2864d598a0214326abc7870dcd35560f480709aa7031c0af4d518d961de4346492d89a224b26a7c0cf05b535363bc86a49a971d6c3a2869493d3067448bc6910d871dd436141ad86e60c3a0d1c1a3035a008a48ac2ef02e2035a270c4e113d213bc48a44e189c2139448b4d4989c226d26a3c1c309b127362dc85bb1399) (q (ReplayFast.packedGroup 6 0x18442904eeb854602a2774c037099208dc0f483c3003606d42d8801f00da034415a4ee78e0e1cd2772c403078d3b8e10785031bb637ac38c4ee1844204747604edf8e1e1cfa748c3b31d2213441e487051dbb140c3874b4797660f2c5a34e998a3e148c308856c968f33b45a380bd1c9e32640ec8e9919fd3b6e01081b49c9f13247214dd19bb6393c6e84ed99c9a3b5e107807c9dab083c0404ed383ba152406580610d121b7c107825304e13b461b787009d9f3a44754c5030dd1387e1d1814b01e211dc00c8e1f08493a6602284d11d31364e0818d929cbb0114013811d1cb93a8601e8ea88d1f1a3c6764e9d859e07c2347cea1017a1a3c0198087047a32fc74e8ecb9d9633fa766c73f08e13aae3828e4d01013a863478bb3017a33fc2818ecd1d423aac0178c989d9b33fc6768e9d197e3b2e12985030a921344764c5350ec21d8c36687071ac6002c1e44eab8d1e00dc05e804b1d3a2abc5588ea119320614763808d049e096c12e82011a9e1b3c03686c3039609dc13f8eab03393b1e025816902a2053c762c76d00d93b0e308851c9d8300bc0c280811d7f35446b14ebd8cde3ae2750c037046e13240f48ea107851a3e676868f017a35ec64c8185168e00a40918c1101260ecc022866f0d0202f46bd8c9900523aec65f81d10196017a75dc23d11113ae634680809d6f00f426483c28bd30a8c055437386e617a43194eb5849e09c2347c68f17653ace3488d9b1c0d1a3e5a380271d3a03e467680450d1e0202758c033010d3a767408e9c9d5f1aac1e94eab8966147a74ecbb31d3a02f45d98209007a13241e1820f1d5632fc02581e900da006c756c5b11b4d3aae01e80bd1d53132473d4ea7886203a2752c42b0889353e0688d4e9d2710ac7494ea39bd601ea750c1b50036007c2d88da700d93a7e3a187089d3b085464c4e9b87da029274ccdd1079233f6381868088cb0f9c04e438d8126041c07240bd871a2ecc6be846519f6052c6088437071a2ecc09f8cfd1d321aac28083d3076633b205cc0b9017a008a74cc0f90246364c6084e97839609c274ac18504013a4e23c84449d1f19bc340805c8b5b0ef42d684cc9c4300c40d08e21015519ee28081850cf61c62741c6810e060f1a232c38d176611946be4e7f884a1ca439a44659d0633fc67e84650a8632fc1c68bb31cfe33e427e8123182210c40498e8e88cb0e345d98e89071a2ecc2328d7c9d2310ac67d44659d060e345d98ced076633f473f8cf919fe13f40918c110862024c38c86af01ca13f467683b30dd21d4c28684b30e621c3c3b0803b07860fb42228e8f197e094c29b846519f53a3e01d8ced076621fc64c8031030a3a3638c86d50cf6080401f824f011939fe1c68e7e9d0f3a1c1004e8b8e621112744c0f91af93a1e36a87189d0b1bec3c44e83871a2ecc740c20911110e361c68cf91d0233f23a7c42b0e9d3a0667f821d1b5213f46f58ced19f60ecc21587189cfb143c6fdc3d1088d130e26184cb0b2136166c285709ae735342188d7301c936a608e807e9b1f353421880e91ae700443744d4988623832439c4d107911dfe1e4877b8a6a1d9c3854779806a07a40364765804e01ea1c6c38d0eca33f23bbc13f029a33ec6088775886e1d323b9c2291bb51bfe114876e8d3b08746ed438d9cfa1dbc34e8e7d19fa33fc34a875b087e056427e850f0a1a165c12987670dbe09cc138853706ba0b8431d85d5071a1bfc30047719c9a1dbe016807c8edb07940f682da8ecb14f467f475f89fa1d3e1d986e88e9b00b46c7474b841623e23a4c42110e518a62db86288c4f16dc31343c587660f121e4c3b307911c5e2718d48855b0a4c15643c787660f1a380c29d1bf51bce38086f28df71ddc38b42bd8eee0af233dc6fb0cf51b5637d86d48d931bec36446af8df61aba351c6fb0d451c3e3bd870e8ce31dec33846c18ef61b02389c7490e251d163bf876c89571d14255472b8eca1caa1f1c77507c519ce3ba86728e7b1dd43a747298eea1ca2383c7750e0d1c563bc87148dd31de4374466f8ef219ba397c7790ebd1cb63bc873c8ae31dcc2b847278ee215c238bc76f0ae112ae3a684aa8e2b1d2c255443d8e5e10f2389c72d08790f8e39383e287a71c541e947118e260f4a387c71107a51bae38b83d28dd31c3c1e942bd8dd60af233ac6e90579005633a80148ce319c400a467b8cf6005233bc677002919ce33980148cdf19bc00a440986c636a21f4c3e90811071e2e081c69ae316f46b94d478b7a35c243cc5bd10f107e62e081f88c5716fc315430f853a0c3a186c29d061918ce2df86328c5b16fc31645d18b7a17422e5c5bd0b9518c62df8630813b0a8404e42b585360ad226fc5c109bd135e2e084d68b0717046a344dd8b8213720c7c29f031d101e2e18406881b170c20644d98b0613624e6c5b5139939fe6bf8bb28d3b1a7467647438eca1d0a6c7c1030126363c0404e7d843a33f2739c03d07f6132c1e14e718c4627b272fc5c910551a7665f8ab1155e35fc5d98e5f00961a7407c81031822052c078808d0032025c12e825b05b639be06881ed00d91a76737869d15622abc0a580f3074603c424f809b0812340467d862f19fe100c31188c28d3b33f46bf869d176539be67e8d7f1766049c34ece71006e3044049802d009607a473b821d00da12cc04080c30786) (ReplayFast.packedGroup 6 0x2be2da82e3015e0af23a4c7491202139c47e4f9f89020f5a457c093005a22bc0744f9d85522a024d2c29d05362692492cf9d17492486099835292332464494891f0626249248cc91912420c7448d4919862e0c9c48c40b5816a02c401149a98266185422e49a582660e8430a8350933f1aac39048cb83a60aa40d040bb8176008a15ac1b70aee0ad2457c6ab0d260202210c5b1056d0d6e1ad842110d2105443844218832105c4d4435b933e219c21089a4837b09940de835a9153232c454831d115d26fe24083dc937707740e98b36936f19f43c148758dde1df23a4c4f309d226ca20ec8750e92107420b8413137d10764dd841d13891d2620f8749083226da47dc8fb1f3e26b427889b49f3f13bc27989ae91f723fc48084ed11f53e762018baa9f3715841ec4f9987e63e4a7cbc4fd0dd13e562ad83da9f2704747ba8f919ad611127c7c71d07b13e36215870e9f1712341eb4f8980de01c40e08d609f0f100c2124f8580663c527c1c135047202227c0c2f303e937066e080809eff0e741454f7d824e03c21c6c43107193dee1f98e929ef3023412d8d4e9eef14041024f75805a047403d43c7808a0f1a7b9c6310c560b042ba85cc9ee3094c1014f6f8b4e0bd41e04f2f805e12ec79745e18bc20c0a7b6c55b07b137ce2158df29ed7151c1ec4f4587663d127b4c4d11ec93d9e0228f6390e6151c7b14f6589ee19e43854f639e760f621d1c12707453d8609384569283250438e4e3989323d6471c4f5f804e045c03d4f5d80523d6e24c81bb1eb33ce41eb4f579b3601da7aac04500ed3af610a81851d793d4e0168103012601ec34686910e06383c1e38f0b082e02926e9cdd301513d2e7268f4b0e3a0f5a7a8c3fb07f216427a5c0450d1a1a443818d9b1e953d3e0c286709cc700a47314f4d819602927a5c05b082e0f1a7a3c2171e8d3d2624983d69e8f154c28084bb0a1a3cf4364c6c90eb93d062a98f409e8b21cc27e8f1c9e871c6c1ea4f4180562abc1ec8f398d161c92744c5010aa601141ec871d0e361c7c6cb87031b36143474483c89ccb3ce47324f3f8c221152708c4c91c213cf60c2819c9e6f009c77acf2d1dea3cda79dc7070e3d3cde02286830e0a3cda711ce2308953ce6022807b0d1a1a443818d9b1e6f0f242748e589e6b1404799c50d1e631d541ec4f2f8a1a352c03e4f2d804e3cae1ec8d9f00f93ca6218870e8d1f00a43474f2787b23c963b8871c9d1313946b24bb38d96018203acbb31d1201d2791ceaf01d13c861e586d686bf0d7c12c4f1f8a021ba278ec7070e213c6e280870e9e33140410882009e2f1404100437181ea0dc40784cff8066304267dc00f040133e616a825e99db0294004805a98b7024c7354c118256021203ac07518b6304467c83f319f611fc6768cff00ea316c0ba87090192100c39584249e2b08f4043487b8e561c22358c87b0715051e35881469e2712fc26285909e230114014887319fa38e2787ce9b07853c360f987a49d9b1a9c7664db59b6a01ba785c40f078d3bfe1e583bc98232ecc77f8c111e1304ac6be4eff9dfe33b2783c40313453c1638386a89e071aac00a487f807621fa780cdeb010102fe05f840c9ab713f46ad4bb399da01d462d8cfb19fe2ecc0ba89410e093a2e2188e6b08fe35347454eff812601d462d8cfb19fe39ac354870702e93bf621b86e89df703f421b814508e21cfc3a086a70e0e039400483c69def1a8c39d4ecf86de0c2a765c68d0e061a5436988730016358a752c04b0ef1355601a804b1aa93a6623f8ea49d0706ec02284031d0539b60ec80610d0639343b24d95843a14324f4c02713d206ea379c145086e36522b8c3030de615c2735c145086e039272bc5030401387e0aa8e569c2308dc00d46b38d66057a65fc08f0149007e00f81b699330fcc7084b47842a0202558c09301491c0604780f686e30dc43804aaf83b235924f4c683128339346db468f9b3638e203ac68f1afa01d2180c6d30ced0bfe17f83010365241e12180390105240e11e808891c7187c3494777844201f20bac4031df101d65a38075019e012c0ba8cff19f600dc0388ced081a07e41cbc40309a2268205ec2ed03e101d65d980bd02ea393c64c8b471b6212cc03a8cbf0442074c4f44075817a393c64c8b47006e2ecc3478aaf156201d403781ed1cd60e5c0bb82150eed05d667d8bb302ea33e4676811d07e633fc1d5c4031d263b9c77c4175817a05d465f8b4717661a3c01b8ced1cda0eac03580d1019e387c64c822103a625041dc83fb1b1a12c44718903120e13b42e489051a021464748c49f08b1387e67684c91ce60ad400d82091d950eae5588aaf0d1e2d1c0ba8037009601b41d58c99017a32fc5d989410772091c74c4941844233b405e868f078612fc26b845b19fe145428d854909a225021d5c04b03c607ac6d9808d02ee05e41b4849f075505d60ba8cf917661a3c5a38aaf1562047467f802d006e0fcc77b8ced01860ecc7488ecf00121a640524175968e33fc3478aaf15622ecc01b8ef719da030c0358e6d02ea3be41f683b91c3d3be626883c49c3f00b43478aaf15621c14384869b0e56387c6088093020602920bac0bd0d1e0f0c22b845b02ea145428d828e9def012c03681ed03ca36cc046827d02ed3bd6726807c9de717247384ef18b5e0ae2777c5651ddb))) (q (q (ReplayFast.packedGroup 6 0x41ea87ac2d50586035a879c4d1217543c61048e2aa1df12cc6ac50ed8806431271bc2271c6d058e0a28162a1d7140410b8e94a1d31c8c3b390baa1cf10c40868fd4a1cb12246df50e387da108a860c20d218142ee28190ba82c703fc0b150e184461d6c28090db1ab1437e1138e3ea1bb0fa40114d598422356286dc6d30d8e3cf41338e94a1a710c486950d98a023cf486bc6c90a211cce0b387330895435612985368bd317a40dc50d382021112868c0b3012e03c2757c4371d5d3f363a787311f99433e095845aa19b04a412450cb8222059a864cdf11d291a960638c5b01f6024c35250c7841a03fc17d8f711b0e424a862c145086e11c2861c4371d5e316a6e3cfcd0bf6371a860c38101fe0bec1398e550db142fe3118998a17b04b407950bb84a614d285cc38904e942de02580351b853b6e00c8edaa16b0a6c14f81b8a16704540908c6ea163085465850af873a0d5a856c14b01e542ae8558109024230ca855cc19021634126f0c54b1bc142a610a82191939054612e81510119429e23d849116e5429610a8a98a14709fc45350a184761864292509f88f61244642509d8476409272bc1851cad426e2a383d4a1332c3462d8b5e9d5310ac7545097808a21ca843c1e7210d4256218842b184d424e21b814501cd4246150829d01e934fe244849d1a7d409e81380aa83d707ac03643dd89120f72847c71d1fb542362e48428a1171b5439250899bbe01ea843c2af003542164a08f6aa0671d3c38d5001873a0a227ecc10d2001232e1188fd885c300c446541bd85c206f275ec02f1d7940b62f2903281d3083407448af820622ba732c0271cc93cbe1178f2e9d1704047454ec1841e3b021e6c01307993f2e0138fca89570edc2554715876e1c521f1c3b507c526a61ae902c8bc3127c4d4436186c217826a4c1071a91420e01d83bc88430ba42104d8d816e36321f4c5c307d10a5e14a82972103140c10248358c46201641988050c9620d283fc39d051d41f60938458a0f70e2413950798c3241c283bc42b08e10a6614c82951d4d160e2568582a0eb1a8c3925073818e028a838c12d08b53406122808699ef33dc6804f9388563e4a837c69b0149342e242840308e134266d78d9f202d33de684848119ee0f5c201871b0e063be4685506d89a2209a835c9411f4d41a624c906792820ac2832c4990561418e7d29061933e316a82fc2491111417636186cea0b711ec1eb50598856111a82bc67f0efa180262dc0fb18b541561218522a0a736e434586a319d92ac607d8ab0a08f00ac823505180aa0f2a827c5a30b95413636186dca09715041ec5049843a3cda02fc68700bd411e0ec8f46a08b411467b80450d021c0c7728d08a08b3d5467b5043808a3b92820c4451f631cdc7d8503f9e72381a81ec029019633b26d0c48d1b423dd27dbc4811f6d40ee6ae819887cb0f94203503988561ba281bc55307b140d611080809e470bec2818f229cb711ec7cb87311cb540ce318862f06da0d4a818c5db0c01196e081810717a9173e32d82f10b9d40be2cf85ca86eb0dd4318502d8c7618a62ea8628a057186411d83569cab35b46a6820303fe0f4472a50298ece1c8c1ed4917922e067a2d2c61508b106ae17385af03560ada175c5a505d617421b7c36f0b51409e4718080a04b1864290502388ee0f6a810c0c11b19407e2a783dea03b393480dc10f00fd40662d184b081d310c417d80e91b0e3dc280bc11700fd40560168ed6a02704d48045011891a0f6a807c1851ac51dde01787769db30f6476c871c9c131a446cd8e088dcf0104373418189620602806c21f1fa1402601c9008a01700e411f80869abf0e0408c8d5ea01308fc04150078226354a7b8c5031ee13fb60228fed07b10ace17482b2a00b03240af50038a06061410a85350ed208020b4c04b1bf205a4046500185f6140c6c74fff81261a6c35386f701463ff6071815b066d3fee21880e89ff3100c40a4e3192820f6200bc0171c612abe0158aae8ef71dec7e24ff78c46277a7fac5350ed31b543b44ff3895a135a7f8c05f1c32028a67eccfd00bd3fbe1ec8db38e3a39346d94fed9e7201727f5c3d91e7239627f4c3d90d1f1a3c38f4fe7805e36ce10a807c9acb01146b28cfd10e5229e02581ed03ca36cc04643cf8806229a1e6c3cd00220f3c07482fb1fcb1ab47f1c6d304093f860978239010503a617d810d01d1052604b814901e13f7e17382b29f7b04bc0414d6b888e35ac03f44c78a063ef2260c4c7098216427eecddf1ee93f6e23d83dc878300dc1e04fd98bf613f46e04fd78a820f6a158c56107bd06360da801b031a0ac42c84fd58a02086c17d83d30dd61aac36980e9001e3dda7e9c24501113f461c082749f9f10c408080e49f9b046423f8e5b8856396a7e5c11501013f26108855b0a023f1e1ed87550a193f1602283c89f8708a403e4fb587123ed27e0c4471d473a8c39d43eb81360faa7d5c499019a3eac1ef4fbf8c2614921ccc39903ce0a3a7c8cf9100fd0d7e1af82049cc300b47304fbd8c4614ca7ddc2fd03653ee601d83c28dcf010c3734fb78a760f6a7dac49b02cd3ece35c8fb18e420f5a7d7cda100f520e615488389f5b0f5c7d5cf3900c13d667ac805a9f53153c1ec4fa789320f5a7d2c48907ad3e8e01b83c29f4308ac04042e386ee18c215ec1350105) (ReplayFast.packedGroup 6 0x47bc05180a505260a9c207816106ba1ac28f1cd2f1a4e34cc30891e2a353093c8d48c630a063a54367870702ea31c28d4c24f2351480626891ff904e09ec3ef4ff58a063fd472b51fd89de06625c4c4031a163a7c77c49c789fa271c10b91fd0a8208745cc8b890766134424c909b0e3a1c8c38d87670e0614cc77c911708ce2e7a8fec21d173546d63918de4a34701b48d18288a31f00dc6da49c7938e14f48da918f17322e245cf91fb87ba1c6c8fcc70302e947de89b87610ec61b343838f319e6208028e1cc47238647d63839124a3e73cac00083d91e7621ca8dacb9b1886327c016810f01021a5434687670e0614f427e83b309a23e5c29991b51955463e0169144938f13f402589c7039607b40f2853d097614343a987570eba35346b687030d861cf46f5918f011a387c8f9912916fe2f0462d8b8ca3e700bc040819d118e3cc60058872938f00dc283804b00da01c429e84bb23e602348d280b30f0e159c05b82c305820ba426e8157138e3cc48a749c7897647d45c78bbd1796121426884031382271c4b184a30cba0ee4154907100e947d625d853d09fa00bc28687530eba1c0c6f58081021e31c40ba8c62a3e7093c25d853d09fa4326864850ca3e30fb47d15173880602048b98ef882d3353c12d8168a3df00c408891eea0c341844df51ef8552028a8f6c403138502de05b840c9ef30e74025815102963de48b451eb830a42028f4c437020a479e17d8fe5830a140c1098fe51c19479602581511a9e096c14651e3a13a147403a84b323c30aa40cf4fa79c9a3e9a48bc11b0552245c04051df8eaa453a8eec2171e79476e27b91d98e7a1c7a8cbc403028a431421b80ff0e7e1d043538707232e03928ebc033059a0b644538277010d475639b8f7a943b287450d82daa3a7188c4e95179806a45e28e8c2131761473e1098074a39b084c51251cb8c3e1b125cac4730c462e546858bc6a3930bc420e51c7a38e15745f051c787aa471c1ee849d17b9471e5ca9161172147160818c12a38731046238175189547062ae9160a2ab05fc0bb851f08ee03e429d9154a2d3052c8b451539d521c6a034c06922a50a36025808d02da0a328dfc403078938ee0c18e3aa37b085454b517b847645ea8ddc08b01ed46e610a8caaa36f1d9c299516b847615948b551b588ce3be28d9c5471cc104ee25086130275179e025808d02da0a222bacf7d029605fc25091b101ee15d42f3837310f2199a8d8c0f701e20494185517b8aca45ea8d7c619228d46b669a8d2f1852140c8a151ab845e13f429e8daca35336dc6a88e56a34f08545425189843a46228c2c21d230934fe2498d3e9193125469348c7821e469a45bc8b7118e18ec46451a782062f9a6abc57d1aad228e19388a2a34b012c046828d234702cc8d0c2ef01ad467e530811715211d263a489b5136213ac47f519d8236040c58440e781c6039c007915d87a20812846c49721191de60f4801700361de4151915c83c3079c0f082daa33710c422451998e0e1b3a83fc133073a08ec30c8357214206ac83f519780123b9202bc1990012015c0515195843233da853c21900e907ee0fd8670914b0c9c4524b6da14e2d9c2438b6ca3270be484051918bea37ca7dfc23b1f7d463e1278e949f4f1c747d3518d842a2fca8c5c21517f1462610a8ca4a30f18541ab5185842a32b28c1c2151885460630c8522a2ff0bdc06b517d85ee1e1a8bdc39f051d45e614d829f036145de0ec8f3ca2eb08cc0968edb01e145ce381868ca2e308748a2516f85f63ddc00780e2a2db2504825516b873e0a2a82ed05d1e7945a60928176a2cf17b41a751658466421a8b1c7232095372e1ce8dcaa2c3121c1ea515f8be2440a87dd0fb0d29457606180aca2b7046c03a515988562d2a8abc53f09fa17cc6e651559bbe0202881c53f220545361ce914ca2a7370c6a7445d88ba4064336515189fa1504287514f89fa1504286514d84660a3a465c12111953ae617d81091caa3ae28a5c2c301b145262db85b90a65451e09684588957062425551458a823caa8a1c1031dfa3ae28a0c4572282116a6e9c00f0306374a82cc47f20b1450630a84a6a27f049c856513d827e052c60d87751a1d44ee0ee8d64a26b0e240b342af855e0b6a886c0950126443201cc0391f7937de89a8df6a273032c08380a49ee30bec7b8513789fa14d26e2cdc50a2544d600c814b024603c27a1d0fd0a823d0a899c9bf22633cec772512f8eaa0f52896ccc909a233827dec23f1f7944ae1298503030a3a1a894c4d109ed449e2fd810d088d3df60a58f7ca24b1c7c4df40d1806a03440f551238eaa144a890c36904bd37f607f80c7055237f288fc38318ed44762a182729cd71a9c735511b860a0b6a88cc1110149445e27e870ea22b1b7c1395113a02601d4888c381219703248654eaf96be2c347579098a21f0db43184dbb8256020c6dd845aa21b1c4c393509381fe0bec8494dbb841236ea885c2a9033144262ad82271fa137fe2808dfea20f0e041394899839606da0aec15d1131441607f8166a20713f42874e7d844e17ec08c8e7c84e7094c1068272a20310dc7ea50ff81ae01b287ec4311f2d223644689e70832272267cc2d119f143ee3ad85129cb710ac72d4f23886e3c8a87cc29b053e06da87bc135049141ee2a3906c9baf375c13845638ac6)) (q (ReplayFast.packedGroup 6 0x10dc388440f809607940a8803703da103c27c8575011a229c763806d23ca05b40b785e7041213d48a08bd90aca08ec28c863117ba2edc22c84971c8222da27ac54709e915d62a3804b02a21344293c24f04b6353c2818ec500da14d40a7827d0ece05fc391902289f30ecc5c08bcb0a0610dc78e8174881f012c0f2815109a2103c046825b1a9e137403681cb04ee09f413f817f08ee149c2a3909b111e1c8c38d86790e0613e420c8ef88a4f05fc3ef90a7230a41fc236c46d0a41103e018804b03ca05440f6814f1d8e1db476280c31a9e47940b6816f04b614ec14482090a4e13d48a085750126040c040868d0d2239343818e0f0e3a3be4052840f07a915d661a8565047614643188c39182a125c08d88b689eb134427e84bb0a1a1d4c3ab875b0e061cf43918ef909ea10541ea4527841214ec01883b30a4e46b42b2823b0a32145c6b885a9056601d408d82a91152224c27888ac8a4f13f425d850d23561d4c081870302ea309a277c8a7200111ce228852088db184c2504255878a149c4df41ed809605440a5808d04b6353c762806d012e09f413f857483cb079412a8f8503da32b42a389c7194907b629e84fd03ca09540198889041207b464f8c41093203241ea871d0e3e365c394850d09660f0c1f6842909c625aa0f6ca2f04a9079627782551f0a28cc444823919e60aa401885031a2231a424c8547041200cc0258d1d12d611b4046813f110a11cc036843703da079470f8c2088db140c4448239041200cc127827704f6395c03686cd110a0acc05b876111b6259423685369467095427784bb0a7a13f4019804b1466023409f888500da072c0f681e51c3e2e245c88c629713222411c8033009601b40e582090a7a13f44b58b89172300c47a34b8980ea306c6878031055210dc242847294672224104824f219113be12a8a2f09a2222411c82091f0a25ac2a38d2f00ea00c40ba82a9030a1c14360819909de067a517c53d138f13444b5c8890066012c4b5808d052622140368285104d25ae44489378412096c26e91fe910b35f4019878701660b0c160815719fe03ac011818f0b1615dc25783fd07851d8e7988da886c346640ba4255926e09548d28b9a84ab24dc4e38361177a2e3412a8bc3178200dc4b54255926e0d845c6825d126e0d845de854704aa08244e3804b1786474424c80370df609fc28f8521213a169c30984a3178e1d1e2e489d68df72f048bd806d178e129c6b886258c6217247fb4361926e09544e3862506c248041b082090de2012c046854709a2126401b918f0192468c149806b111e22142b284a68de345045ec462584aa24dc12783610a8e134431285030a6a1d8c38381751721189612783610b8f151c2688503093240a429a4539a18a1abc3a3436184122e3c1b084ab80962f2c046813f006e2e3c8d181ed03ca2e2470f843717010d865198a2f049e473c18881851796032428184d1090a05d420187050e161c2435386cd0ece1cac62d82070a6a14e4213842506c213b431285c707de1bc425586fa926f46a449b8c9f0a8e38c46204937a35224dc2a39085238524de8d482550412271c0258cad188600dc49b808d234636d465581ed03ca01d42428e1f232e2fda49bcc43049e46e40648503214e1344242817508061c2c3848efb0ece1cac5fb8539084a188c1f683f3216224dc65451a9842a09528c1c71d1ed5367e6cf8f6a990b129c64285c9092e27528bed141190136d6025808d0412468c1498db503da07940358e1f230613448d48d2f019245ac8be51a9827e13448d4916b094e12140648884a35330a421b8b88926f1844838425584aa46a449b91a597322e568a08b9e926f46a412a8037138e478c49b8bc3171a2f044b5c48900962f045c6808d027e03244b581ed03ca387c5bf809318b610dc35486a71c1e1cfc8f78b9522d62ec24b5c04b011a01b48d18787234a0ba417b823b0aca2ec42538bc7055217244b5493784aa271c8d491e3006e012c0468293126e48068a08b90926f134424c80c92282426c5ec871d0e361a6c3818873001247bc5db916b0476129c49b51e3849e096c26e91e3171a140c74a84990da61c8c84d51e38a8e48028d4c2550a8e3c9a8a0c5470d6347d40ba452d83560d5a12ac25500962e6c4e38bcd171e45045e5808d027e2ef42688037052603242018175090a2e24382870908561b3439587431792395c21384750b9214b43588bd0a2832ef412785031d2a1b3c38381751795095612a8c43193e00b4087917319553cc628186950d1a1b4c3818f3084ab271c8d482551a2200bc01b914088e7061423986bf033213940cf44739ada1cb4100853108e545060258d0f18c61214064810f011a04fc3ba808118361a4c0aa81530d721db40b0806d2346469411d856500ea0e1468a4255938e46a412a8c73009631c4046802f006e36d40ba87051c9a36a4637808101f2456c8a0823b0772460212ac9c7235209528becd33094e172424d888522fa2752358c56522d6184403a851d0552131415c896e852707e426e806d05861e1a12ac04b011a04fc0c2850309a200bc130810f01021a5434686910d261b1c3b386d30cf21c0c70786b91cae3be443982550012011c149853b0a8a100c64c91e2852714cc0648293014a17241f684f50b6f12cc7d1435d8c22199a149c5b70192) (ReplayFast.packedGroup 6 0xb5c53f8ae509022a6c0c2821508da2ba42018a9b0ae60b1c15b873d114e2b7455b8619026608ec85742d781ca053c0bf8a4715b22a6c0f6cfa71fcd053e072817f02a6053c0f64277a28228f20a7c0e50096053c0a982771582151c4df871d0d9a2a1c01b85810afe0b5c16c818f004608542228e5684ef03940a78153006e09dc2a384d1152a16042bf82d705b2012c0c7802320061116127808d04fb052c04e427781ca45040a9c5c10b862aec24b8ad0829f05fc072814f02a607b651e9141145905fe01b804b01ca16042bf857305ae0b647c284cd031e3ee401183fd19fe02720a9c14f01ca054c5438a690a8e2b040178db307b9054e0728153152a053c2a3821523e5054e8a0814f81ca2aec0a78a351f0a28bc56a414f81ca2b440728abb01ca2a3c3c88a7082771d4c8a740e58096179c072813b02a6344c6538bc51f0a22240a78d21041231ac2808553097614343ad872307ba347a0a9c153027603946538d1f005e05a66d98f9e82a704ec0728d12827703942228153029e2e8c0a78bdb006e07b41d9813b09dd053e025815102d104ee025815103da2e1c21b84810806053c236808d17be096c2398d4f00da428c13b827d0a4205dc09d817e89df00dc5e78d3118563e146be8fe1086e34d407c8fd500e9054e22280e502a632e46988bdb1f0a222410482391a860614018850108ea318425d85530552067c364850c88eb1264236c21711250d7624c80c907aa41d48f74153888a0ecc072846d02a62e8c6258f85111232ec10482390aa6140464e8dc7218632dc67f8bfe82a711b422280e502a6120420184750412085c444835d02aa2e4a23ac48111260d7423a8b931f0a321a23ac40300621d343a090c486bb2e1c7c28c3a82ab14e462d415388da111407281530412085c109888917762e4c5ef84890192100c4548bd702260fcc73f8f7a82a7039402580310902054c046824f02aa224c23a8f8517260d745eb44758062321c6a0835d8e9a044c39a8f7a82ab100c2408185006233fc5c9874d11261b3c38f874117be3a540ff91c707a20be42b2861108de03dc28e8621013617ac789415388061204072804b006e00c409f815502a61db403688850f0e0bbc17b8b930e9a224c38f874117be471c83b84750aca2f5c310835c88db11141d980e5195e2f3c63a80311f0a35f44448d3501f20824280874d21861cd46158f7b19fe34aa222c445116d053e240804b02a204fc0a784711d8a1db43a191e50e423eda222c04b006e05440f680e5088a32bc65c8bff0902100c4b5813f011a093c12d8d4f00da428c13b827d02ee05fc277821d215232ec099846c89df00b439e8eb9196e04cc64e4445805a012c0a8803703da039448b8445186e085408180810d2a1a3434886c70da6353470784ef011a093c12d8eb921d6353c6838d4300da0e7411d91550396236a277c0930096054409f8ec7029e0e347628d3d018605bc27c444581ca00dc025815103da245c01683b3030a08542778093020610dc3ba8081027e1a54349808d1d1a1b1c39b825b0a02353c03681cb04ee09f479e817702fe12cc23b83c322aa0fb422784451a8113be10a81850902100c39e8893114e30cc61d8c1908e608ec277496b886e3b346c94917805a0ecc0258d311856085439e810301021dd4695868d027e3bf4046850108e634d245bc0e5116e32bc8358c4a916f039445b8c8320d634c245bc21501ca1e4445b48db89663cf245bc18518ea00bc24084031126321c4538c6104761cf463e88a917de040c0408e4d0e3a3bbc8e08c88915308ec8d78eef094d229e017811b0552149c48b86950d1a1b1c381819909ca0f12449c5010976154c7e3474d8d861c1c3a6488f9b6e393438e8fa48f230854087802f01021a5434686910d8e1c0c3a6c7290192121420183c5084e13ac2718f3c8e7b04746d48711a3aa1a4a072c04b01ca179e01b8dc28b53052c07b45758212149e0178fa089eb45041d98c6f02ea140c2158f1c83cb121420189c081cb012c0f2815101ca05a601984f502d201b227ac04b02a2475c3b6449789a2100c40b440f9b0e3832072c40f03ca125c64f85471732327c025802d006e07b46518bf5137e024c08184370e3a39346f386a701023dec0729189194204fc04684738096054412d8d4f1d8a01b40a7827704fa09fc0bb847302fd125e0f2840f092e151c025815109ea149c0468bc1029e052c01b8503137e12045bf8ec50e3605bc3c88efc8a4f151c018804b02a2096c6a780371d8a01b45e0814f039609dc13e827f137e3d1c0bb817f0e3a2f0c07c8de70a423dec2288bbe89eb151c018804b03ca054427a808d114e04fc0a7814b006e3b1476380c323ca179c0b782090aea307c04981030e9a020421886910a4e345a2bac2090eea26fc38e8e4d010236a408d8c1d181e116411d86150acd13d6018804b03ca054412d8d4f006e3b14036814f04fa05dc0bf80f908ee426c38e8e4d168d125e018804b177a140c0c28215092e020434a86d30402093c89e808c892f046c08180751ef2306a207c497081e0794025803703da13d404688a7027e3b1c03680c30bce05bc1048b95005a45045fd809302061d3404084310d2232cc293ce0f09f33a6c22b44f58a8e134402581e502a2149a24bc40f076607946558503006e05d40f6870717ee)))) (q (q (q (ReplayFast.packedGroup 6 0xb4e0ec8d6485273c043ae428d876610ac13bcf1d2085081e268853d03b212ec7b28fc483cb08e4094808882ff01140ec8cfd10e505be4398d910a1905b641b82b31135054e154818500621a8434c86c70da619bc0cf819921d6420404a8091096e12f40e681d504ae3eea0a8c11f01cb17ec22540b19d521cc482c406981ca3a940f480c3016201a416985730afa16042d98acb13e22b640a88ae5090205fc0b78ae882a30544034c0b101ca01a40a9816d10fe31ac5e289411f4a347a0e4c5531c6105b60a980b11a25054e03480b101ca07a47528153039221fc0f28b9317be126475b8e111b1a0bac756917b17c2129c0b68bda83cb0724072806902a602c475280c303d241ac6418c870806120475b8e1107da3ab4212917b0e56322439091c0839301a40a980b101ca07a47528c751a6a3adc7088d8d05d63ab48bd8d39094e34c4245816d8b92100c4e2415382a602c4072887f02da2e4c24c8a41148a3a940618bdb02ff154c1ea871f0e521c6c38183b30e3a3c6c6cb85011f1a10d42198403078a109421384cf07ea138c2e4850d0a16086c82b416d843a1404072815301623a94061906b1906154c2018481137e1c7438d871f1b2e1c0c394850d078a138c2134153816231d405880e510fe2f3c10e8ea5018634c42428403021e406c34686910e061ca41e2842709ce138c73b40b181ca07a4058817f02da2b0443f815303ca28b45648547005a08744df873d0e3a2af47268d970102453c081811b09662954556814b22e905b6058816d039207948a08ae083cb03940f4817f016216042be857305a605be75b823709923ba41fe8edb073a18647be830f124105b607280b1039221fc13b804b0392150427e8507076603940f4817f1d4a02c42df85bd09a208740a7824f011a0a340a5816f02da159c33485ed10ca1d4c3ae87030e5e3e5c6f588731df214cc00084671cd2040c52d41c982a602c20bfc0b102a30b1c16c80e501ae3a920a7c4fd23ed02c6058806981ca3a9402580d102a207a401a8d5500d2072412d818b1fe6135c6e582b48163053c072887f016207949008b8c8163039443f804b03ca053c0f480351d4a02c40bf8bc309323adc7088ead05d2035c16886fa82ff02c4072887f009607940a781e9006a081c0bf824f0b8e0792103c0e5046e1bc2058c0e510fe053c149804b03ca07a401a8ea505ae05fc072814f10fe0a4c5e0824f01ca3a940a781e510fe0a4c16b849921361c8c3b3871d0d9a1a9c6cb854109fa07a401a8c5b1cea2dfc5e382ef073e081c17480d70f0e02c48dd833d01e1081e0d8801b030612cc103850b05f2459a177c54109fa2ec410d8dc7088a2efc7398da685af126484d871f0e521c746cb80c303d200d4104823322a2453c5d885fb096604445df8fa307da3ab421481b709c613c40e28909089e225a149c0e510fe012c0f2814f03d200d414982d703ca13442a091370ece46d2149c0e5228213441d9854109fa3a9406180350096082411982ef011a04fc1498787016e0bdc4e68a39176e1264088909b0e3a1c8c38d87251b2e445c3b387030d7a45448a785331df205842cb85d9135212d42008e8485df150449b41e5829e03940f2887f171d07960a780e503d200d475282ef10fe2ef45e684d11d6e08dc2648e111b1a06d475681c522f6129c0f28bca85df053c072887f177a053c072887f1796012c0a785e701ca21fc268853d09fa3a940618485080605d4382870b0e12365c3b3872b0a6a109412783ed095643c47d1414f81ca07a4752814f05de0e642398c691d6e38441758ead05d245ec06b8c6d094e319c16884870c4911ce07282ef073208740a785471d4a319c01689bf0e3a39346cb8081229e03e4463811b096643442398c58888b365c366914f1c763c5a177c14f01ca3a940f4803505de0e6422284d119023adc11b84c91c2206d41758ead038a45ec642444589ea11148be4399a10a053a177c497029e039475291410a82030c01682ef17d6024c0818e771cd212cc3488e0f23e20292177ca7514f2141c06f839901f2046c08e8c5d05de31e21ccc02d09a208742a084fd076639dc7348dc1096a12e43468e4d0e063e5c38e83c50bb2426c2008727091a1c4a177d0d10466035c1cc82ef05d2461c2b34497a2da053a239d16501ad053e07281e91d4a053c63184731a223adc11b84c900360bac75682e922f6035c68a84a71a1e0b44311848b0b9218c44ef447381ca053c29e8c631d4a030c10e8503005a043c73b901b1b8212cc34a86911f461b4c70783ed0ef202940568233001e01d418e9080829f053c638814f08e6125c0a7847309a203940f480350412086403a8d2f099245ec0da91651a66129c2e981c50b92126c4ea449781ca34bc75b8237099200b4087901b07da1a44707877888e708740728ea5018600d429e802d021e39dc80d84b30d1a1a443818e0f10e6002478744459d6e08dc264801b23023ab20a7c3b301ca3a9405b84d1029e13d40ba84030e0a393476e843717d200b4222821d043231cc4548074888b020407c915b21a208cc06b89331fe6421a0a7c0e507663a9406181750806121438287091df61cac212842707da172475b814f1dba08742158c291a6e34a4853861520e10b5e127817fa34602320a7c175203a1c12072c0e5029e2b2c0bf8ad9148e) (ReplayFast.packedGroup 6 0xec02580228107091404143999a9a3fea1c5cd4b229d0d8e0ec8060867345645a442ff801a3e5a072c11901c90bf630a807482cb011c034833902ca45b457b42df807a3bfa0b2c047067245b401480c7144e28ac2a084fd00d209845e0848907ba1c74391871b0e3e1c9434d86a70ece366c39486bd18b62dfc06a82fd00c200240068f971f1a2efc17f811117620d8c30a907107da02a421482df09d605921b1cbc1178e129c31191470bca222a17fc54107ba1c6c17e800d1f2e031c38f8d9b00c21c9435e87290e461d9c24484fd1c4e11ac23482ff0a650ce627e8047177a14f47978c9f0a7a043c0348e7909550bfe2758426855703c40968074852f34b423f8d3282cb1224063854109fa44dc299836308d6188c373815f02ca1bf4088838a832b065c0ca914e84af003c71e41b38eb61c8c8084189804e45120c3c1f91fe607140da40918c4601268db870a808f01a402480470312024475d8b26812301240488187008e062412b8889005601141d98209047a08e462f8503030a06cc5f68c811afa04ac63d847b08563e3474387050e3a3f1429583d484af3aec6244189808e061c048804900d2095c58c8185042e0ce458c8031163a0aa425d818884af01240488069212e1c144448d970412453c0e7c4b31e4106268a786c9033d011e0c380910092011c7888189076601a46be803b111203e4104823d0472151c28181cf162630445b48b6f03af3e3484741cf969a0aa401882fb1ffe460a0c4c069073d011e03480490122061c21c8189008e222411c83cb0731011e10b8185087e00c42a084fd076610ec26884bb1e8e3fd48a781d7039e095c3a987571ada1c0c39786e90e2a1b0c840829710e63be48a4819f0bc6011c1f086ed05560bfc21e443b842e122444941898872150427e83b300d206246be812b160a430c59a44398a82038a1cfcebb166d0e661d9806911121b5c10484b3229e1d4c3ab86c3006206140cf82a916923aa45a54339847222220c4c069166622241048239165a371c59a40e3808a3fa2058c2f91ada380a048c091009201a407180b116ba140c4448209047a08e45b080750a7a371c5af40b181c602440c38049076600a40638d7d111203e411e823900ea05fc0588cac81c702440c3804900d206240248f8300ea02440c38029018e35f4444812b041205fc0638029008a04441d98a8d15122fdc84b82fb0e0a1a9c70684390876038a048c18700920ecc0348b2114d629bc62180450052140c0c28d7d0076222407c8209047a08e46398075055206cc5f48c1118e231bc21585fb1f2e3a1c33d87530d7e1bd4048915f033206f419c41b3830a0e7a0c4cb31073235f2058cca9016232aa0c3c87f009301a424b8049171e3c4457c40e385f6024c34d86a71ffe19c488c80e30b3a0a940c38189028605040d94049892e012403484c7164201a40878ea109562d8425984d58a7a39da263c497009201a44f490970e0a365c7508c7309fa14f425584b31b2912ae1e58e42892f0124034849709a2151c75080d507961264064886910da21bc0fc8ff30ace197c425886b09e221c224bc49700d23d9c5774497a10a125a254c0271eb5125e02480691ece3a845938473805a45c21ddc0691d41012603480490776310c59889e917350eee0348f67163241ac578435da3ea410a17ec0771e72412a153c52b1cad0126169804883db040c0498ebc82c3100c433404985fa0584034804915de36845914049809201a406a81ed15f6124c06483cb0a8e21a443785650951058617e816100d22bbc02480d5019211cc0348aef019203540248af505520f2c1dd416185fa4214034914116490126034804902c22bbc57f8afb0926044c2a0803101920fcc1ea871d0e361a6c38180a5001221ca0b0c06906fe05820c9c48d1bbe36a20b0cda116d10126034849715de2bfc1ae8069042e150424c83d50e3e1ca438e8d9701922bd44fb89f3087e45442f6804915da41c41f6842508062bf2024c54109320f5438e8d97229e12f425b91510e4a1af434d871b019200c41d980fb01263e5c05185d908720a9c0c990570e8a19bc024804702c219d21aec9f713e610fc1168541076612641ae83d500121c7438d8d97222e1c0c8a8914f0bb23b942fc84b72219125e034837f20d62c9a1bfc02f0a820cf61178f2a85fb01a457c837f05fa01a41bf8b6100d22be45ae8b2101aa03241f9833d04760f2c10a885685fb01a45b080691642035406482fd08e708ec1e584d110da3fcc8c042fd80d210fc5038a0b05fa01d21fac2f9027e1c0217ec503055208ac064810f005e0ecc29386950d1a1a4436987030dd2383c8f580ad23de0bf41fa800907923b9426a910c8777217415c84c50b620eea222c767098d0dfe0348b2115f2043c1d984fd08e6035424b844500e905861bf814302c1125e117901b0d22383c3468703019247bc0048ee516bd11ce0348af9164208bc80d868d09fa2d7481c8b5e888b03241d98eaf16be04b4201883f017e10d61f480f08867100c82186230e121d0c237439f81260bec33986cf23d50bbe10982ee873303e47c1812b00ea2c3410982a901260bec8f586cf0da2383c35586f91ffa47ba19ecb5d15f22c8408780750a4e1a4c39b8e9916bd0c3e3ed82b30f4d0b4e01582d2816317ec05842ef85f647aa16bc0451e89)) (q (ReplayFast.packedGroup 6 0x1a42778209046e28844fe8f37150913be03481b913fa2a147b38a9889530e741a6434f84763dfa02bc00b00ad009601b834f142600dc01e89fd007627d400a8025095227fc3bb86950da608840c28d63142d03be14e82a10296049407744a993fa285c2d48503042a28444fc8539228608ec3c6434f895200ec277803d006e290c510834f002a18cc28c46759ac6094c337cde904e118ce16482bf059628842d48a1b0b8e289411d81ef04be288c0e882530f95171e14e829b0a6916a614e82a10b5114665108589059218cc51d829d053614643ed87e314460aa43118a2514920e742e3434f802a1624164829d053608248e6820b14460e74521834d069e140c51d863301f204cc09285ed0c2628dc50d8a491be6188c39887951df913be01e84ef214a3d9c8d3459d841e0854540456388f63e4a277c02500fa393438e83d709de120455f44ef804a3bd2254c03d0076009451f8ac500cb46f477a401580ca13bc24b8a1314f600542548ac489df13bc00a82291e4a3db4277451984c20b2c15f819103a207bc3e4446b83ee06c200ac497002a019451f84ef0ab6287c4fa80e314510e7e1078a3e80cb0194726871d0de20e7c277846b0a320f6c24e825315d51466277826105920afc1d780651c9a1c7434a86d30dbe1bc428c859d073e0a7414d856315d6395c3768a9d0c3209041a7446b8de20194726871d0a32184c1cf83dd0d2a1b7c2ce84ef053a0a6c337846b069d19be37880651c9a1c741cf83dd0d2a1b4c28c859d09de09045718a931cae094c571446b86f2380457140658cde14642ce839f09de098403f87770cea03e407e846b00ca090452646ed87b636bc24e8ade8dcf18cc332406780ce018c01146758cde14642ce86e709dd19be27785610a3200542ce839f09de290c1298675146e36bc38e86cd1cae19ba33ac519002a13bc52182530cea0e7c2358a1b05920b3451d8157028a1f12373c26100fe1ddc07c919f0482019233ac2cb09de0984164825e8a3313bc1cf86ed0702098433a82c9057e0ea437385190ffe1bc62b084ee8ddb125c5008aab002a28940138f5b073d19d600a8675144a13bc2ce867504c20b2415f83a9092e28043ee8ddb0d2239346cd871d15560f641378e588ceb13bc1cf859d04c20b2415f83a907021f722cec01509de1674107820d1449167600a84ef0b3a082c337c6211441167610784ee873f00542778a1f041e13bc00a8a1f0b3a19bc1cf807c8c4300f4310466f804a00bc5308621848206e230ec4c9048d167653284ef002a287c112859d00fe0e7e726871d1f5229f21aac2431d6109266bd8d011505056e0198d0080cb0b2415f829d05360d341aa8613075d0056032900b0c42012c0328889048a056c00a8249071a29ca124c4ef04c20194444824502b6005415f82cb03de0924507838d826a35f2124c4ef059a0afc069824882b713bc5308a9713fa156c0718a84802b01942778889048a00544fd8a7b03a200ac2ad866e802b35f416682bf01a613bc165826103de01944448621007e04a41a2824913f2061401881d301261f443c587a502b60054355838c8493074406687a4813f00a42b081dd1fd90196310804b09de098433a88890492027c5008ab50a0208442ad806500760a7c14d8f331eda12cc38f81b71b36072c03080cd1401027e33a84ef00ca098416482bf075216242bd82cd05360e041cf8d7d0fd21b9c30e84530ff2034c04f87ae8dcf0a7414d86bf8fd21fc418e88028cf7280c0e88a848ceb13bc032826105920afc1d48675073e28043478a830056074455585611fd919d62778621070219d402584ef07021a3c13082cb057e07bc4fe81dd0fa119d6277868f04c20b2c15f829b03e219d43e881970fd119d6106856103a623dc470851711e9019631084ef14ca19d435f8a61043e019433d8621007e13bc0e8802b00ba357479e46bf8d1e140453d467594ca13bc33a8a610d1e29ec85b82270ab600ec13082cb057e0a7c14d8f33096607dc0db468f8076090c0dc467594ca1884277821f0cea19ee02589fa8ceb0194310803f09de0744015805d0cea436c344406589de01944fd802b0ac219d2032c4b30dae1884277858d0af60b2c15f806509be17440e987d909c61f5233ac4ef03a219be7f68a668cd30c747bb462586023dda310c03b1b8517e61f684b31f71179e0c285e3806247822ecc2390271171e309834e83730a7c14d84c90371170e28085b38976165e2a9850c89eb07a48bc44ef89de13d42cb459d81f2040c8488a4a8b2f01a44fd8a7709020f5c38d87032086299a2bfc10f0a57031c73644f589de13d4295457d87961ec229cc29d053627e44fe8a010a6b0aa417d87e68a572b8c0238abe89eb13bc16482cd09ea055c295814514be011c529452b8a5601a415f82cd01a6031c3d1452b80d2285c0238a0289eb13bc29584f520b61c746f381131ef514ae034829d0542424407b80f9025604fc24484f913ea031c0af86b90e423e9227cc02d1f5d13d62778069141e122415f82cd018e034c25187b689df13bc24b89fe89df2a9c53184ef111e288a277c0c700520a7c150803b004600fc02d86831b361a9c38f8c5b20b6293c6088aa4898f01143478f48892f012c2f3446b825a424221ec0c90f5510ee2cd90308873087455443e19b2e21921cfc29f0542) (ReplayFast.packedGroup 6 0x165e37487530b2e21fc59645979d7621a403a821707961b5c259859692af12347d8844a8343124c7118f4880b300ac02c419b834200140cd495392a6323c0ee8b3292a7074c0ec8b3e8edb1a9c366916e8e7f0bec84981851b0e3dda0a2c485086e0514876876d0e7e002473546ed9bce365c376491f805645da48dc5010519244e2748910921b243448d890f09c6244a48dc4f109d6278a486c4f309ce13b448640db80aa036a3edc5030a921f6a47cd1dd0d923562478c0271d05225e66d8ce719a245046754885a0863b9c7bd4875812610c4014888487330e6434c46079ebe1a447078d9b018e043c1f988968c0712cc2b7d1df1fad0f9e0898726866b01147ac433387ce03d2196c6910653366c7078896864b0c941948335065e257a194c32512520ccc48d432586520cb4192891e8727176c2ff887506050e3e301856f0c0d0b6e14d82e705b50aee1c982bb071d0cc632289e086430cc41908952864723e44784315862a0cac191895692830ecc0228e8e926f00ac6b346b3828a1aca032c03d00c910ee18e843a92670564023491787663bf2352c0290d4924260ac90e491ef124c84f48ef87663b72470c20b201d09260978248837300f40dc48db8aca3efa463c01514d922de0128ad2914f04447ff489b80523fc244bc02919d9063687c818c9127140c78e9096888b425c26884450e151a160ee8684911f123c7c8488b819210a20bfc02b02fd21a64348074910b0fcc4398ef7227121ce2468e2890df35f407c872690db393438e82b090d321a45dc803b10da340c4378ddd18bd21be24c83d710e621bc5a648738e3e366c7aa8cf290df1c6c396849910da340c4348bb919e633fc437486d891a0f5c38e88691772379c436486f982e43b43f1486d9afa03e47bd87e290d321a4726871d10d60f5a434c86d169a1dbc034886890db33cc3c887e290d712043f14779808a12043bc46b398b6122407d80c70d6521a610e820f1985219e1ed83ed1c491f8e68387e310ce01a4660486799e201d442ec54f10af1344425d0e907b120de2a78ed8900b153c0e983d90976476489447f18a9e43ca3f4c18503a619d2397c0010e5d1f7e0ee87de8fc72d2c03a8d071ece33c23efc5611f551c9e014848d01961c9a3eec58b099919d62a486748fb71344129877a8fb30e2467b47d58b1615dc1fe478d8f1a425a3e8c11d1ad51f3e20c886e8f9b17244da47cb843a1cf23e4c1210a4d1f16201855513851ec629e84d1226d1e8e40287c513d61e8c3d847c58c7a191431c899a8f47194c32087a28f6318f431b89968f47192c4f74795890a4012388cf75023a1c423c8c04520861e36386868b00ed1e2e21584811f311e1e08184f88ef344c41eb476d9dca3a7c685474d8c223a423a2c3990e611d06089872f80123262395c24505791c9e1f990528e2b188438c471389fa150c86f4701841e01fa37ec71d1c9a18ca37dc4930ab636bc38e8de71b2e39f237cc02701011bd609490088de30bec72a86f5066d1bb66fd85108dab082c89546578daa195c4c6864513bd195e321865713391b5632986510c7a2642357cbb5020e2df2347c2d52295007e01a801f00e519ee24a91348c67083c80b46218d5e1b5471645c7843a06222d4c21d0edd0cf62a9802f067914e60c282fb0062024c1e68f031a9114660028d6288d7076423544ef825e3f4a254c2a911dd0a9e15487ec8543049c8484249853a0a6c11c84a883db048c6fc41b79f3a2a7a077c1d304e1019616582bf037206dc11b81f680bb08643b7402580ca0094153805d053e0a84011803f092e00542bd82cb057e163c14e824901de07bc3108eb7037208241fe913f1ba2280c4fc919d1ea613e2077c24900ba0a7c1508023007e125c00a829b036e1e2c3e6859d1ba227f41548a0101de07b44fc424980ba125c0e581b70b3a092479b89fd08d7074c4ff42498cf62a820dbc29f053613240db405d853e0a84011803f092e005402e846b1afe37dc34782491afa2a4452689fd01f20bec0498ea71eae1aa2235c05d053e0a840118497057e0b344fa8a2914423adc81080d901961ed42018a3a80bb0afc24b82cb032207bc14f82a1004600fc00a829b09de27d45148a23005607441d9805d0f9a1a0c1548a2501de11ac50d44ef857e0b2c0c881ef002a0a6c6fb8d010a3214e40e884ef0f9a0aa455544ef876613ba28cca9f0b8e293a277c02b05361f3402e868305522944235c0931e9d0a9e012829f0542008c01f8497002a0b2c15f829b14262aa41538a9703de00ac0e8805d0d0639343bb8a3f1afa1f3409782a915690a9e5548025158a125c509801505960afc14e82a704123cdc51f8df71f7a297455a82fb03ee07743e742a785960afc14f829b08d50196012829f053601a41538a13158a019454b887f147e009c77a82090362072c7f5854715cd019601282a7158a01a45098015005601941048ef5147e3f846fb8ab50b8e2972032c069004a0a9c509802b03222b144448065147d0a9e034858d05960afc2778191054e137c28c802f042a1f7c03e8e4d0e3a07d41ec84e90f9114662778ebb0a310a9e2778ebb054e1466514806913ea0b4c52142a7841213bc017807d0d22366c14f82a1004600fc03482a700ee280a153c02f00fa1a3438186950da601a41e48f2b1e960a9c50b44ef9d76))) (q (q (ReplayFast.packedGroup 6 0xf44285435584160d5227ac2cf058207da26fcf7d0296007404644d980d22cb403a84d910de326a26cc4d91afe30fa26cc159193a011c64b446b88f610ac8204445844626a21a6c4d110390b261648be5069a083c5bc820b17c608446bd8bec869b0d345f44439a0863b9c7494433925e392c47f434d869a0b245f28be303a6061433a8bee880b38941ea439f89a20d561298ff4869b0b245f28561069a3c9c5bc434d869a2c0c1aa839e829f1344129814e873f2fb41648be517ce40dc391876717de094c3d8434d85922f940ee8561207e0f621a3c7691ac50c4e201848108e10bc633788e0859b12346d142c9859a0b2216bc501043638fa166cbe717d23d9c5f742cb911217646be416f89fa14f40b742c980d22c0a14fc20f0a323b5a14ec2f10b9905760ae884e8183166c19382ac8177030405d429b8bca1482148c90709923adc2299054850f222487b8d7c84ab100c1e8848104aa1d0c23785290a5e26fc79d83c484ab100c384872104a90a1624184328493140c38c40658a8a111200ac01500d201920fac4311f3106f670781b981262732032c3cb09b2034c0dc8065116e06f455c8ad709a214f44d841bd81a606f20dcc4d901a615ec16582bf03ea06e20dbca03142206dc6e1803f1dca1c1c38f8a09004a154c4df41bd8aa620220dbc58d0596137c2bd82bf0ba2034c01e81f507961d2200ac1b715022a8c00a802515420ecc01e81bd144637dc6ee8a4f154a00e421881071faa2a7a0dec1b715022a8c24b89ff15420b2c15f81f71e6e082412441b7892e06442c6857b036e0a1426641b7836e12ec0de41b785222aa423580d30596064415f81ef050e06dc123851d01a6243c2bd82bf0c260d1c2e6889711ea194c48841b7853623b41438191048a06da148c46b01a60b2c0c882bf03de243c2a98aa2850f0a1455484bb032215ec2c684cd01a62a8c2a98217127d0a1628381bd804a2a8a0dcc5d10e91034e0de8209050e034c14281b90b390a1e14280d3037a10e41428079037a08a41cf4285850a0a1c14e80d3037a082416582bf0422288c1488a80853b034c0de820905960afc54b8a3f0523092475881f6850f0a142838025122e28c2142c0d3037a0a1c283802504162a8a124c29f053600f40d840d3837a16242bd82cb05920afc16682850522141c2b2802509b22b5c31685cd15b62a2c10a8213146201d47c28249141207d446380d303b2031c426885310a214c4320884705022122148c1bd1d020a1445b81bd050e08745104287837a085c45b4285850a159c14e88b7050e21fc1488a42853b22dc0de820909ea21fc10e89f4850f22dc1438015074e06f410482cb05920afc166829d053621fc148821b144a26941a68a37024a287421882d714510a4610e81bc850f22dc0de887f043a28c2142c1bd041213d403241bd850a22f40de802500d2282447c853b116e159456d8445159d0a160de8025157106f64f185070ace18d445e87f704f60a1414384d900d223e44f589e513be13442c782cd081600540ac8291053a0a6c45f897911fa26844a7896112ee08cc2dd81bd062610143f148bf8a0e15ec2c684cd117e277c26889aa93bf279c51448bf917e06244ef49eb8b1a15ec11a803b099a39ea3fbc9e3117a222403488f913d627d45149097040e1c145108d970fee12cc8a749eb89b222f403488f913ca24b44f3c1891405279645e80690795278e55c88bd00d2282447c84fd0a76425c10387051516365c71587f691270ecc44949179af62a2a3fbc03d0fee0a1485a48f991f2125c50b48f995ae14ec47c8f2d148523e656b8025117a21fc8238a9891d7009c89d48e9897623e2473c9170d1922f647388bd039614ec16582bf03ee2a8c56b804b04a609c436d8e4d0ede28c40198dc291bf1c7c1ec48bd91ce23a446f88bd03ba282245ec8df11d222f42b448df91be23a64738aa291bf237c473c0250a0e15a246fc56915ae13642bd82cb05920afc129825f11be23a428b88e709c6174447549e18d2a1d6c6ac49df8976288245fc4b309761fdc4fe48bd8a0e009414f829b0396074c54580351b1206c23aacd590eaa40da3fbc03d21f11fbe0978d7c8ce31fbc18987f681c319c40708f7680e32cfc08e8af2809f013c0384895917e225427988bc9367040c60449af8c72235a4d6c13f0e2d244e1078215191d24365bd821517e1238e6578215179d23662c083fc831700d40c5432384220c8a1b5c02d11b10da61b583690e2d196e32d8c3083c7083c191418b83c6062a46cc11d1eea238c056471780960232276c717117d138627684e091ab12046df48d3823e01d2468c11b13511b9610c8eb8836b22ec324863711a5062e0c581b48d5f1b94357811d23891abe37286ae8b7f011c58f45bd8b7a16fc33248bb91a2235431e88d88e2f225427588ba89db1c5c4d984ed136104de07b81368dcb046c08286e489c326bc4d584e713590d9e48684e113ce244c4f2425b86ce0c2a029c05304b602324eac0530119273601483f32271271e025806c935326a403a413ba1fa04ea4e2c0451cc526a666287e3228232f22cfc5cb1a8e167c28e499d8d9a3c6c12980131e3116a672685a8933712bc0114997817e0fa407b496b8806120c21145978a8e36ba19cc3391d7621a219cc501168a0ecc2cb8339008e2d3a19ccd7f0671) (ReplayFast.packedGroup 6 0xf7a19bc9490a9e0cdc43489b111310cde6bd833713631b343b090f2929335f407c888904122524630803113570aa41328f9a934b1a6c3608e2092f322241048979189a31ac6348d7b0fd231024bcc9a5135626c4129854f12f235ec2b484d10fca071c41349b18a060ecc628854703ae314a4bcc54f111208241cf8979188926ae444820918ae252463e856103a60f64391871b0dbe1cb4138824f0e2e04fc641842b0625269644482090d562c6c5948b1f164e153c6bd839f16311bde360910a866f238444c8c3e84cb0bec0c2871d0e361b0437b8e550332099419b49a18856319a4bcc5030766153c7d481d70e3a1b344708c4692ef1b4c8b1496ba1ae179a4a7c7351c1e029a4a5c50308620bec31082489293312c6bd8c86928f31546bd8c3c927f08e415e493d842a3cda49dc68b155d24ae0148e8892531324292435f830a085c280835f21d5249e0228e6307b119a62fd912f0a1d067e28081851b2e1b0436685110cd2067a48bc51303360c9c13a490f8a9e0bc2355c0550afb0354065857c8b7f01a42df8b2885e3094c0e8820b05e10b9e2d882e68b5b16b46d843d387a626a42fd81190926222410489170dda1c7448743d380761fbc629900b111235f46808c91041204d40948ce30062337460481850a0210c40498ccb07663a341e9813f0d563f3a2cec5fb0b392486251881e922f33542598fb907da245c4d4823f0976324248bc5fb02320682056cd0d08f2343a053c0ad0006029a488c4bb23b640da213c02d0036020201fc1cb137e100c240871b0e3e1c0c3948ee5078a00fc275806d0186109a294c9110a7a13f47978c8d0a524512488cc9319ae00bc2a38f2a921f154c6d7490d83ba076464848f5864e23d2222c3a10cd908b6116844491fb34642688d4091f30b1470b48f58b3603044db85fe91db04a404148df85da0d0c0d48e9c91b70bec60248c7a152084c5d148bf998e134466c48bd8a822eba1c9c4b100d90d661ac8392916f402c09c48a3858a0b540fb4899841a3dc21f0c13307c109261d98248867301a419c432186560c8243ac10710e9214e016885282a7085c0a940578002015a43dc02d228521be0898c9890db00a4839416582b20592429c23122ad21460158dfc87470ecc88b42e1843e0b82150c2a107450b9e17382b6909b44543914849858635e2060c2dd0181211e2d882b8906f003c0cc48358396030c03647f7830a07444a047b1842e43623c6c87b08490c965c08107179105b62bd8cf7064a2274451816c8eef10c408388728ed712148cb474b8aba225a390c7210e9624f431e893a8e97190c32889488e43250c4a2863f12711c660898ba8816b0e3c4db82ac80cf0bcc05a806701b11abe0d38fde82e305c46fa434385da0a0c1d442e585ca0d0c1d446978d2e01fa337c45901b919ae264851e8b4b07140114589a0ba23820f1c32303c61d2c5d0457b8b1215ea2d1c2d503e11676218810d045a3714223445d848214920bdc183113102fe120918080fb275c4ec864b1315006e00d810300fa46742ce810f059203e405f8619162205ec1ce823b06ae24843a6876b0c5e2c5c41a8b1482f72c340d58b06817f2c3405f83e1162e05ec58843e1893e16920bdcb0d1626154c4df871f0e520fb42e4896b161502fe589855308b617b458889bf07c21c7203ec07d020601a408d80750b3a043c16480f9017e30b43a6817a8303168c0c0417b8742185424f85690cda19ac22e82eb02f60d441bb8d8a817f18d403e810300d200dc2c785c9180a157c05f8c270c6a30ac2b6910f1ce102fe31a807d020603e408782c900d2309c01b858f0b9230142af8c1b08061abc0bb80bf0cdd1abe05b866f8ada273a03ec06900f9196e6ef877680fb06ac03e45cd8ab617322c7cd47209e0f0a03ec07d020600b46058c090123120410e8da280fb040c016811b00fa0244600407d81f2040c08782c90b3a00b403e858e8bb3393438e8f9e80fb18642ec820900f918b60e98f3c80fb01f423b845880fb21b403e45d98e9a15b4812458f820616740168079181212046d182090b1d1676081811d00362c3c2ce8c248b9b1a5c7e1452d91b608ec309852d22f516760d58069180d06ae01680918ac23b62024c4d10092425a00dc1030036306c00d8103008a1e34615408b808a3b9426880908037040c08e807901161abc0d5859d0036151c619401b819608ec0168f2b07b21c7438f869b1b3601dc03080090396006c8c5459d820604740458c070ac207747038c2f1b364492239c2211e5506ae045811d00f2196c2a9808b023a00b403c865b043a3caa045c103011630dc3c88c2281171734104811b0206043c164859d019600b403c80f9011611cc60589b309020f5c38e871f0d36366c03b80610012072c00d890c8117022c01681ab22e221a20d5c209019600b43a690451bc21c7438f869b1b3601dc03080090396006c8c6408b8412032c1ce85d90c3242bc0d582892302116c04584c9084205da2ecc02d22e23d9c61041ab839606ac03090a11b3614ec46f45cd805a040c03e8e4d0e3a3dac7cf8c368b3b032c016820f00fa1a14348401b9d6e13241f68eeb0035163e48684c92301163601688368b1316244948637124d1626320863b128d15ee4a5892b0c962522298c2091e5514be28082170a1914a60008f628a33)) (q (ReplayFast.packedGroup 6 0xbec7bb897716d508b61328101045a301c2df8b0e845b099408083b3045a0fdc01485bf191e00e44d4821b1d110fde59f89ad086e2d9a116c22d0fde0fda116c7ef045a2cfc2ad8a288b7f27147b64265807604041d982651fc23c54444887f10d230c45b48209196a0114014809305f6061433984478cee0f447f14265807604041328c0718622c3c49b8c13088e13de6bd8bf8888f08340148185088d0996080826516d2027c66f42658076040449b826507ee13dc2b8cd7b191d13de01d893707ee35ec64d8f550d061b3444c8cb687ef00a40228093076606143fb83f684cb2cfc5a48105041a35ec5998031055209942df83d887ef19dc4d486d305f619cc109915c82030404165810100d2040401d8fe110fe099c6be80f909ee0fdc3938b0489ef1c9c58443f780760fdc13384f71afa03e42fd896b09660f0c1f6895689ef35f407c872716250fde75d8101820213dc1fb8267181615c401c89e7135115c607784c70b6a2c1a27bc10107ee099c04f84f70ae216d645b8df88ae33e6c38e8d970ac22c4c0e78d5889ef00e42b08889041213dc0a781b3183113de434894b18750fde6bd810087e3047c39342998aa640dc25d871d1b2e14ba080c10104ce35f407c83f308d630220fec5530a8e33a2080c1fd0202099c14c8bfd0ac21b645ff42999f361c7434d86c10066074c523871b0e061584105839f0ae230ea128c49301dd040604f8f9b0e3a365c2b0810116262c1425d8d588203027c1d98431020226b459b41019f361c7435383b3020e0a64049803b0e4619e436f86c10d36379c2b081d3148626c4077849321a60fb41f883f71f7212cc27d84f70b6a133c128810083fb3e6c38e8de703fa099c5268df901f23dec5fd4a4d80663e6c38e86c10d3615840e98a47146e00cc49b80870412292e1cf8c1883fb027c7cd871d0d8207f4582803103a6082c524c1cf1e79291e018811f043e0aa441b8a4283fb00ec04f8f9b0e3a1a9c04981fd148e03bc62d8b34948f24dc7fd8b2c83fb3e6c38e86a71a920ecc794803b0e461b7c2b081d3010e08240fe82709487087c1548e20926f04bc041444783a2111c49b49b1876610c44d6820b13621fbc43445af8b5e3ee24d8c031020e0aa40ff826507b1099e4d88f8a83ff0614018809305f63fec15486ad0d8e1b4c0cc826703fd28fe4d883d89477073c3aa4a398fde417a51bc0331a0238ca339c1050126061417d86730d523832518ca310aa63cd2519c6df1fa128be2b081d3145e3f4413882531a0928c665a8b69008a35a434186c1123d28be36f87231f3528b624985530a3111d623a8c8e945340dc7a0871d0e462d246cb86c10dbe245a512c5530ac2337a511d03320b5252e1d9810d186a454c82d410d821a252a504c49922211bee06483f31411146628c83d38bf2039211fc87f07a61bec3f1823f0dea3ac45884a218d361b344ff80051ba516e60348b6a8a3317ec28c85b8943f12642b74a1d8a0e286e1308286942f01a41434a138a9e21361c0884d07bd284634d88508de30aa41c082530de1175e2eb8897070a26a245ec369068509ce5ff827317e51c3e2ad88bc84a3124c12840e1830a085c28086cd01c21c3a507c0f9140d282e0348df9219a3ac2128c6fb04a1282638e87251bce1a6c35e844b014e0c9c0b348358702403441a8166940f0aa42dd4a0389323f22128c3b30ab63e54128871c8b77124c1f980c91b721a8c05345b98bf6378a2b8c6cd04460ecc0c28f77052a094425ec5b90b760f1225bc0d501921ee2128c6cd1b2e088c0c285011ab237fc8758f1b1eee3ca425b84bd0bde0944216857094030e0488249ff84a63c624fec04716e91416282870e93f7011c6a0484d8e4a1af486547d987ca3fe2355c2a907e61aaa37bc2a9014d1aae06480a68bff0e0442645d787021f62223c6f70d0504066f3810108623ca422385d70cfe1df42ff820b217116fe5b5854f167d03be2df86ab163e01a42df8c4d01de16fc5c6858d18d527e62468fdc93ef08bc2d949f587723b0a2f5c3070bd5212e2a9821d1e4d16fe35585bf109525e62408da29097212c0d5897918ad27ce2a38fee93e314048758df10b65212e0778b9309a22e2c2b0884a898323dc63f4099813213024f7c71d053f3934366829e93d7083412985031d91179e8fe85e692d71404109896a93cf154c0d9419f8976067c38e49e58aa640dc25d912293c71d3c3a949df8faa0f0a4dbc253000a3c624d9c3f3080926c638e8de70eed03be35585bf01dd245e25d81d3122d06ce0d982d6935b156c78d8f8e934310ac23d8446827712ec2ce40ef9afa00ec077813b189a31ac2ad89a118ca304409a82c918b222643698723137e319a4d0c55b1342267438e8fdb18cd1b4647086d10e6e1dda4a4c3cd21cd04ee6be80f900760ecc09d8c11026a0b242a989490db225e68a08c52929331847ea8437190504ee1d98d7d01f222244a48c5718a204ec164812918a6396c4d4413b8412439c09d89a9047e12ec61e4949928e156c1d98c7d0a02075c64149478ab61b66108814e866f093c4d640ef807622246be820901f225e4608813505920cdc6268c6b18d23164129854f1af60bec72a8c410db203ba19bcd7d01f22224104833718ae251c4d480310552024c17d91eb0a8e1b3c3698e0f0e0e1c8c0518ef9082e) (ReplayFast.packedGroup 6 0x38e059809f1bee038c0238cb681c702cc647809f016637dc07780e3166637e465981290912326c0a0c35f0561038e2b080e28167027c0a08143016607946fb80ef037e3e146fc8a0f10d106fe04f8df701de3d2438f8d9b155e00ec78a809f1bee27f2059c143028200ec04f80b303da03bc7a4871d0e461c946f386df0d7a282c4768eb11bf2082407c81bf140e26a20dfc0f90096124c06f856103a620d413a82710fc60e24127846b20b2128c38b859906b203b43f940b38286050401d809f037e03bc2498f490e3a1c8c38f869b0d821b3436f8d9b155e096447682a5135204641548031168602cc2a384d10016002405583ed1f7212cc7f984c50bc60ae44b789690ada1454331897106562572152c03b11da15840e9900d11c22d3a12cc03b168200c44dd8a4710d204a40448209149106fe6fb809e8287050401d809f1bee03bc0a180691e2a131c59b4143813e05046fb80ef1e921c746f384930076050c7588df901f206fc12c85610a8e325212cc4a3103e145c1e183ed0faa3a6426b834d197106fe64985690ac224820a1c09f1bee03bc7a487230ece131c59587f11671050604f8df701de124c23690370e3a365c04f8df701de124c2a98de70a3205040f284d88283141c04f8a0b013e37dc0778553028228ec5954131891a19a2059cf631685027e04f887f0285027e0988077013e35fc0a080ee813f01dc04f80b3026206fc6bf80ef093201a42368b04837f141c6bf80ef0282285c5834131837e21fc0df8131013e01dc75d8bfd0062076455786831f061b040c28869055207561098198837f027c0598c090f2204c604f80b300ee04c40a18069008e2c520a1c0b3013e303409cd141181104c67338131160e240c589409f813e3d7409c41418aa6038a09cc07702863e0c0a1809f027202cc0348159206e0ce40238a15143205020a1c139016601dc0a18135206e1c746cb8df9202610ea0a1c0b31352027c09c906301f6050c10d82fb19ca412c38e81d50e35050e5a1821b05f625dc840800b1ec5050617d821b0a0203ec38e871b0d9a1db472a8205028605040df800504b20a94453443b9656140410b85b2839b06143124139827201a40e68139013e05644fe86b31e22350a0e6cebb0273027c059813920c6338a09cc03b013e02cc03b8d7b0e5626a409c8eb1041207342a39061192200c415482fb0932229c6ea41cda0c6339209cc0b3007601dc39589a9013e35ec79084c5057204e40228e451e221a0c5088c9482733fcc5958b43055213441e58960813f027c07740b380ee04e42ad81cd0876404c05986d9183102ce04f81390ab60f6407780c500761c8c36f850704c20e048848e370396093c0258df90e2e01b42b480b3122a1ffa23ac4b30ea910ee03b8a1d0271073609c855b013e03bc1ec871d0d4e01dc62d8a1d202607343f143558ad2207a0e6c0ef0ab60d5209cc139013e1f7c0774139813e03bc03b8139202635ec434856106c104e609c809f01de01dc2b081cd16262ff41fbc1d31bca1c8c36f900d10d209ce09a8df8839b027c2b0803b01de01dc39582731d62012c6fc820901f20fdc24481cd14962fca1fbc7e306c31264426435f9c0a4442139c5611e422c1458484b303a60b84826900c839b158415887230e4a1b7c35e8381106a09ca09cc09f01de01dc09c8d7b202621a406484991f66280209cc26100ee0a1c04f807701de073401d872b0ac21f8c8608253027232e21aac0c9093237947028a00866b13441aa41cd8912073462d429589a227aa09cc1d30529027e6bf8077820201dc077809f059604e451b8cdf0b6a11d209cc07701de0cd481b871d1b2e141c2b0809f059604046fc8eb1027208241a5834506920cfc18885690ffe1fd441687ed07120e1c21d859b0f021b8c2e182ac866b01dc04f85b506690cde309856c866b01dc2b0809f02023ac451b8209196a0e7c6a04295841600c47e882a905f6229c36d426581c62cfa04fc09f00ee040413282cb180d099604f807701de04041658b3f0d66337204fc09f018b158451d409f80ee03bc080809f161e3c44619409f80ee0404062900b0272241c04f8b68818b01dc0778101018a2ccc3598cb2818b04042b080310126082c1cf87f716d501de0808889018a099403b8bf9046a301a03bc26501c2222408083b300ee08d481b85010e363bf466e4077820201dc062826500d2323a132c0e10202156c13286d918650996070855b07b21c6c38e8077111208246be812f01f20ecc2808efd0fc60bec0eac76d066e39520cfc24f0e2d03160708889041235f4097810100620314609819f206d038603b810101c2099411681d509ee30c2132cf8510fe32d2116c57119bd07566be812f01f207546bd88690ac2350447e89ea83ab326c17d8cb3086e120470681cd933e0ac2070c0771112082408080c518623e146038561073e30ca062c07700d235f40978101018a26a466e8ce106c20bba062c889041235f40978101018a15841cf8d04818b00c444482091afa03e44d5407780760404132822d04c23f84444887f041201dc4958b3280ef35f407c810100620fdc02280c518260aa403b80cb0d061a0419a869b0e063c2c05340c5808a00c41d98093030a038431289410cee1a0c38e829505f607540e686d300b6412c55980c506bd0fde5878b49030a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c3c5d78de50e3e1ca424c8095007a0a641e183ed019210942018bda853311d4070427d8932284a070c095007e056403b80e1008e01a47508bde81c301dc11f803f00ee09f40708de50e461d9c8798bac81c309f403b82ff012a038401f91fb0992134405f89eb0fc509f60708095007e01dc5ef8baf099202fc1b08bba84b3186422e41f987ca3ada0e2c6190482132429140e1807e056403b80e109322f5c2a3804707be2ea4391876721e5038607084c7007d038601f815900ee078c07041a187962022070c077047e038401f8f490e3a1a6c03b8baf0e321cbc7b140e1807e3d2438d8703097a1c8c3b386df0e3a365c6f38493012a064403b83b301c206848798e7d1e3614047e482111bfe290421681db0389078e02381e2834300fc7a487250d7a1c7c394871d0d36124c04a81910766038406483f3022642340b380a711ea06820e2c4b5038a110433f86e1055a16ea0edc5f70972142a0e2c1db070e09d2057c431224d00fe0578077038a2f7c81b803f00ee1c7c6cd8f5503c500fe03b81c5175e02bc2b48bdf206e1c7c6cd871b0e06154c04a803d03f2012c5ed803f08061f5c40c83e507d2068c7d141f980ee025401e8b01079607741e388ff00c23dbc20c89b483ab049418380f2838b02bc07781d50ad202547b381c5006a012c83d81c709ae13742d287170b160b5413e41d580d201dc7b38aff033a2bf20e2c07715e6251c57f40af815e01540cfcea10129066e28190d481a30f944e140af81de025403b80af038a066c034804b033e2f6c068907b09a215b424f881d1ce63adc2e883e51052105440b41c5815e03bc04a8077038a01a4025819f047e03440ea84d1067a15b45f085d31cbd075607788270ada127c240881c838b01dc8a08b00815f01dc057819b00d22f6c11f88571755066e03b8afc815f01dc0cd8069047e02bc3588bd6815f01dc034823f08f602bc2b68264815f416c38f87290e361cb4381842b08f6025403b8069047e18d48df84d109a62904201835908de0d9451185dd1d6e189c1f68789084602bc212419f8096034401a8ff3030e135c0e281f904820ad20cdc07704b22c0204ac09503aa01dc5ca8ba2812b025455786810e060b4c0ea807720862f6a080c3f3111503862178504812b040403480e1012a12341eb871d0d9a075403b8bdb11c22eaa070c101012a12341eb871b0e5a1c8c36f81d500ee10ac0708313175e04fc2b081d3033e0a62080c09503aa01dc58081d500ee038457e4095812a075403b8b010a8e1ac457e4095812a01a40ea8077047e04040cd80ee8533082c138419b83aa01dc1aa849907be1c7436681d500ee0a640e9820b03350d6624083131aea0f7a080c10103aa01dc1aacbaf05ff1ac45d5410187b21c7436681d500ee00dc080829991c22f6a080c1d500ee1204201914117ae04045f0856d0b1e397a11fc5470ac22eba04ac095053201dc0ea8bdf03aa01dc0708bd883c701a4580409583aa01dc04a829900d22bfa0ced0370e361c0c39187670aa6134427e8f631df214cc23382fe812b075403b809505322eb20cdc4812266100c1ef800b00021c7438d871f0d821c0c394819d078a12cc27190e31f4502562b081d500ee025419a8bde812b074c2b081d500ee40dc40284bb04462794488871d0e461c7c5208a45099e365c36086df0cf2245c286819b09f60f4427f85950b92415c20083ef012a0f8a0eac1e31ece07543bc8cb883c7078c0ea823f03c607548a080691671078e0ea81ab192207548a08c9483ab24f46d081d503c600bc4f985b883c70754152802f19ba244c4bc41d583c60d5404f81d50aba151c017837104560d7c1ac81330e990dc64bc806916e10d7e0348b4e86b301a45bb914116e50d560f182a503aa151c2ae8897013e0d36672833d8902100c08041e383c607542a3833d00d22dd20f1c33d054a33a4152807703c614a2158c49f235d0a96017856108e50996250881e84b3038457d425580320dc211fc069166907560178fee837f3684670414385520c3a080c49f0c2220541f2845481c7100c40c40e184aa288a059c02d0b99027e83580ee80ef01dc784809e80ef02cc43f814301c601dc07080b303da03bc6bd81ed144a040469d4143816621fc071807701c202cc37a8df701de3a845b48cdf144a21a40228e4503ba0834519868881c702cc43f80e2820312242b4892081c7038c0708507144a03bc28384a312120d52071cdf700ed0386059887f01c6040407080ef016635ec2498569124215840fe40e183da0382080c0b310fe038c05981011bee1bd40778d7b10d2131c7a487230dbe2d042b0910716e9038e059887f0166038c0a190370e3a379c0778d97145a040437a89a9028603bc06f8055076608fc21589ac828707b404f40e3816621fc07190370e3a379c0778d97145a02cc08086f50aa628ec4d440e39bee0402059c0e300d2038c059803b11123c5410481cf1461038e059814301c633848a08cdc81c73ac4104809f1bf204a46fb80ef01c602cc51741438076027c05980e31bee03bc4a981bf03aa2cfc5b48561006223b40a18b4883ab027c05980e31bee03bc4a98aaf00561a0c34d86c1018e096447687df13520aa48f7800f03a909665128faa837f40dc2a984bb04ca1c8c01890e08287087c154900d02221b6c36088371349) (q (ReplayFast.packedGroup 6 0xd9214ec6350536149419884c9098a0a74471872087df329c1548cf48347121c31a842d034616e41f74487834616a2216c1a30c6a141421684bc84cb18d44ec84b904ca18dc24389d68a9718d44ec84b904ca18dc6bb89d68347068c31a831e890f0a74262851c8347068c31184868a0b18d42cf44b98c6a276c88785e50a09121e2a58635090e179441744878a9618d4243882f085b443c21644879ee620ba02bc02b00ad099631a84b88347099410480170aba3aec24381a3178912e625c85059ee601f2132c55d1d76099431a85b50a0a16e630b85cb1cbd141624382651d76157431a866b0942141449c45b58a4a13243f085058a0a42a45dd445d904a18e4411433188ba0cc44c74265a13a157431a848704c916ce09580888b53121c40f45959812039e084821905f61b94040824f0d2a1a3438b86d31a9a04fc073452980ea0e0c13082530a520dd42ca45999952134e12984d28b2b2664424826104a644844a84537a12a10dc612451f91c22e621a7c0171675078631a826483473c941ed4099869e097411d839d051e0784028851f0a42068c306809880af0aa410984370ce60bec0828e0d0d5a015c354452992a2443c4a644d38a0623843b4853686cb17d4269432f8a0621ea18fc3650a510c6e2268eb686330c64450891d0636248a18cc319065e0c7c4aa431991620c6445543218cae0c842ca86550c8e27b22cac3210cae266431f89948b03049407941eb8b9e07aa2b8cd2b08fa34c20b9c45502e6116a2b1c7f5105a0c743f6455f846e24a2294c5450abe336228ac82d0ffe0c9c3f641eb8a2a07ac415863f105d145641288210c7a207a285c54921e5141618888c685070a0c46f414f8422053a1cfc20b073d1176327845c89ff085c4f8416d86ae05b205ac59b01690c8e2838322829f150c0a7439f8a920e7a0dac5c5036913ee10b873e89ef1cf468644d382423f02267c0ef18c5127600d8bbf020e2dfa1b0ccc7174a0d84664446b88d626a41078bb088d7083410c8ba483d3133c0f44297852e127426988c918e1107606b841c885b11ac216864f0ca620c2216c8010c92200a14bc42d052e31da269c48b08fa31ba24ec49d11ee121c63c44cf8922121c1078bd2898f052c07844c1898211f42488cd4898333742438cd2897b20ac4178637105912e64ed89d90c76262a25ac7fd103e191441241e9841e07a20f5c6510c8620ca01ac035075237d40f5447590d601d218bc7ff0fea0c5c41644739c6a01d2235c82d1056192c3ff446791f2468203ec07d08ce2774329898e88cf193c32686491319117631c864d1321111e46088a51165110642d8943083224d21bcc6bf0ce20c5c19387e683d32f240f48bca8643195c6c189d70c82262a18ac31512320c844af831912e90c561bc8315123110b669f84c0884b04146024401870212246ec43fd9996418c60140578d8e383c02b43ef8c6a12821f1c5c90b3e12844eb43d78442368a000c00100121a6c43743cf82221e521e3c03711d90e1e1c38c8b041a325a1c3c213041626a20cfc1d3033e1c721b8c3711732086464b4371842a47421b2c5610e950cde154811b066d0d862b18cca869b024c1a6435f828a30121acc42b023e10121aac481023e10ac1f98f7b080a1ce4363818504260aa401885e6869b1d143bb42e1857216c42628fa2815700c415482e1239602aa19ec3e508b50cde41b80aa866700c40c282fb042619cc0498446862710341e742ff857216c430b845a856b04bc03a41e988fa2f420dfc0930196273470c8060822f045c447419f8d361b045234101891e032408985c90cf6040439486b681c301d42eb911f189d0256201897e80bb017459e81d3166101760ee81d9191900fe1068cd2802f00fc00b9049002e00fc0cf89e901de0254070805d023621a41f080171ece06ae2ae8d4481c306fc0d58016812b249c00b405d81c2005e00b90370e3a005c2d4803e802f005c04a8ea100ba0f5c2408b6e80bb005c04a81e91d4200fc38e8e4d056a017443442b5812a005c7508233002e2dd404a803d030e13441e5880683d307a4726871d206e07a4726871d002e067c7cd8b408533132412c41e983d200fc3b7821d007d07a600b803f033e40545a0419f802e067a0d5cf671a810386732803e802f005c425803e804b383c15180a6802f01a400b81ab004a151c3588ce2802f01a400b81ab007e025426480250532046c087801b135203bc158856d04b1009642e81aa802f009404a8035007e0ad407c80e103d208dc70884c91d6e16c400b818b07fa1604087801b01de0ccc0a48ee91cde446a070c2b501f206ac01f8095099200b4087801b01de151c795820901c20c4a15ac1ab053346cc01f41ab80d206aa0dfcda1007d06ae0df81ab19d106fe04a803f055a06fc46881ab835600fa0dfc03f037e41ac0778299069a1d2c7304299841e0a620dfc03f037e025401f82b5041e0bfc077829901f242ac189ceb702961c5c85680dd1d9d0bfe14c8117022a341215ac095055b132412080e181c2147a14cc5610d2d078e1078696833b046c34b40e1866e148a03bc50b0656432a01fc0e1007e056403b8f5d03c5038614c80e100ee0ab40ce8baa855b0a64070807720961c8c36f871d1b2e00fc3878095007a43bc1e183ed0192094c1088e9714410a6601f807701c2) (ReplayFast.packedGroup 6 0x2d7204ec117003e027405680bb03d20f845b240bb87c22f42056c075044e37ba04ec07d003e01bc01e83cb013a077447f88a31ede10344d180ad0452069a056c9b511fe10cc27081c30ea21f3a04ecaf916a22d7411484211b5101be2aa801f03e601743eb404f855232a200fc555006e045c03e801f1afa07b4733812f111201d4104804f00c6038c68689491835018e1f2840d1f72069405d404f80ea01340318fb901ba0e4402783bf08063434056813b1835018e03a84b30b0a013c1df84031a1a02b42ce8c1a809f01d44e885fb1952074c15489050d5e2592026c3e5080e013c7dc401f822e01f400f8063009a01bc04e8fa302ba06842018d15177a127c1148939082a105c4a1901910b506864e489350a1208a411389d105fa2f420aec117013a06840ae8d14834301f4031804d01c505761f0824c813b01f4031804d013a05745de822900cd057620182111269027603e820900ce01f404e814f179d0276104814f064501be037809d0452089c5e883e100e902761dc84b301c634545de849f1ec211542f690fb084d01be03782110fc101be10480e300cf13dc5de404d806e0f94206804d07860f941ff8211097a0cc2031c01f00fa0574031806f013a019a067c49f0c2a111204ec06b013a0bd40718c9f0976223204ec15d049624c442d8413126901be01b8407081a0fa42bc82c505aa01342d285d103e20d9a031c01f00fa013c203806300d601ba031c07d009e101c031806f82ba019e12588e5126a074c1df406382ba169c173404f8af21f7200fc07d00c6027402783c100de007c17588fa809f01f4031809d00ce132c2588037009d027601b8db1035202740678229125d033e7838bbc813b0f941de406fa03223ea031cdb1034215dc256806300ce12c43a44067806e01ba031c1a1095e162c01b8117035a033c0318d6100ce3e2404e814b13a906b601b8f6f0342162c203815d05cd069e2018bbc834300dc2d6404f809e1d220a6c14d060a160208bc55500fa045c0d081ad1642077414182ab07f20fec06a80cb109e07cc27a88a310f2404c205889100ea21f420a8211110e216c22781a685572c840ee888905560354065884e85072c840ee84a318de11e448588a31b56032c44341ad896e06862aa81a082e30da40b841a1822e00ec03e828307ca35f444481a11032114c22781351822207c03a846308c21f1c41781ad06ee158c1728316850700ec7dc8d7d1112204410481a1026a01d414187ff0702133c20184bd10310a0e14188f9122a271a0d0c4a3103e121423c8c6e822f155408b81a0855707cc7258e12822f01f408b82bd07ca0aac5c78bbd0aaa100c06489a310fa0ee480c806b1392273c2788904855715541f2822907da038c26784850ede00b408780c90d1a1a443498d4d1c1e1ae462d80a50f2a444460d808f027e0aaa25ec4070af2162c25e84cc857b01f415e8b8f006e0f0c5de84030aaa032440c80b7080e21dc2bc858b099a084425e44c19ed205d215ec555006e0f0c25982bc897b02dc20682c5017617440d28943083e216a198c9311372069486e42bd805a27847e1411780fa0af425183e5066211e408b87c51779045e1f2833108f20fb425182290aaa270c08b8403099d0cc62aa8330857b0af403e44b987461c140ba42bd89460af423c855507e626f215ec4a318de155415e8485019202dc443404f89b6160c02744b5819a121e06a87b6888710ac23c85fb088511760dc8ef71ef50ad608888388113082411382b50111045e21581168883150c27e8793207110b62f6907c88431a34280874e877f100c64f433189460af2037c04b00dd0c8e39e8d2a85cf092c22042bd98de343424291ec84cf1084173807282bb088c1148b9a80fb01f40ae8364826304c4659415d80fa0cc403e801702ba156c19182bd04cd0d0e21986d6857b00e46fb8d7f0f261f8c60f90e71a2d099e03e855b04ce0af2191c07d002e099c191803d0ab62f045aa83cb0452077421983be8647099c0f9807d0ab612d4125832311c9099e03e815d068607b473380171a2e099c60f434380fa005c22e8bc082bb01f40ae8331802e34720aec07d02ba10b215ec1f3096a1f5a0aec48702ba156c19841a7834e0d0c430415d890e12640ae855b07be1c9435e829b202644443f1415d83e612d424c803b0ab60f7c39186df2212242c3f184a3057a04d4104827501aa057225ac90d03a62cd2243c0ef20ca1c746cb80170932156c6fc8eb104ca207c68f8209089e16dc6ad442d80fa10b42b08bd91c62320223ec55b034110b6216807c88bb163468f442d8ab6005c0778e3117810f8e0d987e286cb005c6654331964a0a7606a80cb0f710a6e2ad82658946235440f41eb818e1ee201ac369006907a6704877280fb34c46978cd5029e343a01fc63500fa0c7c01f81a38c460cc201fc03f00fa068c2418cd90c6a0c7c132861900ea0e0c4c585cf0e8d00fe31a807d063e068c0f58623097211f431a829709820c7c14e829b128a07a401d8937007e01d214ec6350a5209042cc41e98c6a0a6c0f4894483d718d403e831f034615c41f1407d8c6a01f42f2848303d612d203ecebb00fa188c14e8331890612e214ec54500fb01f4241881e80fb18d414e8455209e120c03e910f08b90a760d18bcf1a5615c4215829d047608dc03a8caf005e))) (q (q (ReplayFast.packedGroup 6 0x33546468c0511b614dc7f24155809a02746fc812f00ea00cc04382091cce35ec0f682e102aa06043f48c9e8303152414a41559a5630ac65781ff054d034604980e8813b01340c0815504ea027444b8bab124a127c308823f0902034204ec09d17ba127c308806f08aa41f43f183ed170a04147618093096613240558b9e813b10fc04e854f002e2f1c059861109020a0e22a89f5134d027621f8be1013a2f1424084030c221584068c0d108a909d60c08155035206040aa827502aa01340c081f90a9e005c5e38bbf09020fcc7c583590e3a2ec436686130a3a132428f4275802e2f020fcc017178906060aa8bcb179e2e9c1418bbc82ab01340aa818103f2225c03782751dd907e62c68561002e349401685311dd906060aa818106ca07e43c58cc883f34504670848108060fcc21581c3023a1cc439a84050e061ca41e284e70845060600b81811a2e15844fc4181802e12042b083db0e3a0a7c3888d1a82ab01340aa8181112e00b424f861100de3bb422a907d00ea08241f68c0500363b0c04984c9191a0aa48134181809a05540c08d33093e1844037845520fa01d41f6801b184e3b0c04984b3099202ac6554181809a05540fc8d15093e18440378455030201d41f6801b18363b0c04984b3099202ac64f41f983f20a0e0ba870b0ece142a13ac61d1d8507e669c849f0c2201bc22a907d00ea0fb400d8c2b1d86024c25984c9015632ba0aac15519b23354669811d07e60eac6634155806e02ec0aa8d311a1e15248364155809a00dc05d8123009606b42a48154835b083c0334155880613444e580b7816e10340fc806d058a168a091c20f064502ee7f989df09ad02be0179034813f27bc80f407d81ce303201ac0350dcd0136026801f00c7335c00b8ccc809b01f400f809f015e013403180ef002e02ec0d68b3a8177005c67f83fc80c7018c13a8b3c80c7313c6fc8cff198e03e41af404d815e007c03e804d09460552026c09f015e007c03e8c4f19a611fc251804d189e12d459e404d80763ac46638403102a018c02640af813e007c03e80af1afe1fbc6fb8cc9135235f460383b3017502be03e801f013e048c23d80171f161c746f387ef1bee26a40578c0282ab005c664847b0aa6207a091c15502462cf213ac791198d048e6bf8d7d19a603e40918f7b180a06f439a41f391b638320aace6719a61fbc0f689a9180a331c1d990e6813f007c0aa809f035106b606685531c9106a600b8ba4813f055404f801f112e06a40aa806f0359070e08e8872835b005c66483f306c105560d6807d003e225c0d48c4f174e070c30a8cc7090a100c0878155180a04b419e87c083872e9c3888cd2835b007c0d4889700fa06b40378cd2835b10ac5d384791f3106a600f89a90352086c2a98dee82f3127c093814b1efa05e40be83a50d3d06a65d3821d1bde14f466c41a787e60d620d2c0171991068629e88ca8303049c0a590ad0e2e3b4483e416380fe1a4c35c8485222102ee07c91008073155413a40358cda0db4332401f80fa007c01a80390176058c00b84810282329473380ef0ac20fda0a0ce6701de404c0a0886882c7058c0778481002e419c5e1416b97860a946524163802e2f0c69183e11f3e21a438e82250ee105762b089b2817702ec03e801f006a005c68c842b0ac23f6c38e8de71afa03e443940bb80fa007c01a80171a322f0c23d85611fb900e601a807d003e00e405d801716ae057465281d1090235fc07780cd1f59057605d8017202621a42408d7f01de284c69040bb802e02ec69140e38bb2376a05dc0171786120483584f901de046c1f08868807300e401a807d003e158405d83cb090235f4215908301f2219a05dc889041202ec5b44039806a007c00b8d1917862d5c013820f059900d600f807d006a00e407182731cce03bc2ad83dd0e4a1af400b84891bf23ac467f881f0412113c7dc84b30ade33d40b18c2281c7007c14d803900fa007c51c855b04ca00ec6be888900c6038a09dcd05228233ba08bc57311b1038e2ad8793103212047ca881f0e3a05ac3e384691e3502b64338fb88073007c03e8035015a00e4077855b07ba1c7c39487230ece005c2448bc51f9212cc7d183ed019210a427190ba81672f1c24f8bbe815b01f400f80b30ab6005c5e38481137e1c6c40f8bc5093e11045df409d97c2127c5eb40398166007a01ac47d003f01f400f8039013a00d4688804d0806038c40c403598e602b46888035202601d43b58cff185100d66888c730806121401d84a300963ac4805806300ea0e0401a897e815b31cc5b081dd090a033403086830d0e1a6c35c80ad222634a2056c0cd00520fcc558911118521bd4434409d8072007c03e80ad1a2207b461480931afa04bc03a8e671a5202747828ffa819f410c386868b1c8d02b603e801f16c21e44688406f893e04cc1d080cf0302178201cc01f179a01f40378c730072344424284031df630a405680e38a9234d2056cc73021e032440c80b7080e10344cb88450b0e0b44096830a8073007c03e80391a5101be00f8bcd1a6e01f40378d291a2200b41f08075044a046c755809d82ea34d2044c1dd1d661be2037c01f00fa00e63888bcc803f155408b809d1afe045c04e806f0072007c03e808916a22d74056850113c5022608b809d003e022405dc1dd07960d0a056c07505ae) (ReplayFast.packedGroup 6 0xb6c8b387d082bb2d14085843102b9045e57b818b028e10fc5aa81170f962d5a08bc12502960e740be84a10c2615942af8116833b08642938d510039062e57b8b450242062c5ac414784a2051c5ac418b8432367c03f4171802e2d620aec50304320bec1e68714813b00bc117829313ed0036006809c81bb1c9435e8d52810b0334069400d801a0374444820902e202141d980dd033a0032042c0dd1bee222411c8209010a003206ec00d02ba03740cf818a834f081c5cf419f8766150427e81d70fc6425c6c882d6831715040c540dd82ba0374006816501de0e74188854109fa05745138a2b079612347c5871d1782365c21581db1e36141c1db83b50f3a1e6c3cc85670cba18d43cf82bb0bde36120cec7ef0a8213f40eb83e282e309440e7856e810b00ec04280f902e21f8c0218c1e82e3150423d8603015900360b8800c81bb140c1d9843f0a8e01040eb8dbc801b06744448ebb04722b0c563886901ba0034077419d82ba2f0c0ae8f8b07961c6c2468547087e2f04754879d0f36159425040f78a060a3206ec87f1d7637dc652886901ba308200ec5031d2a47ac12782f9011a007407b418b83662ec20b8c48d008105766cf8f74828f151c7ee409d813a051c6d083e7172621fc8238c4a828f36841f38b931d76321a09cc3e701dd039e8238b98813b368409c809d17b637dc43a8c36813b051c44487ef1bee35f410480f901ce0ecc43a842b18323c7c2fd809c81cf039c611414792362f1205bc3b3016d04ee1e680568273368400b8123978a3aec69041178296014c1ce812522d205f47c0917b0941039e4a48cf481cb044c4a780e481bb10c428182ef04261b4c1e686ea81a73dac79c8362816f140413b409d8e622682021c21b1291010684b8f3b213500360638493023e165c38d871f0e4a3f646cd86bd1c8a01848038167001a010c02081df06f63aa40a3407d809622f40b8806c80cf01f404e856d07c20374033807d0fde06a403e87ef01ba019c073809d0ada034c29d81f9002e2f045df905b147e1c745bf86cd016e147a073c56901390376033807d013a15b429d856901ba039c158802d0036005c66584812111039e04e80dd00ce14ec00b89f91991037604e856d00fa0f840338017013a15a42b6807d0fde034c29d80dd016e12740f140dd802e037424082a51945037600b8fdd0cb63282033c06700fa1fbc06e8bbc80cf037403e809d0ada1fbc66380e7193e0f8411080671a1d037603e87ef01ba2e9c5e780e702b9037603e809d0ada037466a8cd902ea1c1408b83e119a5045e21588ee81bb01f404e856d07c2039c06e823f1a61039e04e8569055a01f206ec0dd19520e7c69540dd8766037410780e7065e048a073cc2b073e2fda06ec14b02461c5c127820f0ec502de1f081250742184c75b84c90482045c0c58357029a0524157407d81ba399c04e856d093e15a4308907d027204ec4d4807d174a300c01680e680fb00dc0258193016e399c03e8baf1756249426884811381064e7f984dd0b4a0f0c16a846480fb00b42ca802d228201f209dc13901ba02742b6849f0ad2184483e8e670276005c5d88c0f08ea1e1a09dc13901ba02742b6849f0ad2184483e8e670a7604ec0ce8bc517822dfc086c105021904ee00b813981ba02742b6849f0ad2184483e8075027233642128cc719aa30140ba84370e0a1a9c0f9413980ea037404e856d093e15a4308907d1cce14ec172801b0272306c687810d1a2504e600d82e7005a08948b9802d01ce30aa086c899086e04e206ec04b006e027429d85690a0e02dc06e89a9027602ec0c981ed1af63ac41708209021a33241168cdd225a0a520c9c1a51352069c5d58219032504ee025809d0ad202dc66988bf198e336466a842b08f2100c0ba87090e8611c409f8717038e205a06ec09d0ad214ec09d8d7d03da35ec75880f905c2082428b8fb901ba0c340cf81ad0fc602b46828cef066a326a0d6c1ad03fe005c3f48ca0852b0aa42018962835b02b400b834d183d02b623d842b0159067e03a82cd033e06b211fc39f195506b660d80d11a25067e14a8c2b0a6a32ba09dc09d0ad206b40cf87e305fa368409d419f8a7606740fc819f05e902de01b80b6833f06740cf8eb707da08fc14a8bc0833f067401b81a7173e36f40cf909a85fb2eec8a08bb085eb005c5df41ad813a14ec03a82e5035a343c173c2951a6106b60d6829502450b965e7829517790b3668682951a550676112819c857b074c26042ab8552046c05142a78c46134a14dc1d311d109d61128e1c813b00dc04e86350b1e0c7c72f415d873e2e6a0aac71d0d9a147a097c0930e8a112204ec155009a02740198087041237e409780f91cce35ec0f6850702ba26a4086822d19ba3384603843723cd04e617d840e821b26a413a810d19960d54645410d821a04e213ac34d181905760268155013a37e40978e671af60b840ae81ff0a9e005c67782a7194105760198d7b1bf204bc1708087041203e40f6815d04ea005c64b86d1181d09d62a782ab04ea0a6c1e6879705522fd20d3c48d034d0aae2a78294847f11ec1ac415d9bf204bc07c81ed047e1f8c215847b02b90a6e28182530daa3a1c6518bf5001e3c8a13ac4310856307a11fc017069a308a0ffc0171a350556026809d1bf204bc07c8e671af607b403a815519b2)) (q (ReplayFast.packedGroup 6 0x19c1288ba502aa407a071c52d094103762ff901e815311ac68440038006005c054848116a901262b4804c8007005c0548b59000601247ca87230dbe1d9c02480030ab608441298fc901a742ec27282708153000c024855b015208a479640a98006077405480171c0e366c38f8f6b178903160f0804c8153000c06280488107267438e4071802e282467a40498092038c00b80831af601c2041c049165e000c02481d301522d62038c04916b2000c2c68af680930124041807101a6404c4348003002e35fc077827d1a41034e00180490106286c03840838092000c00b8bc30b1a3482038c01700923464041801707ce21d40384083802e01245e18da11a3101c66108df701dd0126001801700e2020c069803b1af61cac653802919ea0fbc0e8821f0091034e0418071000600ec6bd872b03ba005c13083870a9e35fc07782f1192e100465140838006005c0418bc51d420a94653408380063a8406e4071802e020c68d80710272005c3f783f119e9020e0418d7b00e1020e03880030a9e005c04182f11941020e01d8017121e1c9c08f80f90106325a038cea10006005c0698d1f1a36329c5e2847b00e1034e001854f002e034c4878ca1194627bc7ed40dd802e153c2c680d385e22e62058c1d3015306141058674813b153c6eb901e80e3009c1eb40419c9a1dca003c12b1822095422c400380820d3c0388041000e000c6bd81fd0ad200ec6ee829c8007005c01d8ddd199e005c64580ef0076000c666872b135202cc06a80d2800713f4066802b002e00ec2a0904b00061c7438f8d970d36366c030819510da02a407d83ed1b76300a038c04100e2005c5d28ccf0b8e3a8466640718082005c5d28027002e322c0b48cca800f001c02081a48093061481d8e068083010400380dd009235fc077803b127e21fc75d8339182201c402389fd16722c5427d8b7080e32cbc5ab8b0b09f62d52024c041009205c4077804720d62bda024c04102e2001c020809d01ba005c57b8b571d422cbc10a8049168a0e74099823b0c32062c7778071209e15ec5ad409d81ba02745808b5916e2140410e80b10a0244fc26f817905f2093c5bb82030aae422c8b040b1962a239c213409d81ba150427e801715ee087404e8b2f095612cc73b850d00361d4c89f80b109bd027627f809d049e137c00d40498092046c585814b0339038e00b8b5681bb005c5a94049809215d203bc4fd0a8212647eb856f0e3a1c946cb86bd00ed034e154843c813308c470d40418082001c444803b10fe3aec11c809910d2034c6bf8c1101de005c6528d21010a3082069cebb111208e4434887f1a3232d41d9804513f637dc1998c30813302646bf857c81670ae41fd85ae813335f407c88890472082443f80b301de005c68d8ca10a8225dc04c801d1a2e04fc24480dd07b902ce4448239041221fc0598cb71942136427e854106ba04c2059cdf7111208e404cc0171a3633bc60e897705dd02461939150810b214435086d305dd01266a882ee8083001c00a80490082021407780911d42005c842857f194d02460778017210a07246904085810a3a8400b80911a3e329c0ec903f1f3d024600b80911f3e1c747268ddb0eca08241b880f90c320e74857809906a5024600b80d31945021600b8027010a34840488d1e810b005c1e58085007a390c25980b31f3e1c747268765003605e42b3858f0d3a348c08587cc8167005c68e821d028d021600b8085194a46240c44085802e02148c480e2810b005c1bf8d1c8083012402080b31d4203bc00b8b99010a2f12059c0b31d422e8c283812317b6410c49d870c8167005c7508b9903b2151c1e580cb178212040ae8bc70b92188c0598f73101502ce48088710d1e3e02020c04101de005c5e18165178901060fc804901ce00f41e58e43077a3fcc1f2804117860e5c5ec4041807a0f2c1de83ed1c8612cc2a080b3020a05bc1508477008105be2a0835d008a0ecc27e8b85212e1344014809302de1c140fd877a8167150427e83cb178226fc24080cb0e361c7c394908d178e02cc0bc879b1dfa2dfa073c0e717860b4c5d040e781ce15041ae81a6833f410c0c6c4030f1904161ae8a3c8093012401380171a36151c79691711a3208547508ca080932efc5eb8105009206347508b9c831b0b4c5df404997aa010427e804917a6117c449418b8c3204cc22d415d8c22159424f828281a7032c06941478716376a08bc42d1b99042e2a381aa820b151c5eb4099803641e418383fb07f20adc1638f13230101c61b9902d0c260d4a028c093020a0aa444d4007800e01440388b4301322c1c2a38a3e813337dc58d848d01322d042a08fd70e3a379c6cb851913521bd421d40999bee123458d803b11da26a408c86fb0b2d01c60038051087e1234579807109f101460038051002e026443a8c02813337dc09c4051802e36845d240038006002471c400d89860632003c00d000e005c44482390672082475d8b570a02014412885530cd101464448239067237dc1a68b0a800f005c57b8b59022e2c2c0a3801500a22d5c246810b08623d0c0038e690d261cdc0e1405182ba042c2188a050a06014404c8eb70a7615941f68b5b09221012028c23b073a042c2188a05087e2cbc017821501021a5434686d31ae6363c74a813f05f2093c029808d22d60a240288b6d1b02) (ReplayFast.packedGroup 6 0x3b5c0098ebe866f0cdc0d64039844e00e21dfc1291bf10d8e24a8362856b049c15a874d0b1d0ede154896c876b22243f782090a7201d219bc337038d06fe0ee81be874b21fc11f43918a761564026438b8f22065219bc1b30bf60cda1c3c5f30bf6088a1bfc067028d0dee03381fa86ef357c34286b686e3379c2fd83d30dd90db60e9819486d31ebc3fd84130ff10d9e17d807482bf0fcc089848f01923e641b58f7502be10bc34981910d721cdc33d816711ea112a1b2c4a30f6e1214247821a86c70e242f8873286c30b340fc80ef00ea13ec0e442178976085c48f4071891e0d842808fcd00e205021b0c48f00e206520afc287021e00b4064848f1eea3e6434a86910d260f443698e0f0d7208540c2886f02be0fd410241438192050a011ccbf00450d7e0a784ce86bb01d41728fa085a70b4c0d543599de20ae42d88fb886af3a8c74943558372070a1a9c7590e6e020a00fc53b1706007a1a7c11f0699054e0a980a6866f12ec01581d90f6101f61a2807c84ef0ecc13b422b84560cda1a6c0291e99007e130801e866f00b419b43438f9607ea19ccf7b0e621cd419c8ea8867b17ec08f84490e621cd437483399c1e0044052416187ca058219ad04307e6032c23c818c8663466c0d6432f86461bdc03a43138bda440a155c02f05550ad6093874d0292046c15488ad0b9205a418981fe846308c4040412b825601d415a82b90b5616c4867432581920ad2027c403090a2052001c003009d0c8e001847280bb000c02e40e18006038218bc00321290c3600188be860b000c19242fd8006234a17ac00311c50b9e00190a685cb000c8ad42e1800642ca16ec00321310b6e0018a5885af000c52b42cd800634d215dc00314190ade0018ad48563000c5664075800601d2157c003179d0ab60018bcc854b000c63a429f80062be214ec003171d0a560018b808527000c5e8428980062d82143c00319590a0e0018d1084fb000c6974265800634da12ac00318e509460018cd8847f000c669422f80062f22116c0031a51088e0018d2c8437000c693420780062f2a0ffc0031a6507f60018c7083f7000c5af41f9800634c20f9c00316c507b60018d2a83c7000c69c41e1800633520efc003189d076e0018c7683af000c63741cf800630a20e4c0031855071e0018bf68387000c61341b3800630920d6c003161906ae0018c1a8353000c60241a78006344a0d2c0031a1d06760018b50832b000c64f418980062ef20b8c0031a1905be0018cc682d7000c55d4169800634520aec00316b905560018b6482a3000c590414780062cf20a0c003195504e60018c8c8263000c658412380062cc2085c003188504160018ca88203000c5cd40ef800632ba073c003174d03960018a3481bb1514779405181960142062c00300ce313a05ac6630ad902b62e4862311ad02a608c86aa813f00b4372409d893e05f2041c3f302a101de007886e80e30fcc15480c901c9005e364852e8007000c04f806700ee01c400b80ef20d2333a038c071000601dc041801704e62f12038c0170006027c033807701de333c2b080711c0a379203bc01700ed024677882b907f63e8a03bc077013e151c041809d012235ec001806701de12641ef871d0e4a393435e80ad20d644445d840918006020c03b809f01220274170806701de151c01b84991bf23ac403e80a90a2e146c28a89a90162325a054c09f00ee000c2838083087e3e8c229844f0a3a1fac41187fd0ada0b741938635016a02c44d4409d838a000c01b872b0123000c03380ef20d62e640588ba480ef000c041809f00ce03bc0548077199a126483281410e3a0a7c5e14077810602a406290130006027c03380ef012212cc501800300ce03bc03b89a88123020c05480c52026000c04f806701de151c7d183ed07b21c743928d970d361af404e800300ce03bc4d4849901920444865821b0122029a062c09f0006019c077854707b21c74726809d015b000c03380ef1b6e2e92054c09f01060a1c04f80a902d63332054c00300ce03bc84280a909762e62054c00300ce03bc8b68b99174a088c50f409f80d2000a041c08303fe020c0548017000601a466480ad013e2efc6bd80b1194102b6001806900ce373a04fc00300d2027c66440a9802e020c001806900ce03bc6648d19013b126404e4083802e000c054808300d2019c01b8ccf0ac203144448d7d1a0202b2062c003010601a4667806701de2f1437e90648153005c041800300d2019c1288ccf1a42156c0624083802e020c001806900ce03bc2a380e701520372073c00301ce01a42a3808300ce00dc4448d7d015b01f46be80f90006019c251888904a203bc13287fd0a2e02b43f1838119950376001854700ce09440778ba501ba2ec2073c00300d2151c0338251000601a4062c5690189020e00b8003010601a42a3806704a23f72041c003006e039c0418d01000601a42a3850700ce09440778ba51732407c75b871d0e461c941f68de70d361d9c35e81010192044c0cd8167014e101422585df11e9020e001806900ce09440828d7d201604a46458ca517ea407c2188082820b000c034806704a22e945e1809da03e1c8c3b3854f04a642ec1088fc909ca0272073c003006e04146808003032201a407341058a8e000c034806704a20f5438e86cd11c211b466640e78006)))) (q (q (q (ReplayFast.packedGroup 6 0x7cc0fd819d07e60eaa028c05103f222140d34051862e01441aa81a50d460922028c02700a1020e03480750646020c14f8189066a081a041c0690432095c01380810d1a1c0c39e81f900f7425c0d24077813e06b2028c3f301960ce2021c27d01ee0a0a012c0e302f9004e10c821302010006009800103da08fc012888902e2010c03a8245029e08b2021c23f030207b2012c22f005a075c087823f03da05c41078ecb010100461128fca8003004c008800103be123c1f981130192009402181a9025237e406a84a31081010e0498e8b03c100960ef80e707e600b4089835703c100060098011008601441df800104560aba000c01300020044021808300a202a42a184fd006e037c247831104220fcc08980c906c601dc129807b020200942258f7b0bde02ec05386a10eb61b7c3b380d30a1902ee129854309fa0a8c08f86bb02ce0df406086e10dde1e14181862904061da40cd40258e721cd4012811e80f7094c2a184fd006223841cc86cf1ada1b6c707875304e2029c0cb850c80ef00040418051015200b411486ff0d2a1a443698e0f00ee358a028c0110002010c041848f00a237e4444834b0ad2007c251854b009901460008083091e014415781f5039101460008043010602ec01b811304220fcc064807b052a00ac1b582a300a101ee06483f3006e123c21890d31f321cd4012807a8177123c0e781f50559020e152835f04a9010e04180428153057c156404380020044152825502a2150c05480bb05921bd402140bb854a054401480cb07e6041c19c81fc81530a7438881fc80f705ec090405180fe047c34a404385e2042a000c0110002077c089820102b6039c016816f061a01ec34686910e06383c3a083c88003004402880430152056c157818909a2152412985030a161dfc0008760808708ac02887110086069205acec1032902a6028808381aa03241b240518022014414e824500763ac44768151037e0b22028c20f0e7a07f2021c20f1d9618ca015cec1038d004603a802b00a2010c12880e703be018c24785fb09fa020c39c875b00223ac4104853d0a1d0046028804300c601d40ef848f01061cd470783f30e62094427e8147069e004481c81e08087014401580750086123c1c080a9016a00cc6fc88890ad201f400f84a3131502d603a80c9016a0ddc14440b587020464247822706e21ad2054c2ad055e0d4c389404384aa010c3ac83f30e6e110c0fe4051805601d4028825101ce077c6bd81e1027205bc05491f90d310146015807500a2123c1c08201016a3ac40198df91af601f425183590176256c4c482a901de13440ca40b580ea0e0408c848f055e04f41f980c9051a1f5426b81890a92134405a428d907a119c45a420180a203540648ea100ba3c3205ac8cd117202d4462405187e607f42518479099e1f644074043854a1c4c12a402b80561c440f0402b80ea0894170807f0d261ae4021822500fe1a543b3802a8087123c888402b854a142c26740138056004c02187ef045d010e033815d047e3b4c0f640138056004c02180510402019c3f7829e84031fbc157818389fa0624146820682f713f414a8189042210c41d9811f0dd5048614a8101031210c41d986d4823f094c2a1875b0dbe1b4c6ad82711ac612cc0bd40518fde0ab2021c01300ce010c14481470452095a021c02700a2010c12840d19c1e023c1a6405184560144388827c80a3094c11485431add004e015801300a2019c750405189de039c033829f055e04040e880cb17662382009c067002607cc06583f3023a0cb47ba40138056004c028837f004e010a028c24109923adc01e83ed023a00b42818253041e36a434a86910da6383c100800f030617a2009c01302720dfc017804381960fcc08e833903c1004e03380131dc2048a009c20f1bb61a5436988e100260502015c0670056010c0f6823f02ba1f6c0b8404380ea048402882af059a37dc02181c880a301d4090806700a2039c1bf80631bee032c1f9802909fa06a4218833c80a301d406885fb0e261d6439b8051053e37dc1f9811f0661014603a87130eae383c3a98d6d044e0142068c2ad1bee03440e74121824208ae38881f882430484031821d0e7a0782090c0750242019c107822b051213f42fd85431b9108ae6ed86950eb61c4c39e827c805701d40158d7b0456039c106832e87331a6c3668cfb01490cbe6bd80e700ce0a7c157800583ba0e640028674845735ec03a8067045608fc0ae822506460cba1ccc2530a92077413886750dba002c6ce432f9bb61a446cd8e0f1d6e0fb481e422b80ea019c1158147044a095e39e81fa84573adc1f680270242032c10c832d010101461f98d63001e0d3a015c07500ce00ac0f9825103da03bc02882af1bee07240498399037101460e887c90d2a1a443638e0f07e608aa015c07504ae0f0403a8067005608bc11f815d02e237dc0e8804500a206ca015c07500ce00ac14f81471bee03440d6402b80ea00ac1978df7078a06ac0d48045019607446d288e0865f039c0c481d101960fcc7238e19065d0f1617781bd0d9d0f060828101027237dc06881c684af01d40338257078208fc0ae817103a223843658e5887831f2434a86d311c20dfc72e816e84af086403381050272048c090802700fe1a5434886d31c1e358c06582568027083c013842b1dc6) (ReplayFast.packedGroup 6 0xa7c08a80bd03f503ae00f8147070207cc0198123007a0a24113854301d60f0c25980f30db6365c28985f3009103ce0a3911d03e503ae00f814703e60a24113838107da032408880eb0db64472075c25309fa1b344db8398803f00cc00f8000814f0624043c2ad029e0aba00fc087014e0e0400f80eb01e6045405e81f881e71524129827481d70abc0c08188814f01a40f0806904a2013c1f6816f019212140c68174803f013c67f8df91af604442278453023201a42b4804d003e126c2a5408780d204e40438cff038e03bc8638140810f01a409c8101022a02f40a0407d84320834073403380020564075804f00d2029c67f8df90066114c043807d06220644027884706f20c241b78716814f01a405383110322091c1888191028503ae0ac808301d503b6109818500620c440ac835d0d2a1a4434986d31c1e1ae410291ef079e0be4047813f026e03ca075c0eb028e087c0c8831102b2032406a812b0552091c18740eb83e606b407f80e5028e087c37840e582b2020a053c215043e039a02fd19301e9016615481110062087c0e880c70012029c0cc861f0016017a004c0c70d8a1b1c30f868923de002402c40e18a0e0e4205ec22502c502e634986b90936432a04ac54d054d02462808dac80e7039c10882ac80d700dc7b785a1096201ca027c001006e3e8c027806b0b1e024475b82c500d2019c16883af0ada18c4253812081230b14034806705a20ebc01b858f096601a42b680670c62129c1908169112e07fc098812503c501ae31a804f05aa00dc7d1806900923adc25f806b031e02e438b406b80d233e2027c06900d6013c31a8f3f0091013e01b858f00d201ac027840d0582019c20e406b80d2019c03584a680db0954141827d028a073a035c04f0c6a0b04167803700d2019c02580491d6e07c487f404f806e01a40338113009e18d41d680e10ada163c18f897d094e01a40338635075a03844ca841b1315013e0898075006e3e8c0348067012a013c206815707d601ac0948eb70c22024422d80ed00da148403e837880db145c331831480d7012c67f80371f4612cc24b806908aa115c304860f0c2203e4075804d133614ec2c882b71cee0392027c113081a013c094807500d205bc03384cf070200dc1de8fa31d6e13141b6871700da37d403584b1076101b6034804b00da070405e8368809f103404a8113006e0ef47d184b300d2019c08e804f025e01d4206806900ce0e040f0876b080606a467f80e705ca032409e883f08a22204195832710b2217c0d78090827b01ac8bf90f510361f4c26d84eb102d013e03a8069027a0e0402781e0827b3e8c259806900ce04be06281fd00923adc152810b024b152415e411d806e3e8c0348067009604940948eb70c223fcc08e812f1bea36641d4412f80ea04f42018983130204bc2d384e911e504be4c3866706e625cc097831d0566256209ec1e103f215242688992823b198c32f811c825f2614431841f12f504a60348048824b01a4033804b024a04742d385a1072504966fa91c907510256089806900ce0eb407081db02d2103425381ff090a0252089c06900ce044c09281290ada04bc83c804c825f01a40338157022504a630a907102ad04960348635063e172401b86350b1e01a431a856d105503ee07d801b05390486190804881f703ec00d8294823f01a407381a9018a03f408c411380d2019c2068037077a3e8c0258717022601b487a825e823b1fe440084110ff5046603481a903c203140a2816e8227169c0358113101a206c20f87b48227044c40984190f65044e20984110f7503de267810b073e0a92071c555053500be01786cf0e0e05bc0ba81e0805f0f1c0738215030a00bc062907907da04b484082f903c203d4047810f02de05d4064906f0e09037e0b281a681a307f40b281f88133083c1a3850a8117153485f401d89fa0072012c21d00c5007629f8e74802b13f429e808a801b019c0f9400180020984034802503da057400681710766011c0228df7074a06cc08283330fde01d2006c06902ba0ac40f68261002a08bc0138171008e03440a580df045a087410d90430e0a1c3472686cd0d160264734801d1c8e01d407c8105039607542638233007a026c00640df82e2011c0a5806902ba086c82187050d9a0eec0828215003903460b8806902ba06cc06f822d09fa034410d40df80d205740658171077605fc08240d1886e09da012c001004a3aec0688df700a221fc0f2807500e2034e166804705050346000802501a200040128ebb00d201443f7887f00ea0bf406985fb01be06b40e482d705b606ac0e380cb07e60ecc02282a902a5037e21883f3025d034e14481cf05060a1c02283b481a305641654025804a000205dc29d055a059415740a980d20a240b281f2804b009404f80830c0e014204fc2af008e0622041c06903e6011c0ce4051854a011c267404383fa07e449981a4804b01a4012808300a2052c02182ad055e060c14f4043813e010c16687cb03f1010e08e83f3004e07540218e690d22053406891b080a301a4028829f052a0c1422e820680a301a4028809f86860a22028c11d062e014413e81a506aa1a643af81f880a30fcc7bd84390e6a06f40d5402581060e74028814b024a0092028c06900a20a7c14a81b90d321c0c0c49043040d014608e806900a2)) (q (ReplayFast.packedGroup 6 0xb9c0b64013859a03bc17a81cc800f014400480690056129c0218007002623c405d4091801202440f140878012076c04381e28123011c0b4408782ca0992004c00101320244034802b01aa02740528565010e0024227909d108e010c03a8325071502967848069013a024401580bb013623c4009c0df01a5002604c801f0aca41e404380750026184422d80f920f201d404c8565010e007c04e8069005602940808029055206140ec80090331029603a8069013a0324048802b004e1be43488d9b0376010c0ca80ed0a06069a04ec09100a101de034802b019a02ec06a80768137034413e4099812201a401580510086033424284868123052c1d38001024e0272003cf83000d021600b810a81071ee43d7826f0f49005e25d8017042d00e61c081dd1ca2385401c405982360894044402b83e6000402c802b01060a7c0a382890452003c0a881fb010a13f40488f61013206b2048c091035a0164015828909fa020c14f8147045207ec04cc87b07660672048c1fb000200ac0078151093e01b431180590ad6020c14f8147051208a40708085227e049c1b9845b10a625141a08074810b01640158091000202140ce83b3001e0a240fd81f301c2054411484fd07ca100c016887b035a44fc1b98117093e15ac8e9806c812301640a34077821e2102033c5592171016601582890002019c015856700b1019e00781fb03e605440bc81ad086e12e40ce405981060a7c00781fb02a201640bc83a7035a07cc27e8067049e01bc03b807480cf020c14f828b033a08241d9887a80b3067403681f30a7e07ec31184fd001e054415d83b300b20a840d684370dd61d9c0334059876601b40f9853f03f6188c27e800f02a211dc2018059086e06b4093814b09be10d41ba89d2810f0c6c2af400b8a92002a015c02b1d42048a015c02b0106000414f82bb001e06dc03a8151010e006c0a58f7d03aa006404d8f131cf5021e0078151005601d400081f3010e08ec0588146810f00cc30c813307c2116c036902d209e02b2015c02b006607cc0008085062206448f481ad1efa049c00c82ff0569021614f8083810635fc0004083801e0542039c139020223ac0774025804a01ca03fc01b1cd101b60aa800f009e076a005c4d104a6140c04c800b0efd019e268853280b33b7c237404f80d2019a019c37b00d207ea015c03302a1008e02a80d4803f000400f802319fe16cc28b8f2080470004148806b06220004059804f07da35fc75d806d0066015406a802b0046020c02c406d800235fc03582a502160b248f481fc803f00046bf8ebb00d601fc121806d00aa007c043406d80d60c44000806d00fe090c059804f07da35fc75d80d5010e00cc0158023010a016602c8250810f03dc0ef4085800201b4027807f048601ac6bf80d5062202cc1f6802b0046020e042803280ff00040278d7d08a61482027c03b009e3bfa036cf09000101ae01d8d0100e9017e0ef814703c23a0c0b7402f83be44ec267402b801e071c06382a900b2084c42a823d0351008e00786a50281003e041810f0046020c007807f0e02032403486930d723ed402440238106043c0158001006601d48d7847700fe003c041804f07da03240168023041e02040fc8691034e1ca47c340238192008c0ac802f0b820b64163816b01ae1344421402f80fe03240198075005600048d78619001e013c1fc803700464244041804b02b2129c01783b909923c4c13383070bd619641a8402f805a01fc01980750c32013c01b83ed0096148c05f8209016a020426886910f86383c65f85a4801f01fc0008023005601a4041803300ea0944064810f001e00bc0e28138801f01a4016804f07da009404086950d221b4c70780a5011e003c02f402b80fe01a40418079009e0fb40ac80fb005606a404980c9005a029434c8d4d18b60782015c07f02b2020c03c80fb0192021c03f802b1b6201a404180230192056403c80fb0096393c0358ff309da20ec87a8d60805701fc0418023009e000401b815900f203ec025803300ea0ee404881930f8600ac0d380bf016900ae26881c9028a07e2011c07f009e008c1dc808300fe03e40198075000204b4036804f07da0324016809100562ac430f86931da900ae09680f9039202fc01540918192021e016804f07da01a401280810d2a1a443698e0f156202946f681c880db01e408f402380fe36c403f804f010603e40198075000204b4227806d00f2012c0ac80371c9e12fc035811f07ca0d6c87a802d009e0fb4025820f01920204348818f1c1e008a036cdb100d200942598159010e01b42aa8090810f018c26a8250810701fc0198075000209cc157807f00d2039c000804f006601d404183b90312021c05f839f0201020e03f82af00d2039c6d884b301060ab47278101031215240e984c1040d020e03f806901ce141c0534025841e009203fc07f010600cc03a80011f0602a203fc15901ca0354064803300ea00040a38083051202f414f82290f4201fc096868d1a9a0b72072c0bd021e0a7a05ec03300ea0e340004083800200cc03a8619010602f409a845a817b000401980750c32020c83881ad01ca051c14f80fd03e63b0475b8122810700cc03a800101ca051c0f98083016202fc091408382b206740fd83b9019203540b0403382b2020c00f80010066048c0a380eb0522) (ReplayFast.packedGroup 6 0x2600a80750706002408d889c80630a4c08d806480430704010400980ea00541c182af0116081a002c0050076002408580310072038c00a403b8076001400a80011afe404c152807503fa043460882c88073001400a82550fde37dc6bf8075039e08b404980e9059900160078039002a009400282cc8073003c06680770072402c03a4039801e00e400a4077801e009403b807901021a0c3608216810301840074079801e0054077854304a600a413886db0dba1b346cd8e5313fd01de00c800e80af003c0ac80231c5d0096740802480ab003c14e403785860b0402b402180aa008200ec055003900ae01b802a8097012c015405d80aa0172034c20b0b110196044801480c70db400a404f809e05e202fc0191ac90106020801480a7083c00a403d8c6a023a00cc1dd0029005e0078254802b017c0328091013201a403c801700a60054031809b00ee44fc7be812706e6025c1f4874d019602143118483007a100c0cf88c31106028406c82e912cd005602f80650a0e01e403480990092005401e40178002017c032809d00c600646bf80170206026404880cb00bb00a404086911b360ca403083ed00b9006604e806300be01946bf801700fa085403a81c50031027602f80651afe005c10e807909fa01a443d83b30079026e02f8065013201a404d8053020e117204dc05f00ca37dc00b871100d1017675b805c80bf003c014805502b2017a020c20f053900be02086828007000c0174073800601ca03ec00300f9017e001805e804b000c012404980060122006c00300190266001837e8123000c062404d80060132047c003063d0176001805c810f000c70540858006225a03fc00319f1018e001806280f7000c2b640798006094203bc003047d01c6001856880df000c2b5406980060782032c00303bd015e001825e80a7000c0d4405180060eb2023c0030499010e0018246807b000c0b74021800607da00ec00303dd00660018138802f000c07340098006007c51c40078496000e00b8021086e006400480010006001c034802b007a03bc00e819520860a14382813100361a9c2b28e0d00de0d9a01ec01700d200ac0ec803d019e069a01ec0690796008400b8003000e006c0048001042a47a4021807500a204cc11d889e8043006400380690056072416981c6802f005c00cc3bb0011005e034802b0006001c00d8017004e02940404017801207e400381c30002000c034802b0d2a1a443698e0f0036024c1a683ed1d6e0504177804300ea062c0fe40098012000c00c8069005607e429e80170282008403a8233007a08740d283cb030e24b2010c00903f2001c0e18003003201a40158027021208c4346870300f50026034802b008e00240298021099d002600c8003043a014c004809300d200ac0658003000e006c0d38001086e00640138427115e1a5434882f90eb6383c1a680a307da0a8c16f8195055601d41ce81330bc20d4418981688013014c004801880a7001c034802b0356011e82187051c9a001c00c800300d200ac013807e808701a4015852b0005006613e82cd0032000c003806900560a0c82187050d36006c04980cb069a05fc1f682df050d008637980028033001c0e74013836a22ec4d788ce801310dc03480b70055000e009887f0012004c00c800700d200ec6ee8fe100ea008419b80090026006401d8ddd1fc201d4010800700d200ac6be888901f208241ac8003062e17ec28082fb0c421d7439d85110bf21122001c21b020a000c3c780568043001c034802b039e09f4143822d042604ea00cc87f01a6010c0038051111208e403a8361008e006200ec0ef008e065200cc4cf035613ec0ca4013831201a4015820720861c140038295086e0ecc0048f1b05590026000801f03120024034802b003e062402283b3000e0a541038437213a01d400982931dde08dc19981008027081c14282ae8013007c10382af00d200ac2b280650525001e03b807900ee001c03a80690012000426f913f024e3a8476882ff0796008429082790236111a004c0690056009c03880070012004c191807505ce020434a86930eb61cdc04c8019013a007200cc2230342078a009c077029600242b3805300e2001c03a80690056137c89f8f7d024e0524127825d06ea0be400c808f07d20b9c1e5858f0616355c00981e70236225203bc071000e01d4034802b00a2024404f838505ce02e47e54071800e01d400480690056007c6fb8889046a3c241ac861b094a0a5c042838712da000c0388076810b0994143822d0bea0eda003c085000e079404f4085800e01e60048069005637dc103829303120194157407783b61544042400780f20024000812d000e052c0538567010e026c04e84a70906068c03b82a4814f001c0a588a90001001e000812d01e20fa404b808f001242f431782f900f201a40158007073a137c8b4824f01b20ba4179902b0ace453414782090025001e00484a7235e001a052c215028102762a8854505990266132822d232209f200ec38710c9004e013809907660114009809d014a00740e68140814b0734098409d850e140c0c2830104050076311853f003a23744e9876108d20e8a04cc1a702d206941418195003a1da4875402189be09ec13f8f7d004200640a58127050205dc04b806901b20ba40d882f70186002489f862f215e))) (q (q (ReplayFast.packedGroup 5 0x154019840309a2012c0158193102d004601482af00be0622004c009062201ac00a801100260074010806d03c6083c2a4803080430024188806b0022004c00e8015041e0084152800f0712043c06386f90d261ae40b3848b03f1008600a8009062201ac0088013003a083c2a680210062003a010c01300420a640044031802a094c17887e50fc200dc03f824101b607ac085401d802a0a4c157829d00aa153412980c70fca1ee401b807f01b5004e0088009062201ac00982990061004e0088015002601b476981e28027004400e910f001204cc30c839b0ba6004c812833b227e006a018c0150526081c157809502010076018800900220054188806b0c32409428e82411a8e12cc3d1801d00d900c6004813300221864317902d0c620d44120851d05822e5a00ec29303c604c40ee802d00d1004600483e1006a0044004831100d60a740168041053200c408540118022002400a800f00ae0334011801d0f72090413687a6806b00440048259006a007600a800f00ae033401180830f7209a43d480370382007201ac00904b20086010810a80630a9400a82530a063a5436786c3096618b2008c0090742004401082990215008615280b10029004600483a1062201ac00783950c6a005430c8507087e033401187bd0f720e3c3be8785004246bc07d87a1068a1e9c131826b0021008633086590f761efc279840900231e9404387a88013141c21f80090062056400780350c6a00e406680230f7a1ee400886610cb21eec3df85930baa17f43be878509e610243d287a905da0082008c159001e008c0668015003e01d479f87b707da1214103810f065a004201cc031002a01d41c08056806b00c40ac801500ea0e040288056806300c400a801f00ea01640fe80318062393c00f800900861482018c035006200fc03a800909920ee47788039002a0a94085803b055215242c1896f09a2133a01cc015093e00e41c1803d0b9205cc4ca403b8076005201fc075002a0bac01a84c90b4e351c24f803b854a042c2a481d3095100d6004851c8063002400a801f00ea00c4157829d20fa043414a4031807e01d400f80090062147422a83ed002a089425984c9097e0ee47f983e5006a19bc07c806500760e5c00682a480770054267819520fa02ac04981aa806b0fec2de8f51057e174401a40098012184400a801f00ea00ec0288031007e01661038059006500c601880748077007c3088075205e00ec018c06d05264654018403b802a0e0c01e85c913290026308800919ee00e6042801f00da0a4c11280308013182c308862b08a2113430b801f00ea01f475b82b90086002412d803d0631) (ReplayFast.packedGroup 3 0x2400181e905050026015800300e20024001804d0c6a163c31a80330096003406e82e306ea0232004c003002e003c00a84cf029e0a92001c00b003e004c00a80270012032c001810f00ba08848288e4f00e60652001c00305490026005801f00260054004807b0c22127c83e80cb0036007402e400b8096002c0198009001a01ec0278021003e004c0168053003645ca010c015003e004c004853b0356006c01084c9017e043403a4021802a06540318221015e1dd434a813f0dbe3ad4046401d803e083c009400b803e004c00a800f054a002c26740138022002403d80550c22127c83e801307ca3cfa009c189055e)) (q (ReplayFast.packedGroup 2 0x1eac2cd85db018219f43c186010c0a18d42ac806f0f71001e0018006801b002c00480050196008c104800d0f42000c00a80610d061a2472686df001e043c15680670091003e00a800900060a743b98254801b0064004400580060012005cd7f002a002400180290196004400580450f22016c017827c8017) (ReplayFast.packedGroup 1 0x10016002400180230196001401287a6800b0024002800b0196000c0118015087e00340038191008e0c441a58345067e0d243de87af0f5a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26917 : (runProg 6 (evenMask 217) (s26917,get4 s26917 0) p26917).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h36 h38 h44 h52 h71 h72 h74 h85 h98 h102 h103 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u104 := (R u103 (R u101 (R u71 Z1988 71) 101) 103)
  have u99 := (R u103 (R u101 (R u71 Z1997 71) 101) 103)
  have u111 := (R u103 (R u101 (R u71 Z1999 71) 101) 103)
  have u119 := (R u103 (R u101 (R u71 Z2000 71) 101) 103)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s26917 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4856 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5986,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u44 Z2172 44),Z7332,(R u44 Z2172 44),(R u44 Z2172 44)⟩,Z3181⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z5034,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1236,Z6354,Z1236,Z1236⟩,⟨(R u44 Z2440 44),(R Z7480 u111 111),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3351⟩,⟨⟨Z675,(R Z5379 u36 36),Z675,Z675⟩,⟨(R u21 Z1467 21),(R Z6729 u119 119),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7711 u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3620⟩,⟨⟨(R Z829 u72 72),Z5727,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1620,(R Z6924 u104 104),Z1620,Z1620⟩,(R u121 Z2937 121),Z3876⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4886 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1107,Z6046,Z1107,Z1107⟩,⟨(R u44 Z2242 44),(R Z7367 u99 99),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3211⟩,⟨⟨(R u10 Z478 10),Z5098,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6458 u99 99),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R (R Z2482 u104 104) u108 108) u111 111),(R Z7533 u99 99),(R (R (R Z2482 u104 104) u108 108) u111 111),(R (R (R Z2482 u104 104) u108 108) u111 111)⟩,Z3418⟩,⟨⟨Z691,Z5443,Z691,Z691⟩,⟨Z1509,(R Z6785 u104 104),Z1509,Z1509⟩,⟨(R (R Z2803 u102 102) u117 117),(R (R Z7794 u99 99) u119 119),(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩,Z3692⟩,⟨⟨Z909,(R Z5763 u36 36),Z909,Z909⟩,⟨Z1648,Z6956,Z1648,Z1648⟩,(R u121 Z2974 121),(R (R Z4733 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4914,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1139,(R Z6093 u119 119),Z1139,Z1139⟩,⟨Z2339,(R Z7402 u99 99),Z2339,Z2339⟩,Z3271⟩,⟨⟨(R u91 Z558 91),(R Z5155 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1379 91),(R (R Z6584 u99 99) u111 111),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2574,(R Z7638 u111 111),Z2574,Z2574⟩,Z3489⟩,⟨⟨Z725,Z5499,Z725,Z725⟩,⟨Z1535,Z6826,Z1535,Z1535⟩,⟨Z2862,(R Z7840 u119 119),Z2862,Z2862⟩,Z3753⟩,⟨⟨(R u91 Z967 91),Z5818,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R (R Z7004 u99 99) u111 111),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,(R u121 (R u91 Z3040 91) 121),(R (R Z4760 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4987,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1201,Z6294,Z1201,Z1201⟩,⟨Z2388,(R Z7442 u119 119),Z2388,Z2388⟩,Z3309⟩,⟨⟨Z637,Z5316,Z637,Z637⟩,⟨(R u27 Z1399 27),(R Z6680 u111 111),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u52 Z2648 52),(R Z7676 u119 119),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3563⟩,⟨⟨Z800,(R Z5612 u36 36),Z800,Z800⟩,⟨(R u27 Z1566 27),(R Z6860 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u52 Z2878 52),Z3820⟩,⟨⟨Z1016,Z5852,Z1016,Z1016⟩,⟨(R u57 Z2076 57),(R Z7036 u119 119),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u57 Z3118 57),(R (R Z4809 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4864 u8 8) u36 36) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1095,(R Z5998 u104 104),Z1095,Z1095⟩,⟨(R (R Z2219 u108 108) u111 111),(R Z7338 u111 111),(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,Z3187⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z5039,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R Z1248 u72 72),(R Z6369 u104 104),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2444,(R Z7488 u119 119),Z2444,Z2444⟩,Z3357⟩,⟨⟨Z679,Z5398,Z679,Z679⟩,⟨(R Z1494 u85 85),Z6768,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2771,(R Z7726 u111 111),Z2771,Z2771⟩,Z3647⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5733,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1626,Z6932,Z1626,Z1626⟩,(R u121 Z2941 121),Z3883⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R Z4895 u8 8) u72 72),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1111,(R Z6066 u99 99),Z1111,Z1111⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z7374 u104 104),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3234⟩,⟨⟨(R u10 Z483 10),Z5121,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u10 Z1324 10),Z6482,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z7540 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3445⟩,⟨⟨Z705,Z5462,Z705,Z705⟩,⟨Z1514,(R Z6791 u119 119),Z1514,Z1514⟩,⟨Z2808,(R Z7805 u104 104),Z2808,Z2808⟩,Z3727⟩,⟨⟨Z922,(R Z5771 u36 36),Z922,Z922⟩,⟨Z1653,Z6976,Z1653,Z1653⟩,(R u121 Z2978 121),(R (R Z4737 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4941,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1143 u85 85),Z6098,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R Z2354 u38 38),Z7408,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3275⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z5177,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u91 Z1383 91),(R Z6592 u99 99),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u98 Z2586 98),(R Z7654 u99 99),(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3496⟩,⟨⟨Z751,Z5507,Z751,Z751⟩,⟨Z1543,Z6833,Z1543,Z1543⟩,(R u52 Z2866 52),Z3763⟩,⟨⟨Z985,Z5824,Z985,Z985⟩,⟨(R (R Z1788 u36 36) u39 39),(R Z7010 u104 104),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,(R u52 (R u44 Z3069 44) 52),(R (R Z4784 u8 8) u72 72)⟩⟩,⟨⟨⟨Z182,(R Z5014 u36 36),Z182,Z182⟩,⟨Z1210,(R Z6316 u99 99),Z1210,Z1210⟩,⟨Z2395,(R Z7458 u99 99),Z2395,Z2395⟩,Z3313⟩,⟨⟨(R Z643 u5 5),Z5335,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1423 91),(R Z6704 u119 119),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u52 Z2654 52),(R Z7685 u119 119),(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3574⟩,⟨⟨Z804,Z5633,Z804,Z804⟩,⟨(R u91 Z1584 91),Z6871,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R (R Z2908 u104 104) u116 116) u119 119),Z3825⟩,⟨⟨Z1027,Z5863,Z1027,Z1027⟩,⟨(R u121 Z2106 121),(R Z7299 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z3144 121),(R (R Z4827 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4872 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 Z1099 21),(R Z6010 u111 111),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u44 Z2226 44),(R Z7345 u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3198⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z5051,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1254,Z6378,Z1254,Z1254⟩,⟨Z2449,(R Z7507 u111 111),Z2449,Z2449⟩,Z3375⟩,⟨⟨(R u10 Z683 10),Z5405,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1500,(R Z6774 u111 111),Z1500,Z1500⟩,⟨(R Z2778 u38 38),(R (R Z7773 u99 99) u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3663⟩,⟨⟨Z883,Z5737,Z883,Z883⟩,⟨Z1631,(R Z6941 u111 111),Z1631,Z1631⟩,(R u121 Z2945 121),(R (R Z4023 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R Z4901 u8 8) u72 72),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1115,(R Z6070 u104 104),Z1115,Z1115⟩,⟨(R u37 Z2285 37),Z7385,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R (R Z3262 u111 111) u119 119)⟩,⟨⟨(R u91 Z541 91),Z5134,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1351,(R Z6504 u104 104),Z1351,Z1351⟩,⟨(R u121 Z2529 121),(R Z7545 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3463⟩,⟨⟨Z712,Z5477,Z712,Z712⟩,⟨Z1518,(R Z6798 u104 104),Z1518,Z1518⟩,⟨Z2824,(R (R (R Z7810 u104 104) u111 111) u119 119),Z2824,Z2824⟩,Z3742⟩,⟨⟨Z930,(R Z5779 u36 36),Z930,Z930⟩,⟨Z1658,(R Z6983 u99 99),Z1658,Z1658⟩,(R u121 Z2982 121),(R (R (R Z4741 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4949,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u21 Z1150 21),Z6250,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨Z2371,Z7428,Z2371,Z2371⟩,Z3281⟩,⟨⟨Z608,Z5188,Z608,Z608⟩,⟨(R u91 Z1388 91),(R (R Z6612 u104 104) u111 111),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u52 Z2600 52),(R Z7659 u99 99),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3522⟩,⟨⟨(R u71 Z758 71),Z5583,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1549,(R (R Z6848 u99 99) u104 104),Z1549,Z1549⟩,(R u52 Z2870 52),Z3799⟩,⟨⟨Z1001,Z5833,Z1001,Z1001⟩,⟨(R u37 Z1885 37),(R Z7015 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R (R Z3102 u108 108) u116 116),(R (R Z4788 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z5018 u36 36),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1224 u8 8),(R Z6320 u104 104),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2404 u39 39),(R (R Z7463 u104 104) u111 111),(R Z2404 u39 39),(R Z2404 u39 39)⟩,Z3319⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5364,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1427 91),Z6717,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u52 Z2662 52),(R (R Z7700 u99 99) u111 111),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3593⟩,⟨⟨Z815,Z5645,Z815,Z815⟩,⟨(R u91 Z1591 91),(R (R Z6876 u111 111) u119 119),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u57 Z2929 57),Z3840⟩,⟨⟨(R Z1037 u116 116),(R Z5946 u119 119),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u10 Z2124 10),Z7308,(R u10 Z2124 10),(R u10 Z2124 10)⟩,Z3172,(R (R Z4838 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4879 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1103 21),(R Z6023 u119 119),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u44 Z2233 44),(R Z7351 u119 119),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3204⟩,⟨⟨(R u65 Z447 65),Z5084,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6394 u119 119),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2453 44),(R Z7514 u104 104),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3412⟩,⟨⟨Z687,Z5431,Z687,Z687⟩,⟨Z1505,Z6779,Z1505,Z1505⟩,⟨Z2794,(R Z7784 u99 99),Z2794,Z2794⟩,Z3670⟩,⟨⟨Z904,Z5749,Z904,Z904⟩,⟨Z1643,(R Z6950 u99 99),Z1643,Z1643⟩,(R u57 Z2952 57),(R Z4515 u36 36)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4908,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1135,(R Z6081 u111 111),Z1135,Z1135⟩,⟨(R u37 Z2294 37),(R Z7391 u111 111),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3266⟩,⟨⟨(R u91 Z550 91),Z5143,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1358 u74 74),(R (R Z6570 u99 99) u104 104),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u52 Z2552 52),(R (R Z7559 u111 111) u119 119),(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3472⟩,⟨⟨(R Z720 u74 74),Z5490,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1526,(R Z6804 u119 119),Z1526,Z1526⟩,⟨(R Z2832 u39 39),(R (R Z7817 u104 104) u119 119),(R Z2832 u39 39),(R Z2832 u39 39)⟩,Z3747⟩,⟨⟨Z934,Z5792,Z934,Z934⟩,⟨(R u98 Z1752 98),Z6989,(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R u57 (R u27 Z3014 27) 57),(R (R Z4747 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4958,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1173 u7 7),(R Z6263 u104 104),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R (R Z2379 u102 102) u109 109),(R Z7435 u99 99),(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,Z3300⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z5192,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1392 91),(R (R Z6624 u104 104) u119 119),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2642 u116 116) u119 119),(R (R Z7665 u104 104) u119 119),(R (R Z2642 u116 116) u119 119),(R (R Z2642 u116 116) u119 119)⟩,Z3545⟩,⟨⟨Z777,Z5600,Z777,Z777⟩,⟨(R u27 Z1554 27),(R (R Z6854 u99 99) u119 119),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2874,Z3814⟩,⟨⟨(R u52 Z1005 52),Z5848,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),(R Z7028 u111 111),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39)⟩,(R u57 Z3111 57),(R (R Z4796 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,Z5026,Z247,Z247⟩,⟨Z1229,(R Z6331 u111 111),Z1229,Z1229⟩,⟨(R u44 Z2436 44),(R Z7474 u111 111),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3326⟩,⟨⟨Z671,Z5370,Z671,Z671⟩,⟨Z1447,(R Z6723 u104 104),Z1447,Z1447⟩,⟨(R u52 (R Z2672 u36 36) 52),(R Z7706 u104 104),(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩,Z3602⟩,⟨⟨(R Z825 u72 72),(R Z5712 u36 36),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1606,Z6917,Z1606,Z1606⟩,(R u121 Z2933 121),Z3866⟩,⟨⟨(R Z1041 u116 116),Z5966,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u98 Z2148 98),Z7314,(R u98 Z2148 98),(R u98 Z2148 98)⟩,Z3176,(R (R Z4850 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4857 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z5994 u99 99),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u44 Z2175 44),(R Z7334 u99 99),(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3182⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z5035,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1238,Z6358,Z1238,Z1238⟩,⟨(R u44 Z2441 44),(R (R Z7481 u111 111) u119 119),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3352⟩,⟨⟨(R u10 Z676 10),Z5391,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1470,Z6764,Z1470,Z1470⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7720,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3642⟩,⟨⟨Z830,Z5728,Z830,Z830⟩,⟨Z1621,Z6926,Z1621,Z1621⟩,(R u121 Z2938 121),Z3879⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z4887 u8 8) u72 72),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1108,Z6054,Z1108,Z1108⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z7368 u99 99) u119 119),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,Z3219⟩,⟨⟨(R u10 Z480 10),Z5100,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1307,(R Z6462 u104 104),Z1307,Z1307⟩,⟨(R (R (R Z2483 u104 104) u108 108) u111 111),(R (R Z7534 u99 99) u111 111),(R (R (R Z2483 u104 104) u108 108) u111 111),(R (R (R Z2483 u104 104) u108 108) u111 111)⟩,Z3420⟩,⟨⟨Z699,Z5450,Z699,Z699⟩,⟨Z1511,Z6787,Z1511,Z1511⟩,⟨(R (R Z2804 u102 102) u117 117),(R Z7795 u99 99),(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,Z3694⟩,⟨⟨Z913,(R Z5764 u36 36),Z913,Z913⟩,⟨Z1649,(R Z6957 u119 119),Z1649,Z1649⟩,(R u121 Z2975 121),(R (R Z4734 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4916,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1140,(R Z6094 u119 119),Z1140,Z1140⟩,⟨(R Z2350 u38 38),(R Z7403 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3272⟩,⟨⟨Z565,Z5171,Z565,Z565⟩,⟨(R u91 Z1380 91),(R Z6589 u99 99),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u98 Z2577 98),Z7640,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3491⟩,⟨⟨Z727,Z5503,Z727,Z727⟩,⟨Z1537,(R Z6827 u119 119),Z1537,Z1537⟩,⟨Z2863,(R (R Z7846 u111 111) u119 119),Z2863,Z2863⟩,Z3754⟩,⟨⟨(R u91 Z971 91),Z5819,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z7006 u99 99),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,(R u121 (R u91 Z3041 91) 121),(R (R Z4763 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,Z5004,Z175,Z175⟩,⟨Z1205,Z6302,Z1205,Z1205⟩,⟨Z2389,(R (R Z7453 u99 99) u104 104),Z2389,Z2389⟩,Z3310⟩,⟨⟨(R Z639 u5 5),Z5319,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1404 27),(R (R Z6682 u111 111) u119 119),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u52 Z2649 52),(R Z7679 u111 111),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3566⟩,⟨⟨(R Z801 u8 8),Z5627,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1571 27),(R (R Z6861 u104 104) u119 119),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2879,Z3821⟩,⟨⟨Z1018,Z5853,Z1018,Z1018⟩,⟨Z2086,Z7293,Z2086,Z2086⟩,(R u57 Z3124 57),(R (R Z4812 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 Z1096 21),(R Z5999 u104 104),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R Z2220 u99 99) u108 108),Z7340,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,Z3192⟩,⟨⟨(R u103 (R u71 Z346 71) 103),Z5041,(R u103 (R u71 Z346 71) 103),(R u103 (R u71 Z346 71) 103)⟩,⟨(R Z1251 u72 72),(R Z6370 u104 104),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2445,(R Z7503 u99 99),Z2445,Z2445⟩,Z3359⟩,⟨⟨Z680,Z5399,Z680,Z680⟩,⟨(R Z1495 u85 85),(R Z6770 u99 99),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2774 u38 38),(R Z7732 u119 119),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3649⟩,⟨⟨(R u65 Z859 65),Z5734,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1628,Z6934,Z1628,Z1628⟩,(R u121 Z2942 121),(R (R Z3987 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4898 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1112,(R Z6067 u99 99),Z1112,Z1112⟩,⟨(R u37 Z2278 37),(R (R Z7375 u104 104) u119 119),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R (R Z3258 u111 111) u119 119)⟩,⟨⟨(R u10 Z484 10),Z5123,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u10 Z1327 10),(R Z6498 u99 99),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2511,(R (R Z7541 u104 104) u111 111),Z2511,Z2511⟩,Z3446⟩,⟨⟨Z706,Z5463,Z706,Z706⟩,⟨Z1515,Z6794,Z1515,Z1515⟩,⟨Z2813,(R (R Z7806 u104 104) u119 119),Z2813,Z2813⟩,Z3729⟩,⟨⟨Z924,(R Z5774 u36 36),Z924,Z924⟩,⟨Z1654,(R Z6977 u111 111),Z1654,Z1654⟩,(R u121 Z2979 121),(R (R Z4738 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4942 u36 36),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1144 u85 85),Z6234,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R Z2355 u38 38),(R Z7409 u119 119),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3277⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z5181,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1384 91),(R (R Z6596 u99 99) u119 119),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u98 Z2587 98),(R (R Z7655 u99 99) u111 111),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3517⟩,⟨⟨(R u71 Z752 71),Z5508,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1546,(R Z6834 u111 111),Z1546,Z1546⟩,Z2867,Z3765⟩,⟨⟨Z989,Z5828,Z989,Z989⟩,⟨(R (R (R (R Z1869 u99 99) u104 104) u108 108) u116 116),(R (R Z7011 u104 104) u111 111),(R (R (R (R Z1869 u99 99) u104 104) u108 108) u116 116),(R (R (R (R Z1869 u99 99) u104 104) u108 108) u116 116)⟩,(R (R Z3099 u108 108) u116 116),(R (R Z4785 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,(R Z5015 u36 36),Z187,Z187⟩,⟨Z1214,(R Z6317 u104 104),Z1214,Z1214⟩,⟨Z2398,(R (R Z7459 u99 99) u119 119),Z2398,Z2398⟩,Z3314⟩,⟨⟨Z645,Z5337,Z645,Z645⟩,⟨(R u91 Z1424 91),(R Z6710 u119 119),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u52 Z2656 52),(R Z7687 u119 119),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3575⟩,⟨⟨Z807,Z5635,Z807,Z807⟩,⟨(R u91 Z1585 91),(R Z6872 u119 119),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R (R Z2909 u104 104) u119 119),Z3833⟩,⟨⟨Z1029,Z5869,Z1029,Z1029⟩,⟨(R (R Z2112 u97 97) u109 109),(R Z7302 u111 111),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,(R (R Z3155 u109 109) u117 117),(R (R Z4831 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4873 u8 8) u72 72),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 Z1100 21),Z6018,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u44 Z2227 44),Z7347,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3199⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z5075,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6382 u111 111),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2450,Z7509,Z2450,Z2450⟩,Z3376⟩,⟨⟨(R u10 Z684 10),Z5408,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1501,Z6776,Z1501,Z1501⟩,⟨(R Z2779 u38 38),(R (R (R Z7774 u99 99) u104 104) u119 119),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3665⟩,⟨⟨Z892,Z5743,Z892,Z892⟩,⟨Z1632,(R Z6944 u119 119),Z1632,Z1632⟩,(R u57 Z2947 57),(R (R Z4035 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4902 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1132,(R Z6071 u104 104),Z1132,Z1132⟩,⟨(R u37 Z2287 37),(R Z7386 u119 119),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R (R Z3263 u111 111) u119 119)⟩,⟨⟨(R u91 Z544 91),(R Z5138 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1354 u74 74),Z6511,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2541,(R Z7552 u111 111),Z2541,Z2541⟩,Z3469⟩,⟨⟨Z713,Z5483,Z713,Z713⟩,⟨Z1519,Z6800,Z1519,Z1519⟩,⟨(R Z2827 u39 39),(R (R Z7811 u104 104) u111 111),(R Z2827 u39 39),(R Z2827 u39 39)⟩,Z3743⟩,⟨⟨Z931,(R Z5780 u36 36),Z931,Z931⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6984 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2999,(R (R Z4742 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4951,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u21 Z1152 21),(R Z6258 u99 99),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2374,(R Z7429 u111 111),Z2374,Z2374⟩,Z3282⟩,⟨⟨(R Z612 u74 74),Z5189,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1389 91),(R Z6618 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u52 Z2604 52),(R Z7661 u104 104),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3524⟩,⟨⟨(R u71 Z761 71),Z5587,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1550,(R Z6850 u99 99),Z1550,Z1550⟩,(R u52 Z2871 52),Z3810⟩,⟨⟨(R u52 Z1002 52),Z5834,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R Z7022 u111 111),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,(R (R Z3103 u108 108) u116 116),(R (R Z4791 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,Z5021,Z191,Z191⟩,⟨(R Z1225 u8 8),Z6326,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2406 u39 39),(R Z7465 u104 104),(R Z2406 u39 39),(R Z2406 u39 39)⟩,Z3321⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5365,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u91 Z1428 91),Z6719,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u52 Z2665 52),(R Z7702 u99 99),(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3596⟩,⟨⟨Z819,Z5655,Z819,Z819⟩,⟨(R u91 Z1592 91),(R Z6877 u111 111),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2930 121),Z3841⟩,⟨⟨(R Z1038 u116 116),Z5953,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z7309,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,Z3173,(R (R Z4842 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4880 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1104 21),Z6038,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u44 Z2235 44),(R (R Z7362 u99 99) u104 104),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3208⟩,⟨⟨(R u65 Z450 65),Z5089,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6396 u119 119),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2454 44),Z7516,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3413⟩,⟨⟨(R u10 Z688 10),Z5432,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1506,Z6781,Z1506,Z1506⟩,⟨Z2797,(R (R Z7785 u99 99) u119 119),Z2797,Z2797⟩,Z3689⟩,⟨⟨Z905,Z5750,Z905,Z905⟩,⟨Z1644,(R Z6951 u104 104),Z1644,Z1644⟩,(R u57 Z2953 57),(R Z4563 u36 36)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4911 u36 36),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1136,(R Z6082 u111 111),Z1136,Z1136⟩,⟨(R u37 Z2296 37),(R Z7395 u119 119),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3268⟩,⟨⟨(R u91 Z554 91),(R Z5152 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1363 27),(R (R Z6572 u99 99) u104 104),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u52 Z2554 52),(R Z7564 u119 119),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3473⟩,⟨⟨(R Z722 u74 74),Z5491,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1528,(R Z6820 u99 99),Z1528,Z1528⟩,⟨Z2859,(R Z7834 u111 111),Z2859,Z2859⟩,Z3749⟩,⟨⟨Z935,Z5793,Z935,Z935⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R Z6990 u119 119),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,(R u57 (R u27 Z3015 27) 57),(R (R Z4748 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4962,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u71 Z1180 71),(R Z6276 u111 111),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R (R Z2380 u102 102) u109 109),(R Z7436 u104 104),(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,Z3303⟩,⟨⟨(R Z616 u108 108),Z5243,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1393 91),(R Z6626 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2644 u99 99) u116 116),(R Z7666 u104 104),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3546⟩,⟨⟨Z783,Z5601,Z783,Z783⟩,⟨(R u27 Z1558 27),(R Z6855 u99 99),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2875,Z3816⟩,⟨⟨(R u52 Z1007 52),Z5849,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R Z7029 u111 111) u119 119),(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,(R u57 Z3112 57),(R (R Z4800 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z5029,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1231,Z6338,Z1231,Z1231⟩,⟨Z2437,Z7476,Z2437,Z2437⟩,Z3327⟩,⟨⟨(R u10 Z672 10),(R Z5376 u36 36),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u21 Z1455 21),Z6725,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u52 (R Z2673 u36 36) 52),(R (R Z7707 u104 104) u111 111),(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩,Z3613⟩,⟨⟨Z826,Z5717,Z826,Z826⟩,⟨Z1609,Z6920,Z1609,Z1609⟩,(R u121 Z2934 121),Z3868⟩,⟨⟨(R u21 Z1043 21),Z5970,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u98 Z2160 98),(R Z7315 u111 111),(R u98 Z2160 98),(R u98 Z2160 98)⟩,Z3178,(R (R Z4851 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4858 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z5996 u99 99),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z2188,(R Z7335 u104 104),Z2188,Z2188⟩,Z3183⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z5037,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1240,(R Z6366 u99 99),Z1240,Z1240⟩,⟨(R u44 Z2442 44),(R Z7482 u111 111),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3353⟩,⟨⟨(R u10 Z677 10),Z5393,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1476,Z6765,Z1476,Z1476⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z7721 u119 119),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3644⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5729,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1622,(R Z6927 u111 111),Z1622,Z1622⟩,(R u121 Z2939 121),Z3880⟩⟩,⟨⟨⟨Z35,(R (R Z4888 u8 8) u72 72),Z35,Z35⟩,⟨Z1109,Z6058,Z1109,Z1109⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z7371 u104 104),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3225⟩,⟨⟨(R u10 Z481 10),(R Z5117 u36 36),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u10 Z1319 10),Z6470,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R (R Z2485 u104 104) u111 111),(R Z7536 u99 99),(R (R Z2485 u104 104) u111 111),(R (R Z2485 u104 104) u111 111)⟩,Z3441⟩,⟨⟨Z700,Z5452,Z700,Z700⟩,⟨Z1512,(R Z6788 u111 111),Z1512,Z1512⟩,⟨(R Z2805 u102 102),(R (R Z7796 u99 99) u119 119),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3696⟩,⟨⟨Z916,(R Z5765 u36 36),Z916,Z916⟩,⟨Z1651,(R Z6973 u99 99),Z1651,Z1651⟩,(R u121 Z2976 121),(R (R Z4735 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4917,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1141,(R Z6095 u119 119),Z1141,Z1141⟩,⟨(R Z2351 u38 38),Z7405,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3273⟩,⟨⟨(R u10 Z567 10),Z5173,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u91 Z1381 91),(R Z6590 u99 99),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u98 Z2584 98),(R Z7641 u119 119),(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3493⟩,⟨⟨Z728,Z5505,Z728,Z728⟩,⟨Z1540,(R Z6830 u99 99),Z1540,Z1540⟩,⟨(R u52 Z2864 52),(R Z7852 u119 119),(R u52 Z2864 52),(R u52 Z2864 52)⟩,Z3756⟩,⟨⟨(R u91 Z977 91),Z5820,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1786 u36 36) u39 39),(R (R Z7007 u99 99) u119 119),(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,Z3052,(R (R Z4770 u8 8) u72 72)⟩⟩,⟨⟨⟨Z177,Z5008,Z177,Z177⟩,⟨Z1206,Z6306,Z1206,Z1206⟩,⟨Z2392,(R Z7455 u99 99),Z2392,Z2392⟩,Z3311⟩,⟨⟨(R Z640 u5 5),Z5323,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1421 91),(R (R Z6684 u111 111) u119 119),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u52 Z2651 52),(R (R Z7680 u111 111) u119 119),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3570⟩,⟨⟨(R Z802 u8 8),Z5628,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1572 27),(R Z6862 u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2900,Z3823⟩,⟨⟨Z1021,Z5854,Z1021,Z1021⟩,⟨(R u121 Z2093 121),Z7295,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3132 121),(R (R Z4822 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4868 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 Z1097 21),(R Z6000 u104 104),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R (R (R Z2221 u99 99) u108 108) u111 111),(R Z7341 u119 119),(R (R (R Z2221 u99 99) u108 108) u111 111),(R (R (R Z2221 u99 99) u108 108) u111 111)⟩,Z3193⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z5043,(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨(R Z1252 u72 72),(R Z6371 u104 104),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u44 Z2446 44),(R Z7504 u104 104),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3372⟩,⟨⟨Z681,Z5403,Z681,Z681⟩,⟨(R Z1498 u85 85),(R Z6771 u104 104),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2776 u38 38),(R (R Z7770 u99 99) u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3651⟩,⟨⟨(R u65 Z866 65),Z5735,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1629,(R Z6937 u99 99),Z1629,Z1629⟩,(R u121 Z2943 121),(R (R Z3991 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R Z4899 u8 8) u72 72),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1113,(R Z6068 u99 99),Z1113,Z1113⟩,⟨(R u37 Z2281 37),(R Z7376 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R Z3259 u119 119)⟩,⟨⟨(R u10 Z485 10),Z5124,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1329,(R Z6500 u99 99),Z1329,Z1329⟩,⟨(R u121 Z2516 121),(R Z7543 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3447⟩,⟨⟨Z707,(R Z5468 u36 36),Z707,Z707⟩,⟨Z1516,Z6795,Z1516,Z1516⟩,⟨Z2815,(R Z7807 u104 104),Z2815,Z2815⟩,Z3739⟩,⟨⟨Z925,(R Z5775 u36 36),Z925,Z925⟩,⟨Z1656,Z6979,Z1656,Z1656⟩,(R u121 Z2980 121),(R (R Z4739 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4947,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1145 u85 85),Z6238,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2367,(R Z7425 u99 99),Z2367,Z2367⟩,Z3278⟩,⟨⟨(R u44 Z583 44),Z5183,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1385 91),(R Z6608 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2589 u116 116),(R Z7657 u99 99),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3519⟩,⟨⟨Z753,Z5538,Z753,Z753⟩,⟨Z1547,Z6836,Z1547,Z1547⟩,Z2868,Z3773⟩,⟨⟨Z992,Z5829,Z992,Z992⟩,⟨(R u37 Z1882 37),(R Z7013 u104 104),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R Z3100 u116 116),(R (R Z4786 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z5016 u36 36),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1216,(R Z6318 u104 104),Z1216,Z1216⟩,⟨Z2401,(R Z7460 u99 99),Z2401,Z2401⟩,Z3316⟩,⟨⟨Z647,Z5346,Z647,Z647⟩,⟨(R u91 Z1425 91),Z6715,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u52 Z2658 52),(R (R Z7697 u99 99) u104 104),(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3579⟩,⟨⟨Z809,Z5636,Z809,Z809⟩,⟨(R u91 Z1586 91),Z6873,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R (R (R Z2910 u104 104) u116 116) u119 119),Z3835⟩,⟨⟨Z1032,Z5870,Z1032,Z1032⟩,⟨Z2117,Z7304,Z2117,Z2117⟩,Z3158,(R (R Z4834 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4876 u8 8) u72 72),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1101 21),(R Z6021 u119 119),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u44 Z2229 44),(R Z7348 u111 111),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3200⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z5078 u36 36),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6384 u111 111),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2451,(R Z7510 u119 119),Z2451,Z2451⟩,Z3378⟩,⟨⟨Z685,Z5409,Z685,Z685⟩,⟨Z1502,(R Z6777 u119 119),Z1502,Z1502⟩,⟨Z2790,(R (R Z7775 u99 99) u104 104),Z2790,Z2790⟩,Z3666⟩,⟨⟨Z894,Z5747,Z894,Z894⟩,⟨Z1636,Z6945,Z1636,Z1636⟩,(R u57 Z2950 57),(R (R Z4047 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4903 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1133,(R Z6072 u104 104),Z1133,Z1133⟩,⟨(R u37 Z2290 37),(R Z7389 u111 111),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3264⟩,⟨⟨(R u91 Z546 91),Z5139,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1356 u74 74),Z6522,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u52 Z2542 52),Z7554,(R u52 Z2542 52),(R u52 Z2542 52)⟩,Z3470⟩,⟨⟨Z717,Z5484,Z717,Z717⟩,⟨Z1520,(R Z6801 u111 111),Z1520,Z1520⟩,⟨(R Z2829 u39 39),(R (R Z7815 u104 104) u119 119),(R Z2829 u39 39),(R Z2829 u39 39)⟩,Z3745⟩,⟨⟨Z932,(R Z5783 u36 36),Z932,Z932⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6986,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u57 (R u27 Z3003 27) 57),(R (R Z4743 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z4953,Z141,Z141⟩,⟨(R u21 Z1161 21),(R Z6260 u99 99),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R (R Z2376 u102 102) u109 109),Z7431,(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,Z3283⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z5190,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1390 91),(R Z6620 u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2606,(R (R Z7662 u104 104) u111 111),Z2606,Z2606⟩,Z3525⟩,⟨⟨(R u71 Z764 71),Z5594,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1551,(R (R Z6851 u99 99) u111 111),Z1551,Z1551⟩,(R u52 Z2872 52),Z3811⟩,⟨⟨Z1003,Z5844,Z1003,Z1003⟩,⟨(R (R (R Z2032 u36 36) u38 38) u39 39),Z7024,(R (R (R Z2032 u36 36) u38 38) u39 39),(R (R (R Z2032 u36 36) u38 38) u39 39)⟩,(R u57 Z3106 57),(R (R Z4794 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5022,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1227 u8 8),(R Z6329 u111 111),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2407 u39 39),(R (R Z7466 u104 104) u119 119),(R Z2407 u39 39),(R Z2407 u39 39)⟩,Z3323⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5367,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1429 91),Z6720,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u52 (R Z2668 u36 36) 52),(R (R Z7703 u99 99) u119 119),(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩,Z3598⟩,⟨⟨Z822,Z5661,Z822,Z822⟩,⟨(R u91 Z1597 91),(R Z6881 u119 119),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2931 121),Z3854⟩,⟨⟨(R Z1039 u116 116),Z5954,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u44 (R u10 Z2133 10) 44),(R Z7311 u99 99),(R u44 (R u10 Z2133 10) 44),(R u44 (R u10 Z2133 10) 44)⟩,Z3174,(R (R Z4845 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4884 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1105 21),Z6040,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u44 Z2236 44),(R Z7364 u99 99),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3209⟩,⟨⟨(R Z455 u74 74),Z5091,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6398,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2455,(R Z7520 u119 119),Z2455,Z2455⟩,Z3415⟩,⟨⟨(R u10 Z689 10),Z5439,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1507,Z6782,Z1507,Z1507⟩,⟨(R (R Z2800 u102 102) u117 117),(R (R Z7788 u99 99) u111 111),(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩,Z3690⟩,⟨⟨Z906,Z5751,Z906,Z906⟩,⟨Z1646,Z6953,Z1646,Z1646⟩,(R u57 Z2956 57),(R Z4575 u36 36)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4912,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1137,(R Z6084 u111 111),Z1137,Z1137⟩,⟨Z2299,Z7399,Z2299,Z2299⟩,Z3269⟩,⟨⟨(R u91 Z555 91),(R Z5153 u36 36),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1377 27),(R Z6580 u99 99),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2559,(R Z7634 u99 99),Z2559,Z2559⟩,Z3475⟩,⟨⟨(R Z723 u74 74),Z5493,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1532,(R Z6821 u104 104),Z1532,Z1532⟩,⟨(R u52 Z2860 52),(R (R Z7835 u111 111) u119 119),(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3750⟩,⟨⟨(R u27 Z941 27),Z5798,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R Z7001 u99 99) u104 104),(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,(R u121 (R u91 Z3029 91) 121),(R (R Z4749 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4981 u36 36),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u71 Z1182 71),Z6282,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R Z2381 u102 102),(R Z7439 u111 111),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3304⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z5309,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u27 Z1395 27),(R Z6668 u119 119),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R (R Z2645 u99 99) u116 116) u119 119),(R Z7673 u111 111),(R (R (R Z2645 u99 99) u116 116) u119 119),(R (R (R Z2645 u99 99) u116 116) u119 119)⟩,Z3547⟩,⟨⟨Z789,Z5603,Z789,Z789⟩,⟨(R u27 Z1560 27),(R Z6857 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u52 Z2876 52),Z3817⟩,⟨⟨(R u52 Z1008 52),Z5850,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u39 39),(R Z7030 u111 111),(R (R (R Z2036 u8 8) u36 36) u39 39),(R (R (R Z2036 u8 8) u36 36) u39 39)⟩,(R u57 Z3116 57),(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z5032,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1232,(R Z6342 u119 119),Z1232,Z1232⟩,⟨Z2438,(R Z7477 u119 119),Z2438,Z2438⟩,Z3339⟩,⟨⟨Z673,(R Z5377 u36 36),Z673,Z673⟩,⟨(R u21 Z1456 21),(R Z6726 u111 111),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u37 Z2703 37),(R Z7709 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3614⟩,⟨⟨(R Z827 u72 72),Z5721,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1614,Z6921,Z1614,Z1614⟩,(R u121 Z2935 121),Z3873⟩,⟨⟨(R u21 Z1057 21),Z5974,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R (R Z2166 u74 74) u108 108),Z7317,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,Z3179,(R (R Z4852 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z5997 u104 104),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R (R Z2217 u99 99) u108 108) u111 111),Z7337,(R (R (R Z2217 u99 99) u108 108) u111 111),(R (R (R Z2217 u99 99) u108 108) u111 111)⟩,Z3184⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5038,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1242,(R Z6368 u99 99),Z1242,Z1242⟩,⟨Z2443,(R Z7486 u119 119),Z2443,Z2443⟩,Z3355⟩,⟨⟨(R u10 Z678 10),Z5394,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1483,Z6767,Z1483,Z1483⟩,⟨Z2753,(R (R Z7725 u111 111) u119 119),Z2753,Z2753⟩,Z3645⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5730,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1623,(R Z6930 u119 119),Z1623,Z1623⟩,(R u121 Z2940 121),Z3881⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4894 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1110,(R Z6065 u99 99),Z1110,Z1110⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z7372 u104 104) u111 111),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,Z3233⟩,⟨⟨(R u10 Z482 10),Z5119,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u10 Z1321 10),(R Z6474 u111 111),(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R (R (R Z2486 u104 104) u108 108) u111 111),(R (R Z7537 u99 99) u119 119),(R (R (R Z2486 u104 104) u108 108) u111 111),(R (R (R Z2486 u104 104) u108 108) u111 111)⟩,Z3443⟩,⟨⟨Z701,Z5461,Z701,Z701⟩,⟨Z1513,Z6790,Z1513,Z1513⟩,⟨Z2807,(R (R Z7803 u104 104) u111 111),Z2807,Z2807⟩,Z3701⟩,⟨⟨Z920,(R Z5770 u36 36),Z920,Z920⟩,⟨Z1652,(R Z6974 u104 104),Z1652,Z1652⟩,(R u121 Z2977 121),(R (R Z4736 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4938,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1142 u85 85),(R Z6096 u119 119),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z2353 u38 38),(R Z7406 u111 111),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3274⟩,⟨⟨(R u10 Z576 10),Z5176,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1382 91),(R Z6591 u99 99),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2585,(R (R Z7652 u99 99) u104 104),Z2585,Z2585⟩,Z3495⟩,⟨⟨(R Z750 u7 7),Z5506,(R Z750 u7 7),(R Z750 u7 7)⟩,⟨Z1541,(R Z6831 u104 104),Z1541,Z1541⟩,(R u52 Z2865 52),Z3757⟩,⟨⟨(R u91 Z980 91),Z5823,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1787 u36 36) u39 39),(R Z7008 u99 99),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,(R u52 (R u44 Z3066 44) 52),(R (R Z4780 u8 8) u72 72)⟩⟩,⟨⟨⟨Z181,(R Z5013 u36 36),Z181,Z181⟩,⟨Z1208,(R Z6314 u99 99),Z1208,Z1208⟩,⟨Z2394,(R (R Z7456 u99 99) u111 111),Z2394,Z2394⟩,Z3312⟩,⟨⟨(R Z642 u5 5),Z5334,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1422 91),(R Z6702 u119 119),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u52 Z2652 52),(R Z7681 u111 111),(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3572⟩,⟨⟨(R Z803 u8 8),Z5631,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1580 91),(R Z6869 u111 111),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R (R (R Z2906 u104 104) u116 116) u119 119),Z3824⟩,⟨⟨Z1026,Z5857,Z1026,Z1026⟩,⟨(R u121 Z2100 121),(R Z7298 u99 99),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z3138 121),(R (R Z4826 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4869 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1098 21),Z6006,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u44 Z2224 44),(R Z7344 u99 99),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3196⟩,⟨⟨Z406,Z5047,Z406,Z406⟩,⟨(R Z1253 u72 72),(R Z6372 u104 104),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u44 Z2448 44),Z7506,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3373⟩,⟨⟨(R u10 Z682 10),Z5404,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R Z1499 u85 85),Z6773,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2777 u38 38),(R (R (R Z7771 u99 99) u104 104) u111 111),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3661⟩,⟨⟨(R Z878 u85 85),Z5736,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1630,(R Z6938 u104 104),Z1630,Z1630⟩,(R u121 Z2944 121),(R (R Z3999 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4900 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,(R Z6069 u104 104),Z1114,Z1114⟩,⟨(R u37 Z2284 37),(R Z7383 u111 111),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u27 Z518 27),Z5132,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1344,(R Z6502 u104 104),Z1344,Z1344⟩,⟨(R u121 Z2523 121),(R (R Z7544 u104 104) u119 119),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3449⟩,⟨⟨Z711,(R Z5469 u36 36),Z711,Z711⟩,⟨Z1517,(R Z6797 u99 99),Z1517,Z1517⟩,⟨Z2817,(R (R Z7809 u104 104) u111 111),Z2817,Z2817⟩,Z3741⟩,⟨⟨Z927,(R Z5776 u36 36),Z927,Z927⟩,⟨Z1657,(R Z6980 u119 119),Z1657,Z1657⟩,(R u121 Z2981 121),(R (R Z4740 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4948,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1148,Z6246,Z1148,Z1148⟩,⟨Z2368,(R Z7426 u104 104),Z2368,Z2368⟩,Z3279⟩,⟨⟨Z596,Z5187,Z596,Z596⟩,⟨(R u91 Z1387 91),(R (R Z6610 u104 104) u111 111),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u52 Z2597 52),(R (R Z7658 u99 99) u119 119),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3521⟩,⟨⟨(R u71 Z755 71),(R Z5546 u36 36),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1548,(R Z6837 u119 119),Z1548,Z1548⟩,Z2869,Z3795⟩,⟨⟨(R u52 Z993 52),Z5832,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R u37 Z1883 37),(R (R Z7014 u104 104) u119 119),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R Z3101 u108 108),(R (R Z4787 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5017 u36 36),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1219,(R Z6319 u104 104),Z1219,Z1219⟩,⟨(R Z2403 u39 39),(R Z7462 u104 104),(R Z2403 u39 39),(R Z2403 u39 39)⟩,Z3317⟩,⟨⟨(R Z665 u69 69),Z5348,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1426 91),Z6716,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u52 Z2660 52),(R Z7699 u99 99),(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3589⟩,⟨⟨Z810,Z5643,Z810,Z810⟩,⟨(R u91 Z1590 91),(R Z6875 u111 111),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u57 Z2915 57),Z3837⟩,⟨⟨Z1036,Z5871,Z1036,Z1036⟩,⟨(R u44 (R u10 Z2121 10) 44),(R Z7305 u119 119),(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,Z3166,(R (R Z4836 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4878 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1102 21),(R Z6022 u119 119),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u44 Z2230 44),Z7350,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3201⟩,⟨⟨(R u65 Z443 65),Z5083,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6390,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2452 44),(R Z7513 u99 99),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3380⟩,⟨⟨Z686,Z5412,Z686,Z686⟩,⟨Z1504,Z6778,Z1504,Z1504⟩,⟨Z2792,(R (R Z7782 u99 99) u111 111),Z2792,Z2792⟩,Z3668⟩,⟨⟨Z898,Z5748,Z898,Z898⟩,⟨Z1640,Z6947,Z1640,Z1640⟩,(R u57 Z2951 57),Z4455⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4906,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1134,Z6078,Z1134,Z1134⟩,⟨(R u37 Z2291 37),(R (R Z7390 u111 111) u119 119),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3265⟩,⟨⟨(R u91 Z548 91),Z5141,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1357 u74 74),(R Z6528 u119 119),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2548,(R Z7555 u119 119),Z2548,Z2548⟩,Z3471⟩,⟨⟨(R Z718 u74 74),Z5489,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1521,Z6803,Z1521,Z1521⟩,⟨(R Z2830 u39 39),(R Z7816 u104 104),(R Z2830 u39 39),(R Z2830 u39 39)⟩,Z3746⟩,⟨⟨Z933,Z5789,Z933,Z933⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6987 u111 111),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4744 u8 8) u72 72)⟩⟩,⟨⟨⟨Z149,(R Z4956 u36 36),Z149,Z149⟩,⟨(R u21 Z1163 21),(R Z6261 u104 104),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R (R Z2377 u102 102) u109 109),(R Z7432 u119 119),(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,Z3284⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z5191,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1391 91),(R (R Z6622 u104 104) u119 119),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R (R Z2641 u99 99) u116 116) u119 119),(R Z7664 u104 104),(R (R (R Z2641 u99 99) u116 116) u119 119),(R (R (R Z2641 u99 99) u116 116) u119 119)⟩,Z3539⟩,⟨⟨(R Z773 u111 111),Z5596,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1552,(R Z6853 u99 99),Z1552,Z1552⟩,Z2873,Z3813⟩,⟨⟨(R u52 Z1004 52),Z5847,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R Z7025 u119 119),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,(R u57 Z3110 57),(R (R Z4795 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5025,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1228,(R Z6330 u111 111),Z1228,Z1228⟩,⟨Z2435,(R Z7467 u104 104),Z2435,Z2435⟩,Z3325⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5369,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1430 91),(R Z6722 u99 99),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u52 (R Z2670 u36 36) 52),(R Z7704 u99 99),(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,Z3599⟩,⟨⟨(R Z824 u72 72),(R Z5667 u36 36),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1598 91),(R Z6883 u119 119),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2932 121),Z3861⟩,⟨⟨(R Z1040 u116 116),Z5955,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u10 Z2136 10),(R Z7312 u104 104),(R u10 Z2136 10),(R u10 Z2136 10)⟩,Z3175,(R (R Z4847 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4885 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1106,Z6042,Z1106,Z1106⟩,⟨(R u44 Z2239 44),(R (R Z7365 u99 99) u111 111),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3210⟩,⟨⟨(R u10 Z475 10),(R Z5092 u36 36),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6450,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2477,(R (R Z7531 u99 99) u104 104),Z2477,Z2477⟩,Z3417⟩,⟨⟨(R u10 Z690 10),Z5441,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1508,(R Z6784 u99 99),Z1508,Z1508⟩,⟨(R (R Z2802 u102 102) u117 117),(R (R (R Z7789 u99 99) u111 111) u119 119),(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩,Z3691⟩,⟨⟨Z908,(R Z5761 u36 36),Z908,Z908⟩,⟨Z1647,(R Z6954 u111 111),Z1647,Z1647⟩,(R u121 Z2973 121),(R Z4583 u36 36)⟩⟩,⟨⟨⟨Z88,Z4913,Z88,Z88⟩,⟨Z1138,Z6090,Z1138,Z1138⟩,⟨Z2329,Z7400,Z2329,Z2329⟩,Z3270⟩,⟨⟨(R u91 Z557 91),(R Z5154 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1378 91),(R (R Z6582 u99 99) u111 111),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u98 Z2573 98),(R Z7635 u104 104),(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3488⟩,⟨⟨Z724,Z5495,Z724,Z724⟩,⟨Z1534,Z6823,Z1534,Z1534⟩,⟨Z2861,(R Z7836 u111 111),Z2861,Z2861⟩,Z3752⟩,⟨⟨(R u27 Z947 27),Z5799,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R Z7003 u99 99),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z4750 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4983,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1196 u85 85) u119 119),(R Z6286 u119 119),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2385,Z7441,Z2385,Z2385⟩,Z3307⟩,⟨⟨Z618,Z5313,Z618,Z618⟩,⟨(R u27 Z1396 27),Z6670,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2646 u99 99) u119 119),Z7675,(R (R Z2646 u99 99) u119 119),(R (R Z2646 u99 99) u119 119)⟩,Z3550⟩,⟨⟨(R Z799 u8 8),Z5606,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1564 27),(R (R Z6858 u104 104) u111 111),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u52 Z2877 52),Z3818⟩,⟨⟨(R u52 Z1009 52),Z5851,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z7034 u119 119),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R u57 Z3117 57),(R (R Z4808 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z5033,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1234,(R Z6344 u119 119),Z1234,Z1234⟩,⟨Z2439,Z7478,Z2439,Z2439⟩,Z3341⟩,⟨⟨Z674,(R Z5378 u36 36),Z674,Z674⟩,⟨(R u21 Z1461 21),Z6728,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u37 Z2708 37),(R (R Z7710 u104 104) u119 119),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3619⟩,⟨⟨(R Z828 u72 72),Z5725,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1616,(R Z6923 u99 99),Z1616,Z1616⟩,(R u121 Z2936 121),Z3875⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z5982,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z2170,(R Z7318 u119 119),Z2170,Z2170⟩,Z3180,(R (R Z4855 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26917 ok26917)
