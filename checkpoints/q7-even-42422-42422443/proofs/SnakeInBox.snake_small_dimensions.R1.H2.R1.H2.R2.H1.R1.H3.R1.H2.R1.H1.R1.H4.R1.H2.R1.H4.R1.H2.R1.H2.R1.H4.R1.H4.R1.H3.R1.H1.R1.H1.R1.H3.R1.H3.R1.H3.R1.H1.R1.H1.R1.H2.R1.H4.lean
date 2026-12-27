import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s25898 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080956280014962716) (lf 57349) (lf 57349)) (node (lf 11142328850567662002214) (lf 9445372553860781031436) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 2007253) (lf 8658067565)) (node (node (lf 927837191354318991) (lf 136354475868280) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1564851) (lf 846754800640425998) (lf 1564851) (lf 1564851)) (lf 17181712544) (lf 3383707)) (node (node (lf 12684894365) (lf 98415820800014) (lf 12684894365) (lf 12684894365)) (node (lf 139100905971885) (lf 15838576720) (lf 139100905971885) (lf 139100905971885)) (lf 1925227) (lf 3162443)) (node (node (lf 11342766215) (lf 1071984262045827123) (lf 11342766215) (lf 11342766215)) (lf 12027736546106338197510) (lf 111830139851395718072385586) (lf 16107765771))) (node (node (node (lf 4764852231) (lf 1080962877890134056) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959783715618958) (lf 140746884644876) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 8120885273) (lf 1153060609204256956)) (node (node (lf 792721505079361672) (lf 1117024663345496150) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 8120639529) (lf 122056528871456) (lf 8120639529) (lf 8120639529)) (lf 61029942616135) (lf 3293455)) (node (node (lf 10551960982613844549654) (lf 11812134960) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 17114341567) (lf 1062946276331094064) (lf 17114341567) (lf 17114341567)) (lf 68726792478765) (lf 3293533)) (node (node (lf 89464347826477860678582280) (lf 6936615357632695353352) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 745551) (lf 8121131093) (lf 954855489643642920))) (node (node (node (lf 1188972293469052932) (lf 1008901985585709100) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 97318390276241) (lf 999876089399083020) (lf 97318390276241) (lf 97318390276241)) (lf 191321063718940) (lf 9445881521099734106334)) (node (node (lf 14429642887) (lf 846775145363636232) (lf 14429642887) (lf 14429642887)) (node (lf 12819341499) (lf 1044923081460154400) (lf 12819341499) (lf 12819341499)) (lf 9076843046387410583718) (lf 3457325)) (node (node (lf 8191210140627843072142) (lf 15570722920) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 96718788228421268288241712) (lf 1153024867290447932) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 69826438324327) (lf 3195245)) (node (node (lf 15772016813) (lf 122054918258696) (lf 15772016813) (lf 15772016813)) (lf 1695823) (lf 1040503) (lf 123158188392512))) (node (node (node (lf 9887652997285959254020) (lf 123158725558324) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1482931) (lf 8707583856803861233678) (lf 1482931) (lf 1482931)) (lf 140202833862863) (lf 141304359002337)) (node (node (lf 12550660253) (lf 1112485874379390988) (lf 12550660253) (lf 12550660253)) (node (lf 68723839311917) (lf 140749300564016) (lf 68723839311917) (lf 68723839311917)) (lf 136905372803303) (lf 3440955)) (node (node (lf 123705863905425) (lf 1112497972228702268) (lf 123705863905425) (lf 123705863905425)) (node (lf 9445602264933595545776) (lf 1062977062656868432) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 132507192107241) (lf 3219847)) (node (node (lf 12685025453) (lf 1044909887320621064) (lf 12685025453) (lf 12685025453)) (lf 16040714383) (lf 1153058410315186360) (lf 131956831551590)))) (node (node (node (node (lf 548871) (lf 1008923974744850460) (lf 548871) (lf 548871)) (node (lf 16040468655) (lf 720652911562194956) (lf 16040468655) (lf 16040468655)) (lf 5839052823) (lf 114852675792889672658419772)) (node (node (lf 97316511015053) (lf 136355549610104) (lf 97316511015053) (lf 97316511015053)) (node (lf 1564823) (lf 8781541969884674048014) (lf 1564823) (lf 1564823)) (lf 15369789603) (lf 3260681)) (node (node (lf 10805813389) (lf 10738393120) (lf 10805813389) (lf 10805813389)) (node (lf 9298023808193998979228) (lf 129757271130206) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 13355992209000642732130) (lf 3178833)) (node (node (lf 11745419399) (lf 76974940848136) (lf 11745419399) (lf 11745419399)) (lf 127007083520135) (lf 2007251) (lf 131951597060120))) (node (node (node (lf 11208302727) (lf 1080969474959999016) (lf 11208302727) (lf 11208302727)) (node (lf 35737416622121) (lf 8560081960708442816524) (lf 35737416622121) (lf 35737416622121)) (lf 1794139) (lf 70927023595583)) (node (node (lf 12080873624) (lf 138554573062268) (lf 12080873624) (lf 12080873624)) (node (lf 12416622745) (lf 792721500716531744) (lf 12416622745) (lf 12416622745)) (lf 108203214782563847118798886) (lf 3408159)) (node (node (lf 14966595743) (lf 12617441340) (lf 14966595743) (lf 14966595743)) (node (lf 17114325167) (lf 8781650074967428808752) (lf 17114325167) (lf 17114325167)) (lf 13429788191944845590572) (lf 3277151)) (node (node (lf 101716705222793) (lf 8781289765007005958152) (lf 101716705222793) (lf 101716705222793)) (lf 876635) (lf 7852564565) (lf 1116985076229275688))) (node (node (node (lf 756688309946753158) (lf 123158725492780) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 132503030800529) (lf 1152998479011381260) (lf 132503030800529) (lf 132503030800529)) (lf 1826911) (lf 9408965512754617893054)) (node (node (lf 1677910025) (lf 1044933528968298504) (lf 1677910025) (lf 1677910025)) (node (lf 1564859) (lf 8560289137286418513952) (lf 1564859) (lf 1564859)) (lf 66527500755045) (lf 3211569)) (node (node (lf 35736342749209) (lf 16577822828) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691323553) (lf 1071965570347958342) (lf 106115691323553) (lf 106115691323553)) (lf 13503516619794991923246) (lf 3342701)) (node (node (lf 102266259734690) (lf 140746616209416) (lf 102266259734690) (lf 102266259734690)) (lf 5436465167) (lf 2089207) (lf 1144019868133081152))) (node (node (node (lf 112161729937549) (lf 131956429242426) (lf 112161729937549) (lf 112161729937549)) (node (lf 11363716799950966136882) (lf 108861181181966) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 140202699612319) (lf 141304358969537)) (node (node (lf 12483543196) (lf 1112497969007476748) (lf 12483543196) (lf 12483543196)) (node (lf 95507501207548606221221916) (lf 127555966140476) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 136904835915945) (lf 3350935)) (node (node (lf 8265006124671624773784) (lf 1062958375723958342) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9445602263833815416992) (lf 9445795937305731367006) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 132507192074417) (lf 3359103)) (node (node (lf 15906349229) (lf 8707863076682223829000) (lf 15906349229) (lf 15906349229)) (lf 22549241934) (lf 8523833435) (lf 1008898685708599320)))) (node (node (node (node (lf 872488965) (lf 1080956280149180446) (lf 872488965) (lf 872488965)) (node (lf 131403519221903) (lf 96766418878476) (lf 131403519221903) (lf 131403519221903)) (lf 122609976631447) (lf 141304224719085)) (node (node (lf 88520417976457) (lf 131956429455444) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076653869361316282518) (lf 8707863079980758712334) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 15638241507) (lf 3244301)) (node (node (lf 1302559) (lf 846775146974248992) (lf 1302559) (lf 1302559)) (node (lf 4228341791) (lf 130857453863016) (lf 4228341791) (lf 4228341791)) (lf 1941739) (lf 3293521)) (node (node (lf 1384489) (lf 8190984947447971807240) (lf 1384489) (lf 1384489)) (lf 1035941177416278150) (lf 2056419) (lf 123155772473372))) (node (node (node (lf 13355835527) (lf 1008922876038512680) (lf 13355835527) (lf 13355835527)) (node (lf 1369129474381430824) (lf 7305757406889440149516) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 14967070931) (lf 115457138711701987074490430)) (node (node (lf 14228553884) (lf 1144052858850623612) (lf 14228553884) (lf 14228553884)) (node (lf 16711688377) (lf 8781442900588476366880) (lf 16711688377) (lf 16711688377)) (lf 131407277777123) (lf 3211553)) (node (node (lf 122606352326799) (lf 655411) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738356162593) (lf 8560181066288524214332) (lf 35738356162593) (lf 35738356162593)) (lf 139104127393965) (lf 3359079)) (node (node (lf 828759099802173576) (lf 720650712538939400) (lf 828759099802173576) (lf 828759099802173576)) (lf 1925325) (lf 16712114357) (lf 864785696119324716))) (node (node (node (lf 900812294652559497) (lf 131956429127724) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8855234388183685070992) (lf 9445732841830971326476) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 12913288357382577635406) (lf 70927023808577)) (node (node (lf 10805780631) (lf 1071955126732570632) (lf 10805780631) (lf 10805780631)) (node (lf 35738222026797) (lf 9445795903220870905888) (lf 35738222026797) (lf 35738222026797)) (lf 1621361843598311524) (lf 3375413)) (node (node (lf 1297071879269613592) (lf 16577839214) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 106115557105825) (lf 8781650087062056714310) (lf 106115557105825) (lf 106115557105825)) (lf 132507192058031) (lf 3482023)) (node (node (lf 128655344124066) (lf 846751502105542664) (lf 128655344124066) (lf 128655344124066)) (lf 7449862223) (lf 8658034793) (lf 131955623592020))) (node (node (node (lf 9961593105863866925062) (lf 131956429291584) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 516153) (lf 129751902421006) (lf 516153) (lf 516153)) (lf 9371954918371161129118) (lf 9482770506747171700960)) (node (node (lf 14631256222) (lf 1044933529236733964) (lf 14631256222) (lf 14631256222)) (node (lf 139101174472891) (lf 13288210502) (lf 139101174472891) (lf 139101174472891)) (lf 136904835899561) (lf 3522881)) (node (node (lf 1368227) (lf 122052099571763) (lf 1368227) (lf 1368227)) (lf 15369674957) (lf 141303419347121) (lf 3539327)) (node (node (lf 130304007577741) (lf 6493893502061884063756) (lf 130304007577741) (lf 130304007577741)) (lf 14430150867) (lf 16980599003) (lf 1135017067461705752)))) (node (node (node (node (lf 2617319431) (lf 1080958479843557416) (lf 2617319431) (lf 2617319431)) (node (lf 16040583343) (lf 122055186694156) (lf 16040583343) (lf 16040583343)) (lf 1108003719927611542) (lf 1153060609606975724)) (node (node (lf 720655664502898824) (lf 131956429471830) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4362543145) (lf 96767761055776) (lf 4362543145) (lf 4362543145)) (lf 16443613413) (lf 3162383)) (node (node (lf 52231030448159) (lf 1071955128343183392) (lf 52231030448159) (lf 52231030448159)) (node (lf 8523341855) (lf 8707755012281399296048) (lf 8523341855) (lf 8523341855)) (lf 1925347) (lf 3178845)) (node (node (lf 57728186064937) (lf 9445363544462503018504) (lf 57728186064937) (lf 57728186064937)) (lf 13490512009) (lf 1859763) (lf 810740301567524904))) (node (node (node (lf 1122313) (lf 131956429094952) (lf 1122313) (lf 1122313)) (node (lf 97318524493969) (lf 8191246158425383026700) (lf 97318524493969) (lf 97318524493969)) (lf 2056411) (lf 141304358887615)) (node (node (lf 10671562903) (lf 1112466082901360648) (lf 10671562903) (lf 10671562903)) (node (lf 1531963) (lf 891800692518862880) (lf 1531963) (lf 1531963)) (lf 128108608413863) (lf 3326241)) (node (node (lf 14966579343) (lf 14898937907) (lf 14966579343) (lf 14966579343)) (node (lf 70922862567457) (lf 999902477678149692) (lf 70922862567457) (lf 70922862567457)) (lf 9298240007368015970476) (lf 3228009)) (node (node (lf 8560118009301034123400) (lf 96766150443016) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 128657491869900) (lf 16443547861) (lf 864786795630952494))) (node (node (node (lf 24740957888517) (lf 1080981569990737966) (lf 24740957888517) (lf 24740957888517)) (node (lf 434227) (lf 87970459942926) (lf 434227) (lf 434227)) (lf 140202833862875) (lf 1729453183866961984)) (node (node (lf 12416458905) (lf 9395658764) (lf 12416458905) (lf 12416458905)) (node (lf 68723570860085) (lf 122057602613296) (lf 68723570860085) (lf 68723570860085)) (lf 132506789404901) (lf 3408183)) (node (node (lf 123705863954577) (lf 96765009854512) (lf 123705863954577) (lf 123705863954577)) (node (lf 141300197695665) (lf 1044957166320730192) (lf 141300197695665) (lf 141300197695665)) (lf 8855513644349823500462) (lf 3408249)) (node (node (lf 59926672416781) (lf 891787498379329544) (lf 59926672416781) (lf 59926672416781)) (lf 16040714439) (lf 1153058410315284712) (lf 16107962512))) (node (node (node (lf 96217938927759) (lf 1135039060378615872) (lf 96217938927759) (lf 96217938927759)) (node (lf 1564857) (lf 8191147080333092323342) (lf 1564857) (lf 1564857)) (lf 17181712606) (lf 9482770504547611443392)) (node (node (lf 4093911069) (lf 1071933685114978316) (lf 4093911069) (lf 4093911069)) (node (lf 139101174472885) (lf 130855172161606) (lf 139101174472885) (lf 139101174472885)) (lf 136904835670185) (lf 3227975)) (node (node (lf 6912548903) (lf 129754385449040) (lf 6912548903) (lf 6912548903)) (lf 15302557900) (lf 1153054011731837104) (lf 15033565251)) (node (node (lf 26941189316623) (lf 8190993956846249820172) (lf 26941189316623) (lf 26941189316623)) (lf 1744981) (lf 17114816699) (lf 131956428963864))))) (node (node (node (node (node (lf 90117) (lf 9297915703657241051164) (lf 90117) (lf 90117)) (node (lf 11879702695) (lf 87970325725196) (lf 11879702695) (lf 11879702695)) (lf 1761367) (lf 70926889492541)) (node (node (lf 927837191354310790) (lf 138553499123836) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1466535) (lf 891790796914212878) (lf 1466535) (lf 1466535)) (lf 6913040483) (lf 3178761)) (node (node (lf 1286285) (lf 1062947927880466446) (lf 1286285) (lf 1286285)) (node (lf 7084401006900703232156) (lf 15972810832) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 7449976939) (lf 3195211)) (node (node (lf 15503532199) (lf 1071986465699643500) (lf 15503532199) (lf 15503532199)) (lf 12027736550504384708614) (lf 2023669) (lf 16107765827))) (node (node (node (lf 4764917767) (lf 1080966176425066536) (lf 4764917767) (lf 4764917767)) (node (lf 1450033) (lf 7305703363693911605260) (lf 1450033) (lf 1450033)) (lf 8120868889) (lf 2089087)) (node (node (lf 14295474329) (lf 131956697989220) (lf 14295474329) (lf 14295474329)) (node (lf 8120639513) (lf 127554087092256) (lf 8120639513) (lf 8120639513)) (lf 57731273252903) (lf 3326223)) (node (node (lf 10805829783) (lf 16577331248) (lf 10805829783) (lf 10805829783)) (node (lf 12819325087) (lf 1071953475720052784) (lf 12819325087) (lf 12819325087)) (lf 1639378441399517284) (lf 3342685)) (node (node (lf 97318121824393) (lf 639585919246123016) (lf 97318121824393) (lf 97318121824393)) (lf 876623) (lf 8121131061) (lf 123156577779752))) (node (node (node (lf 92919001391241) (lf 1008905284120641580) (lf 92919001391241) (lf 92919001391241)) (node (lf 106114751766673) (lf 1044912086343876620) (lf 106114751766673) (lf 106114751766673)) (lf 191323345469468) (lf 9445881521099734106302)) (node (node (lf 963857191877664902) (lf 891811141637423112) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1548475) (lf 1062937480238071840) (lf 1548475) (lf 1548475)) (lf 9076870068535266164902) (lf 3440943)) (node (node (lf 1318945) (lf 15570231400) (lf 1318945) (lf 1318945)) (node (lf 96718788228421268288241696) (lf 999907975236288582) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 69826438324271) (lf 3244397)) (node (node (lf 12550774947) (lf 127552476479496) (lf 12550774947) (lf 12550774947)) (lf 5436465223) (lf 974951) (lf 1035933477075992640))) (node (node (node (lf 95118293082253) (lf 131956429193268) (lf 95118293082253) (lf 95118293082253)) (node (lf 1532083) (lf 8781370833098833657870) (lf 1532083) (lf 1532083)) (lf 123710025097375) (lf 141304359002305)) (node (node (lf 14698143901) (lf 846775145632071692) (lf 14698143901) (lf 14698143901)) (node (lf 68723839311901) (lf 108864268189756) (lf 68723839311901) (lf 68723839311901)) (lf 132506789404873) (lf 3522875)) (node (node (lf 123708011454609) (lf 135802974240838) (lf 123708011454609) (lf 123708011454609)) (node (lf 9445602264933595545760) (lf 1071986461069115472) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 141303419363565) (lf 3391869)) (node (node (lf 11879686285) (lf 1062924286098538504) (lf 11879686285) (lf 11879686285)) (lf 1071978770998018190) (lf 8523849851) (lf 136355549151352)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080981568782778396) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318524477583) (lf 8191075021639542636556) (lf 97318524477583) (lf 97318524477583)) (lf 52232641372183) (lf 141304224768237)) (node (node (lf 88520417992841) (lf 138554572865660) (lf 88520417992841) (lf 88520417992841)) (node (lf 1368215) (lf 999877188910710798) (lf 1368215) (lf 1368215)) (lf 15504007331) (lf 3326217)) (node (node (lf 12684894365) (lf 16577200160) (lf 12684894365) (lf 12684894365)) (node (lf 4362592303) (lf 130856782774366) (lf 4362592303) (lf 4362592303)) (lf 16040960235) (lf 3211601)) (node (node (lf 15503581351) (lf 6936606350433440595976) (lf 15503581351) (lf 15503581351)) (lf 127008023044231) (lf 2007219) (lf 810733704497758236))) (node (node (node (lf 13355786375) (lf 123158725460008) (lf 13355786375) (lf 13355786375)) (node (lf 35737416605737) (lf 8707655913298387664908) (lf 35737416605737) (lf 35737416605737)) (lf 778331) (lf 115457138711704186634747998)) (node (node (lf 14228357272) (lf 139654084690046) (lf 14228357272) (lf 14228357272)) (node (lf 16711622837) (lf 8191147090228696973344) (lf 16711622837) (lf 16711622837)) (lf 108203214755541699262988326) (lf 3440927)) (node (node (lf 88521357582479) (lf 16577429564) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114325151) (lf 8781713125362212110384) (lf 17114325151) (lf 17114325151)) (lf 1639378441399468076) (lf 3318163)) (node (node (lf 128105521225897) (lf 87970057289736) (lf 128105521225897) (lf 128105521225897)) (lf 12175328519692063621130) (lf 16980582645) (lf 1134999474738790440))) (node (node (node (lf 900803498022609030) (lf 1035937877001551916) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 132504104607889) (lf 8560289126291302236172) (lf 132504104607889) (lf 132504104607889)) (lf 69825364451415) (lf 2105473)) (node (node (lf 2214797321) (lf 1112516660436992008) (lf 2214797321) (lf 2214797321)) (node (lf 2056379) (lf 8707863089876363362336) (lf 2056379) (lf 2056379)) (lf 57731273498665) (lf 3260721)) (node (node (lf 35736342732825) (lf 15972810803) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197744817) (lf 1153030364848586822) (lf 141300197744817) (lf 141300197744817)) (lf 13503584176538449985582) (lf 3162479)) (node (node (lf 128654538801314) (lf 792708306576998408) (lf 128654538801314) (lf 128654538801314)) (lf 6375989319) (lf 2023655) (lf 15034024080))) (node (node (node (lf 112161730035853) (lf 1135030263882940474) (lf 112161730035853) (lf 112161730035853)) (node (lf 12685090997) (lf 9530114062) (lf 12685090997) (lf 12685090997)) (lf 140202699579551) (lf 141304224751809)) (node (node (lf 14631026844) (lf 98415686582284) (lf 14631026844) (lf 14631026844)) (node (lf 95509714830349899919622172) (lf 129754989428796) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 132506789388489) (lf 3375425)) (node (node (lf 8265006124671624773776) (lf 1112518863621029958) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 581699) (lf 9445804952201567518828) (lf 581699) (lf 581699)) (lf 141303419363505) (lf 3383707)) (node (node (lf 15906218125) (lf 8781650052977196253192) (lf 15906218125) (lf 15906218125)) (lf 22549241934) (lf 8523833403) (lf 1080956279746527256)))) (node (node (node (node (lf 1105927) (lf 131954818400286) (lf 1105927) (lf 1105927)) (node (lf 11745419407) (lf 103363488743436) (lf 11745419407) (lf 11745419407)) (lf 122609976533143) (lf 141304224719037)) (node (node (lf 97316510998665) (lf 1117015867118256212) (lf 97316510998665) (lf 97316510998665)) (node (lf 1515577) (lf 8781650056275731136526) (lf 1515577) (lf 1515577)) (lf 15906676963) (lf 3260685)) (node (node (lf 18144022421519) (lf 891811143248035872) (lf 18144022421519) (lf 18144022421519)) (node (lf 8523341883) (lf 130857722298476) (lf 8523341883) (lf 8523341883)) (lf 16040943843) (lf 3342673)) (node (node (lf 26940786663433) (lf 8559919828922833928200) (lf 26940786663433) (lf 26940786663433)) (lf 1035945575462789254) (lf 2056403) (lf 864777999537930270))) (node (node (node (lf 13355901063) (lf 1080980470076440616) (lf 13355901063) (lf 13355901063)) (node (lf 1369129474381414440) (lf 846753701128798220) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 16846151899) (lf 141304358985967)) (node (node (lf 2080579607) (lf 1117024664419237990) (lf 2080579607) (lf 2080579607)) (node (lf 12416524441) (lf 7305757417884556427296) (lf 12416524441) (lf 12416524441)) (lf 128108608643271) (lf 3244321)) (node (node (lf 122608365609119) (lf 1466448) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738222010401) (lf 8707755018878469062716) (lf 35738222010401) (lf 35738222010401)) (lf 9298240007368016167116) (lf 3424615)) (node (node (lf 1044936280432255142) (lf 8191075019440519381000) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 1794255) (lf 16980549861) (lf 123156846215212))) (node (node (node (lf 106507) (lf 1135030262943416364) (lf 106507) (lf 106507)) (node (lf 8855301943827497320592) (lf 8707908114877520871436) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 12913148743045081579550) (lf 70926889590849)) (node (node (lf 10268893321) (lf 1153019920025387016) (lf 10268893321) (lf 10268893321)) (node (lf 35738222026781) (lf 103365904662576) (lf 35738222026781) (lf 35738222026781)) (lf 1621353597059760168) (lf 3391797)) (node (node (lf 88521357631633) (lf 891809487940640816) (lf 88521357631633) (lf 88521357631633)) (node (lf 141300197728433) (lf 8707908146763358076998) (lf 141300197728433) (lf 141300197728433)) (lf 140203773452463) (lf 3391859)) (node (node (lf 1417261) (lf 8191201120230085984264) (lf 1417261) (lf 1417261)) (lf 6375989263) (lf 70926621024313) (lf 123159664787542))) (node (node (node (lf 9961593105864873598986) (lf 1117015865776078912) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 516135) (lf 130851414065166) (lf 516135) (lf 516135)) (lf 9371954918370892693662) (lf 9482770506747171700928)) (node (node (lf 1286173) (lf 1062947927746248716) (lf 1286173) (lf 1286173)) (node (lf 103916399665325) (lf 122059079008326) (lf 103916399665325) (lf 103916399665325)) (lf 128108474212521) (lf 3547567)) (node (node (lf 15235080355) (lf 122053777408080) (lf 15235080355) (lf 15235080355)) (lf 14228750536) (lf 141303419314353) (lf 3277185)) (node (node (lf 130304812884109) (lf 6936615359831718608908) (lf 130304812884109) (lf 130304812884109)) (lf 14698586323) (lf 16980598971) (lf 1008922874964770840)))) (node (node (node (node (lf 4764803079) (lf 9297933724652820332584) (lf 4764803079) (lf 4764803079)) (node (lf 16040452239) (lf 127552744914956) (lf 16040452239) (lf 16040452239)) (lf 1108007568553853078) (lf 1153060609606975676)) (node (node (lf 792713258540826760) (lf 1117015867252473942) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 4362543129) (lf 103364830920736) (lf 4362543129) (lf 4362543129)) (lf 1099008067021611234) (lf 3211535)) (node (node (lf 52228882882575) (lf 1153009474127421472) (lf 52228882882575) (lf 52228882882575)) (node (lf 12953575611) (lf 8781541988576371720240) (lf 12953575611) (lf 12953575611)) (lf 2056427) (lf 3195229)) (node (node (lf 57727649128457) (lf 5903597689503081414664) (lf 57727649128457) (lf 57727649128457)) (lf 128106595147913) (lf 1728691) (lf 837761899331797032))) (node (node (node (lf 1188963496369373188) (lf 1080989266169593896) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 106114751783057) (lf 8707754992490189996044) (lf 106114751783057) (lf 106114751783057)) (lf 8389353501) (lf 141304358756543)) (node (node (lf 14429659287) (lf 1112467182413004808) (lf 14429659287) (lf 14429659287)) (node (lf 1414164371881812018) (lf 8707755003485306273824) (lf 1414164371881812018) (lf 1414164371881812018)) (lf 131407143526599) (lf 3375401)) (node (node (lf 14966841503) (lf 14899634270) (lf 14966841503) (lf 14966841503)) (node (lf 35737953509409) (lf 1044938474622943292) (lf 35737953509409) (lf 35737953509409)) (lf 9298226494919463764140) (lf 3309929)) (node (node (lf 1044936280432255112) (lf 103363220307976) (lf 1044936280432255112) (lf 1044936280432255112)) (lf 1941709) (lf 16443547829) (lf 864790094165835828))) (node (node (node (lf 1206980094170578948) (lf 131956429144110) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 483379) (lf 6493974567954688507918) (lf 483379) (lf 483379)) (lf 123710025195679) (lf 1729453183732744256)) (node (node (lf 12416393353) (lf 12013633548) (lf 12416393353) (lf 12416393353)) (node (lf 68723570860061) (lf 127555160834096) (lf 68723570860061) (lf 68723570860061)) (lf 136904835916005) (lf 3424567)) (node (node (lf 106113677893785) (lf 135801497845808) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197695649) (lf 1062971565098647632) (lf 141300197695649) (lf 141300197695649)) (lf 9372026984762365821102) (lf 3449251)) (node (node (lf 59927477723149) (lf 8191246156226359771144) (lf 59927477723149) (lf 59927477723149)) (lf 13893165199) (lf 9445854497302812360888) (lf 136354475409528))) (node (node (node (lf 783713206245908614) (lf 123159665246294) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1515687) (lf 8707655914397899292686) (lf 1515687) (lf 1515687)) (lf 15101313184) (lf 9482761497348356702400)) (node (node (lf 4093878285) (lf 1153019920293822476) (lf 4093878285) (lf 4093878285)) (node (lf 106115557073053) (lf 140750776959046) (lf 106115557073053) (lf 106115557073053)) (lf 9150666052579048063144) (lf 3260743)) (node (node (lf 6912598055) (lf 135805524607056) (lf 6912598055) (lf 6912598055)) (lf 1630279) (lf 1153054011731804336) (lf 16107307075)) (node (node (lf 34637904994319) (lf 8559928838321111941132) (lf 34637904994319) (lf 34637904994319)) (lf 696403) (lf 16846250171) (lf 1117015863091724312))))) (node (node (node (node (node (lf 548869) (lf 1008911880116764700) (lf 548869) (lf 548869)) (node (lf 12819243183) (lf 6936696424625011425292) (lf 12819243183) (lf 12819243183)) (lf 5839151175) (lf 8658067517)) (node (node (lf 79724190736521) (lf 131956697792612) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466519) (lf 8191246159524894654478) (lf 1466519) (lf 1466519)) (lf 15504023779) (lf 3211529)) (node (node (lf 1548445) (lf 10737836064) (lf 1548445) (lf 1548445)) (node (lf 9298023808194401697948) (lf 17180917840) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 7315742819) (lf 3244363)) (node (node (lf 11745419427) (lf 5239505895649074839560) (lf 11745419427) (lf 11745419427)) (lf 98531217821735768159698950) (lf 2056437) (lf 16107962379))) (node (node (node (lf 9597689991) (lf 900825489865179176) (lf 9597689991) (lf 9597689991)) (node (lf 26941189365801) (lf 792710505600253964) (lf 26941189365801) (lf 26941189365801)) (lf 189124053745748) (lf 70927023824991)) (node (node (lf 14295670937) (lf 131956832206950) (lf 14295670937) (lf 14295670937)) (node (lf 12953526453) (lf 129753110380576) (lf 12953526453) (lf 12953526453)) (lf 61029808365639) (lf 3375385)) (node (node (lf 10805829775) (lf 12616958003) (lf 10805829775) (lf 10805829775)) (node (lf 17114325179) (lf 8560289146082511536176) (lf 17114325179) (lf 17114325179)) (lf 1639370194860933164) (lf 3162463)) (node (node (lf 128104984289447) (lf 8190993954647226564616) (lf 128104984289447) (lf 128104984289447)) (lf 647179) (lf 8389566565) (lf 1035920282936459304))) (node (node (node (lf 110512261177481) (lf 1008911881190506540) (lf 110512261177481) (lf 110512261177481)) (node (lf 132503030833297) (lf 1062926485121794060) (lf 132503030833297) (lf 132503030833297)) (lf 1567320846086340636) (lf 9445881521099733975230)) (node (node (lf 1253401) (lf 74772159815688) (lf 1253401) (lf 1253401)) (node (lf 16845873339) (lf 1071944679627030560) (lf 16845873339) (lf 16845873339)) (lf 9076870067985174806694) (lf 3506479)) (node (node (lf 18144022470681) (lf 16577790056) (lf 18144022470681) (lf 18144022470681)) (node (lf 96718788228421268288176160) (lf 1044943972181082182) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 69826438291503) (lf 3260781)) (node (node (lf 15772115117) (lf 129751499767816) (lf 15772115117) (lf 15772115117)) (lf 6376005711) (lf 974935) (lf 131954281414720))) (node (node (node (lf 94568470151309) (lf 1135030263480287284) (lf 94568470151309) (lf 94568470151309)) (node (lf 1466531) (lf 96766553096206) (lf 1466531) (lf 1466531)) (lf 140202833862815) (lf 141304358969585)) (node (node (lf 14698373277) (lf 891789696731340812) (lf 14698373277) (lf 14698373277)) (node (lf 33538661785629) (lf 12617121852) (lf 33538661785629) (lf 33538661785629)) (lf 132506789404841) (lf 3277117)) (node (node (lf 7084274890716363292816) (lf 999907980940656710) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 9445602264933595480224) (lf 1153051255569743952) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 132507192107185) (lf 3416479)) (node (node (lf 15906250925) (lf 1071931485487497224) (lf 15906250925) (lf 15906250925)) (lf 22549241934) (lf 8389615723) (lf 1080950782188306456)))) (node (node (node (node (lf 1335431) (lf 131956428996636) (lf 1335431) (lf 1335431)) (node (lf 105015240155279) (lf 8707583855704349605900) (lf 105015240155279) (lf 105015240155279)) (lf 103367511432038389123694614) (lf 141304224768189)) (node (node (lf 97316511015049) (lf 139654084493438) (lf 97316511015049) (lf 97316511015049)) (node (lf 2023591) (lf 1062927584633421838) (lf 2023591) (lf 2023591)) (lf 1053968771944571042) (lf 3178765)) (node (node (lf 103914654638221) (lf 792721498770374688) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362592287) (lf 140752387571806) (lf 4362592287) (lf 4362592287)) (lf 15906726115) (lf 3244369)) (node (node (lf 15503515783) (lf 7305541231908302716936) (lf 15503515783) (lf 15503515783)) (lf 1035945575865450695) (lf 2056439) (lf 837755302262030364))) (node (node (node (lf 10134610055) (lf 131954818482216) (lf 10134610055) (lf 10134610055)) (node (lf 1369121227842879528) (lf 8781442889593360089100) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 745555) (lf 115457138711704186634747966)) (node (node (lf 116560313417880) (lf 1135043460572610680) (lf 116560313417880) (lf 116560313417880)) (node (lf 12953526441) (lf 8560081971703559094304) (lf 12953526441) (lf 12953526441)) (lf 108203214782563847118569510) (lf 3490079)) (node (node (lf 122606352326807) (lf 13289021510) (lf 122606352326807) (lf 122606352326807)) (node (lf 1581121) (lf 891816085681651772) (lf 1581121) (lf 1581121)) (lf 132507057823917) (lf 3342687)) (node (node (lf 128104984289417) (lf 6936696422425988169736) (lf 128104984289417) (lf 128104984289417)) (lf 1695949) (lf 16712114405) (lf 1144006673993547816))) (node (node (node (lf 900812294115631238) (lf 131954818514988) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 7084346957107568115856) (lf 8707863078881247084556) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 69825364451359) (lf 70927023841401)) (node (node (lf 3825410057) (lf 1062947927477813256) (lf 3825410057) (lf 3825410057)) (node (lf 1548349) (lf 8781650066171335786528) (lf 1548349) (lf 1548349)) (lf 66527500754985) (lf 3309873)) (node (node (lf 1297054836638056472) (lf 15973376110) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 141300197744801) (lf 8560289158177139441734) (lf 141300197744801) (lf 141300197744801)) (lf 13503584176538181550126) (lf 3285391)) (node (node (lf 128655344124076) (lf 8707655911099364409352) (lf 128655344124076) (lf 128655344124076)) (lf 7449731143) (lf 2023639) (lf 16107765904))) (node (node (node (lf 1171471) (lf 131954818678848) (lf 1171471) (lf 1171471)) (node (lf 16443220149) (lf 122055320911886) (lf 16443220149) (lf 16443220149)) (lf 8265145767599913156766) (lf 141304224555201)) (node (node (lf 119859250970780) (lf 135799081926668) (lf 119859250970780) (lf 119859250970780)) (node (lf 106115557187765) (lf 130854501072956) (lf 106115557187765) (lf 106115557187765)) (lf 132506789388457) (lf 3440961)) (node (node (lf 8265006124671624741008) (lf 1071965570347876403) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 14295867593) (lf 141303419347177) (lf 3408255)) (node (node (lf 103915728511117) (lf 8781713103371979554824) (lf 103915728511117) (lf 103915728511117)) (lf 22549241934) (lf 17114833147) (lf 1080969473886257176)))) (node (node (node (node (lf 1006706695) (lf 131956429013022) (lf 1006706695) (lf 1006706695)) (node (lf 16040452263) (lf 108861046964236) (lf 16040452263) (lf 16040452263)) (lf 1108007568553951430) (lf 141304224653501)) (node (node (lf 97317584773261) (lf 1080990368634028116) (lf 97317584773261) (lf 97317584773261)) (node (lf 4362543157) (lf 8781713106670514438158) (lf 4362543157) (lf 4362543157)) (lf 15906709733) (lf 3293453)) (node (node (lf 34636831121423) (lf 98417028759584) (lf 34636831121423) (lf 34636831121423)) (node (lf 4228243487) (lf 140753327095916) (lf 4228243487) (lf 4228243487)) (lf 16846282987) (lf 3424599)) (node (node (lf 57727649128487) (lf 8707493781512778776584) (lf 57727649128487) (lf 57727649128487)) (lf 1035945575865442438) (lf 2056371) (lf 774711504548495400))) (node (node (node (lf 13356032135) (lf 1008923975550156840) (lf 13356032135) (lf 13356032135)) (node (lf 132503030849709) (lf 8781496932788888633356) (lf 132503030849709) (lf 132503030849709)) (lf 1827035) (lf 141304358985951)) (node (node (lf 5838675991) (lf 2023475) (lf 5838675991) (lf 5838675991)) (node (lf 16711622825) (lf 8707709967489032486944) (lf 16711622825) (lf 16711622825)) (lf 131407277777095) (lf 3277089)) (node (node (lf 10671546511) (lf 974928) (lf 10671546511) (lf 10671546511)) (node (lf 35738221944865) (lf 8781541995173441486908) (lf 35738221944865) (lf 35738221944865)) (lf 9298240007368016167084) (lf 3457383)) (node (node (lf 1044931881915957384) (lf 8707583853505326350344) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1925327) (lf 16980549845) (lf 131952939237420))) (node (node (node (lf 122891) (lf 1135039059036438572) (lf 122891) (lf 122891)) (node (lf 8855301943827497287824) (lf 8781713105571002810380) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 12913288357382577569822) (lf 1729453183866994808)) (node (node (lf 88520954929289) (lf 806222408020246540) (lf 88520954929289) (lf 88520954929289)) (node (lf 68723839311931) (lf 108863462883376) (lf 68723839311931) (lf 68723839311931)) (lf 1621361843598311464) (lf 3424565)) (node (node (lf 88521357598865) (lf 891809491229130800) (lf 88521357598865) (lf 88521357598865)) (node (lf 141300197728417) (lf 8781713137456840015942) (lf 141300197728417) (lf 141300197728417)) (lf 9372026984762366017742) (lf 3424627)) (node (node (lf 33538393350157) (lf 8560136001704948105224) (lf 33538393350157) (lf 33538393350157)) (lf 7449731087) (lf 113643749955258445950943288) (lf 131955757809750))) (node (node (node (lf 87420906365063) (lf 1135030264285593664) (lf 87420906365063) (lf 87420906365063)) (node (lf 93696104730989123072213014) (lf 7305703364793423233038) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 9371950412022486253726) (lf 9482770506747171569856)) (node (node (lf 33537319477261) (lf 1112518859728715788) (lf 33537319477261) (lf 33537319477261)) (node (lf 139100906021045) (lf 127556637229126) (lf 139100906021045) (lf 139100906021045)) (lf 136905372803273) (lf 3162439)) (node (node (lf 1859747) (lf 135804584968272) (lf 1859747) (lf 1859747)) (lf 15302492360) (lf 1153054011731837160) (lf 3309953)) (node (node (lf 1062952877965025420) (lf 7305550241306580729868) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 14698602707) (lf 17114816747) (lf 1008923974476415000)))) (node (node (node (node (lf 1543626759) (lf 1008901985317273640) (lf 1543626759) (lf 1543626759)) (node (lf 131403384938639) (lf 129751768203276) (lf 131403384938639) (lf 131403384938639)) (lf 8120885333) (lf 1153060609606910140)) (node (node (lf 792721505079378060) (lf 1080989269256601686) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 8120705081) (lf 108862389141536) (lf 8120705081) (lf 8120705081)) (lf 1892455) (lf 3244303)) (node (node (lf 52231030431759) (lf 11811577904) (lf 52231030431759) (lf 52231030431759)) (node (lf 12953575599) (lf 999895880608383024) (lf 12953575599) (lf 12953575599)) (lf 1941613) (lf 3244381)) (node (node (lf 57728185999369) (lf 78074452492296) (lf 57728185999369) (lf 57728185999369)) (lf 15638012041) (lf 9224480056518695862450) (lf 864783497096069160))) (node (node (node (lf 1188972292462395396) (lf 1135039058768003112) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 132503030849681) (lf 8781541968785162420236) (lf 132503030849681) (lf 132503030849681)) (lf 8389304349) (lf 140204578824415)) (node (node (lf 10671546503) (lf 12013600776) (lf 10671546503) (lf 10671546503)) (node (lf 11585104751533025091634) (lf 8781541979780278698016) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 131407143297191) (lf 3375405)) (node (node (lf 122606218043535) (lf 16577708126) (lf 122606218043535) (lf 122606218043535)) (node (lf 70922862469153) (lf 1062952873400860732) (lf 70922862469153) (lf 70922862469153)) (lf 9298240007367613317292) (lf 3391851)) (node (node (lf 11745468579) (lf 108860778528776) (lf 11745468579) (lf 11745468579)) (lf 1679501) (lf 16443416757) (lf 864793392700719162))) (node (node (node (lf 1206988890263601156) (lf 1008908583192444980) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 417827) (lf 6936696425724523053070) (lf 417827) (lf 417827)) (lf 140202833862871) (lf 141304359002361)) (node (node (lf 101715631349897) (lf 9396215820) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738221977645) (lf 129754184122416) (lf 35738221977645) (lf 35738221977645)) (lf 128108608659657) (lf 3473719)) (node (node (lf 123705863938193) (lf 1112518862144634928) (lf 123705863938193) (lf 123705863938193)) (node (lf 141300197630113) (lf 1071978764487606352) (lf 141300197630113) (lf 141300197630113)) (lf 9372026984762097385646) (lf 3473785)) (node (node (lf 1351139265865973805) (lf 8707754990291166740488) (lf 1351139265865973805) (lf 1351139265865973805)) (lf 16040845519) (lf 1153058410315284664) (lf 138553498665084))) (node (node (node (lf 927828394321764486) (lf 131955758268502) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1515671) (lf 8781442890692871716878) (lf 1515671) (lf 1515671)) (lf 140752589668512) (lf 3162371)) (node (node (lf 1319069) (lf 12013649934) (lf 1319069) (lf 1319069)) (node (lf 139101174472877) (lf 14898937936) (lf 139101174472877) (lf 139101174472877)) (lf 8855486620552901755048) (lf 3293511)) (node (node (lf 11342766243) (lf 130853897093200) (lf 11342766243) (lf 11342766243)) (lf 12027736550504854511682) (lf 1153054011597586608) (lf 131952669949963)) (node (node (lf 61026184060943) (lf 8707502790911056789516) (lf 61026184060943) (lf 61026184060943)) (lf 958549) (lf 16846119099) (lf 1080990364607496216))))) (node (node (node (node (node (lf 90119) (lf 9298023790048298139676) (lf 90119) (lf 90119)) (node (lf 11879702671) (lf 7305631306099873546252) (lf 11879702671) (lf 11879702671)) (lf 6376054855) (lf 8389500989)) (node (node (lf 88520417992845) (lf 131956832010342) (lf 88520417992845) (lf 88520417992845)) (node (lf 1564839) (lf 8707754993589701623822) (lf 1564839) (lf 1564839)) (lf 15772459235) (lf 3227913)) (node (node (lf 12684861581) (lf 12013797408) (lf 12684861581) (lf 12684861581)) (node (lf 9298023808194401632412) (lf 127558247841886) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 8255283307) (lf 3342667)) (node (node (lf 15503515811) (lf 5903588682303826657288) (lf 15503515811) (lf 15503515811)) (lf 127008023060679) (lf 2007267) (lf 16107962435))) (node (node (node (lf 10134560903) (lf 1008911880922071080) (lf 10134560903) (lf 10134560903)) (node (lf 35737416622125) (lf 8191147079233580695564) (lf 35737416622125) (lf 35737416622125)) (lf 189121772027928) (lf 70927023726687)) (node (node (lf 14295670941) (lf 136355549806712) (lf 14295670941) (lf 14295670941)) (node (lf 12416622761) (lf 130852622024736) (lf 12416622761) (lf 12416622761)) (lf 61029808136231) (lf 3359007)) (node (node (lf 12819112095) (lf 12617932860) (lf 12819112095) (lf 12819112095)) (node (lf 12819226783) (lf 8707863098672456384560) (lf 12819226783) (lf 12819226783)) (lf 1639378441399517228) (lf 3211615)) (node (node (lf 128104447402121) (lf 8707502788712033533960) (lf 128104447402121) (lf 128104447402121)) (lf 745539) (lf 8389566517) (lf 131952670801960))) (node (node (node (lf 110512261243017) (lf 9298023798844391161900) (lf 110512261243017) (lf 110512261243017)) (node (lf 106114751733905) (lf 1071933684510752780) (lf 106114751733905) (lf 106114751733905)) (lf 191323345420316) (lf 9445881518900173848766)) (node (node (lf 2214797335) (lf 74774777298952) (lf 2214797335) (lf 2214797335)) (node (lf 16845873339) (lf 1153009474127659040) (lf 16845873339) (lf 16845873339)) (lf 1908841) (lf 3178801)) (node (node (lf 35736342749213) (lf 15839158380) (lf 35736342749213) (lf 35736342749213)) (node (lf 96718788228420168508112928) (lf 1062958370958999622) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 13503584176538450182222) (lf 3309933)) (node (node (lf 12550791331) (lf 130851011411976) (lf 12550791331) (lf 12550791331)) (lf 7449747535) (lf 2040055) (lf 1135012668878323776))) (node (node (node (lf 112160656195725) (lf 1008911882130030650) (lf 112160656195725) (lf 112160656195725)) (node (lf 1482805) (lf 103363622961166) (lf 1482805) (lf 1482805)) (lf 122610245099679) (lf 141304358969569)) (node (node (lf 14698373279) (lf 891811141905858572) (lf 14698373279) (lf 14698373279)) (node (lf 68723570810925) (lf 122058407919676) (lf 68723570810925) (lf 68723570810925)) (lf 136904835915977) (lf 3309885)) (node (node (lf 8264866511433774596240) (lf 1112511167039520838) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 9445602264933327044768) (lf 8781713150650979549278) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 141303419363561) (lf 3539325)) (node (node (lf 12684992653) (lf 8560289124092278980616) (lf 12684992653) (lf 12684992653)) (lf 22549241934) (lf 8523833451) (lf 900812294651707416)))) (node (node (node (node (lf 1327238) (lf 1135030261869674524) (lf 1327238) (lf 1327238)) (node (lf 131404458762415) (lf 8781370831999322030092) (lf 131404458762415) (lf 131404458762415)) (lf 122609976631495) (lf 139105067180221)) (node (node (lf 97317584773263) (lf 1008923978502946900) (lf 97317584773263) (lf 97317584773263)) (node (lf 2023575) (lf 1071934784022380558) (lf 2023575) (lf 2023575)) (lf 1876069) (lf 3195149)) (node (node (lf 12684861581) (lf 1112485875721568288) (lf 12684861581) (lf 12684861581)) (node (lf 8523358271) (lf 129757942218856) (lf 8523358271) (lf 8523358271)) (lf 16846266603) (lf 3260753)) (node (node (lf 8486285992611741450374) (lf 630578719991365640) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 963883583378350214) (lf 2023603) (lf 864776900026302492))) (node (node (node (lf 11208351879) (lf 1135017068535447592) (lf 11208351879) (lf 11208351879)) (node (lf 1369129474381430828) (lf 9445525676248111906828) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 1007707) (lf 115457138711704186634616894)) (node (node (lf 14228553880) (lf 1144050659827368056) (lf 14228553880) (lf 14228553880)) (node (lf 12953526425) (lf 8707655924293503942688) (lf 12953526425) (lf 12953526425)) (lf 108203214782563297027211302) (lf 3178785)) (node (node (lf 105014166282383) (lf 16577511494) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356260897) (lf 8191246184813662093372) (lf 35738356260897) (lf 35738356260897)) (lf 139104127590573) (lf 3514795)) (node (node (lf 128105521160329) (lf 7305631303900850290696) (lf 128105521160329) (lf 128105521160329)) (lf 1794253) (lf 16712114389) (lf 783720902826508332))) (node (node (node (lf 900812294652502150) (lf 1080981569856520236) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8855301943827497320616) (lf 8781650055176219508748) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 69825364418591) (lf 70927023841345)) (node (node (lf 10330428900450345598984) (lf 1112518859460280328) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35738222026805) (lf 8781713116566119088160) (lf 35738222026805) (lf 35738222026805)) (lf 66527500738601) (lf 3326257)) (node (node (lf 1297071879269629980) (lf 15972884590) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 106115557171377) (lf 8707863110767084290118) (lf 106115557171377) (lf 106115557171377)) (lf 140203907735783) (lf 3309935)) (node (node (lf 128655344107682) (lf 7305757404690416893960) (lf 128655344107682) (lf 128655344107682)) (lf 5302181903) (lf 2039929) (lf 138551888052348))) (node (node (node (lf 9961593097067773902854) (lf 1080981571198697536) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1098981675520925874) (lf 127552879132686) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 9371954918371161194654) (lf 141303419248833)) (node (node (lf 14631256220) (lf 999897532962947084) (lf 14631256220) (lf 14631256220)) (node (lf 106115557187757) (lf 140750105870396) (lf 106115557187757) (lf 106115557187757)) (lf 136904835899593) (lf 3473729)) (node (node (lf 8265006124671490523280) (lf 1071965570952183878) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 15369674953) (lf 132507057856689) (lf 3441023)) (node (node (lf 130304812916909) (lf 78074720927756) (lf 130304812916909) (lf 130304812916909)) (lf 2752593) (lf 16980599019) (lf 123158725328920)))) (node (node (node (node (lf 1543577607) (lf 1008900885805629480) (lf 1543577607) (lf 1543577607)) (node (lf 12819226767) (lf 9395896332) (lf 12819226767) (lf 12819226767)) (lf 1108007568553951382) (lf 139104664527037)) (node (node (lf 97317584773257) (lf 1026943874704900182) (lf 97317584773257) (lf 97317584773257)) (node (lf 3825639449) (lf 9445795893325266255886) (lf 3825639449) (lf 3825639449)) (lf 16443580645) (lf 3326221)) (node (node (lf 52229017165839) (lf 1062947929088426016) (lf 52229017165839) (lf 52229017165839)) (node (lf 8523341871) (lf 891809488611885104) (lf 8523341871) (lf 8523341871)) (lf 1958123) (lf 3227993)) (node (node (lf 57727112241161) (lf 8781280757807751200776) (lf 57727112241161) (lf 57727112241161)) (lf 15638012103) (lf 1859795) (lf 783718703803252776))) (node (node (node (lf 7305658333200028598407) (lf 1080981569588084776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 106114751783081) (lf 891789697402585100) (lf 106114751783081) (lf 106114751783081)) (lf 1794259) (lf 141304358887647)) (node (node (lf 5838725143) (lf 806221308240166920) (lf 5838725143) (lf 5838725143)) (node (lf 16711622809) (lf 8781496943784004911136) (lf 16711622809) (lf 16711622809)) (lf 131407277777063) (lf 3293473)) (node (node (lf 12819095695) (lf 2023504) (lf 12819095695) (lf 12819095695)) (node (lf 70922862567473) (lf 9445624781828193304636) (lf 70922862567473) (lf 70922862567473)) (lf 8855504637150434525356) (lf 3211625)) (node (node (lf 1044936279962468488) (lf 8781370829800298774536) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 1925339) (lf 16980549813) (lf 1135001673762045996))) (node (node (node (lf 1155085) (lf 1008911881324724270) (lf 1155085) (lf 1155085)) (node (lf 8855301943827363070096) (lf 9445795892225754628108) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 12913288357382309134366) (lf 1729453183866994752)) (node (node (lf 10805780617) (lf 806232303625043980) (lf 10805780617) (lf 10805780617)) (node (lf 33539064504349) (lf 11811815472) (lf 33539064504349) (lf 33539064504349)) (lf 1621361843598295080) (lf 3359031)) (node (node (lf 106113677910161) (lf 96762392371248) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115288670369) (lf 9445795924111591833670) (lf 106115288670369) (lf 106115288670369)) (lf 9372026984762366017710) (lf 3252619)) (node (node (lf 59927477755949) (lf 8781496930589865377800) (lf 59927477755949) (lf 59927477755949)) (lf 14966972615) (lf 141303956185273) (lf 126458870759526))) (node (node (node (lf 96216999387271) (lf 1144037463540351040) (lf 96216999387271) (lf 96216999387271)) (node (lf 1515699) (lf 792711605111881742) (lf 1515699) (lf 1515699)) (lf 141302345490593) (lf 9482770506746634698944)) (node (node (lf 2214830093) (lf 1071955127001006092) (lf 2214830093) (lf 2214830093)) (node (lf 139100906021037) (lf 129755660517446) (lf 139100906021037) (lf 139100906021037)) (lf 132506789159081) (lf 3211591)) (node (node (lf 3154452519) (lf 135805256138832) (lf 3154452519) (lf 3154452519)) (lf 15302557896) (lf 1085498367919587504) (lf 13422952515)) (node (node (lf 1433647) (lf 639588118269378572) (lf 1433647) (lf 1433647)) (lf 119861130461395) (lf 17114816731) (lf 1080981568514342936)))) (node (node (node (node (lf 2617368583) (lf 1080959579355201576) (lf 2617368583) (lf 2617368583)) (node (lf 131404458745999) (lf 130851279847436) (lf 131404458745999) (lf 131404458745999)) (lf 5839167513) (lf 1139548161054703804)) (node (node (lf 792721505079378056) (lf 1080990368768245846) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 3825541145) (lf 10738073632) (lf 3825541145) (lf 3825541145)) (lf 57731273482311) (lf 3260687)) (node (node (lf 10551816850933027094542) (lf 12013928496) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 12953575583) (lf 1044931877553176624) (lf 12953575583) (lf 12953575583)) (lf 68726792478821) (lf 3277149)) (node (node (lf 10920940896786848227366) (lf 6493893499862860808200) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 127556839325832) (lf 8389599349) (lf 109962438246440))) (node (node (node (lf 1188972293469052934) (lf 1144046258022760488) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 106114751766697) (lf 9445624755439914237964) (lf 106114751766697) (lf 106114751766697)) (lf 191323345469524) (lf 140203773386943)) (node (node (lf 14429708439) (lf 16577003528) (lf 14429708439) (lf 14429708439)) (node (lf 12819341499) (lf 999887084515360800) (lf 12819341499) (lf 12819341499)) (lf 9076870068535266394278) (lf 3440941)) (node (node (lf 122608365592719) (lf 15570108467) (lf 122608365592719) (lf 122608365592719)) (node (lf 96716463925156082222497824) (lf 1071960072789819452) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 1957999) (lf 3178861)) (node (node (lf 12550791341) (lf 9127460872) (lf 12550791341) (lf 12550791341)) (lf 15906480269) (lf 991351) (lf 123157785739322))) (node (node (node (lf 1206988891270258698) (lf 1008911881727377460) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 417811) (lf 7305631307199385174030) (lf 417811) (lf 417811)) (lf 123710025162911) (lf 141304359002353)) (node (node (lf 828750302635278472) (lf 16577036300) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723839311925) (lf 130853695766576) (lf 68723839311925) (lf 68723839311925)) (lf 128108608659625) (lf 3359035)) (node (node (lf 106113677861009) (lf 891816085010481203) (lf 106113677861009) (lf 106113677861009)) (node (lf 7121298999747529801888) (lf 1153043558988234832) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 9372022478413690945710) (lf 3187075)) (node (node (lf 11068532865974057410572) (lf 999873890375827464) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 14966972559) (lf 1121531563521933496) (lf 139653010292862))) (node (node (node (lf 927837190414786694) (lf 16107962568) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 2023609) (lf 7305757407988951777294) (lf 2023609) (lf 2023609)) (lf 140752589668512) (lf 3318163)) (node (node (lf 10805813389) (lf 16577052686) (lf 10805813389) (lf 10805813389)) (node (lf 139101174472861) (lf 15570108496) (lf 139101174472861) (lf 139101174472861)) (lf 9150666052579047833768) (lf 3342663)) (node (node (lf 11745435815) (lf 135805658841168) (lf 11745435815) (lf 11745435815)) (lf 12027664488512300269574) (lf 1007715) (lf 131952670171176)) (node (node (lf 61027123585039) (lf 8781289767206029213708) (lf 61027123585039) (lf 61027123585039)) (lf 1745107) (lf 2072701) (lf 1008893188418813980))))))
set_option maxRecDepth 524288 in
private def p25898 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5b45968a31078e0f145978b33185a18046128b37079229fc59a8c430bfe0f045a98131188a30f41db89cf0022017434a868f0e561d84366868516ae159c598819b176e00f40fb801316f92d5e33b8c6b0ab52d4e51883a500832acc07b8c2a807f0104000803e855f2de415789dd85120d7a4c6c69318c2054238ac75b0e291ade28c83b882db2bc44c68c2d07820f241e383c5191a277435b86050bfe021c098808100fa00bc016860712d625a45aa8b57069a087c23b86370cea05b415b829093bb181c5a746b7985a0f246468605078e310c4c683c116a604443038abb16aa2d5c19a80f90c6e086c6448c4f0d6e277439586cd18b5313e012808500fd2d4e61683c9191a18141e38c43131a0f04620860715762d545ab89dd066a18dc6278b530ace0f04634c21b18ad313e0cd8c20984f0094042804c8d73309c35c4c338dd21ae2503ca0707712fb62e68bec947f086c2af4a078a2a144c2ce498d985a0f041d283a3189a322c61983c9078e0f145038c8d18d2181451f8c7b026218dc6228c3d076e2634008805d0d1e1d843428c0b189d31ee1d283a318f5311609886129867181c5a34a07985a322c626822307820f24503833501ea30cc34a868f0e561d8436686b1045e07dc6468c4502223222646c607150d322e3038a3a99130cd40a74c8783a200340414c85845e053c0fb81110105320e6408b4907a22d0a640c3c7078a2d42076c43501d931fe0ba81d08c2711dc3094c7d8c7e11c263dcc0b169d28fe1d283a3147e302c5ab498d874a0e8c4c68c0b13b931e631b855a98ef16ac30f4c758ec231d2637c0ff18de019a63ac7410a4d31ce157835e98e3036c1484c6f875e03aa636c0d7009531ae0fb832d045d31a61d283a316aa302c51e4c2d985a2bc2633c43501e1318e3a686e4989b075c0ea8a3a8d2f1ba434b4c2d87460f246218c2d18c62a1c53f852707920f145428c4d0252297a619c3a51865318e63183c515e531962b386330ab5318e09c8c2c98c31d3435a4c5f8a2e07d40e64c5d8ec21c6a62dc22f046607dc0cd8b5318b3159c62bc5170ab531560068c3698a7123c1bc4c51810e086c0404c2d988630b2627c21b0106156c0098567007a066c5a94c4d874203e4625c74518932eac2214c478a2e0ee2622c081010600940504a07874a0e8c5034c4395c6075c57b4c41804a021403e4c3f81f2110a61ec025011601f2616c3a3185a149c3a08c3b8ec2307261cc011181930de17582b9186b145c0e84c3381ea017a616c3c5169e30b4618c0f3185f10d40754c2d8742110c38f874d0e1e0fba615c05f18531a5c613c6e90e260fba423c84700c61f1a612cb370c6e2cd2611c01100b930861f78233183f30043884c1d8e160fba606c3a31819306e1418599097d30662b48558982f023c60ac21100fd304e008803c940f2aec6058a06982315ac2ad46138c6e11c2306c60d0c261672607c02b07320e42606cc0700b9302e30381db01f6149c5c1805e8e43149c1adc7470e410d361a6835b05213026132800e980f2e0c2934bb78022066c5db4c05896a0e5c1c84c03843601fa600c72b0d992ffe389872307ce0e842204bfd877e01aa0bec17d001d2fee0d780db009d2fe6095812f05211d1e395874688e70ef403542b38566037a237c473076611ba36bc5c9064a1b5a322c5c90c891c1e38383aa97ef01745fac3e717e71a5c37487128d0f1d5c34345e18b8e17825f8c69b17df1d843a04b978b8e2e5a3b4c76b0ed10d9e144836697db0fc420c469d8df21d5c34e47678e4a1d7c38446f18de21bcc3b346d58eb61b5236fc76b0dbd2fae2e384f10bb52f5e2e38bd697d3164c30d4bc1865215625c5c19f04ea2e2c35d4269824209d45e086aa84b309641344be78b9217b43204be595b62ba40ea8a1a97c716cc30d4be1829a1a3c5efc7610d611cd63a8873497bb171c2d882ab0bb52f6e24284c08da71d9436946d78bf21912340c6810dae09d2398c76b0e612f6613a8b8b0d492f5e2d585da97ab17b42ce462181860a42137c26104dd0af612d82bc8c3b18842c2861c8177173405d83f1082d2f4e2e385ad0ff52f462d9861f0b22126a5e5c5c717952f3e2da861e979b09d45c586ea8feb171c3fa43698b96061c24584be86cb0da413c836497970ad42d785de979309e414381b6978f04a4075473b8212019a1a5c35906960a4233fc67f0e7506e615681b9178b0a1c1b04bc3856217825e0c75b0db52efe1de8068977b02ec06f41bb8306130a0dac1b504f606ea3fdc2b50bbd1fce3f987fa97770adc2f047f5856e177a3f9c7f5083a1fca5dcc5ad0bb12ede02e8bb5845a2ece34787610d912ec603e807f009a012c05f832705662dfa5d7c2090ab12eb63498bab8e9a1c7a1f9c3f30b392ea628583b8974f05d42ce4ba5886216725d1c2c1024e03a25d0c021173f07f45ca4b9d886a0ee25cdc17d03650176029805c9733006c01e4b978b5617725cac05500e12e4e103807e972306b40264b8f856606ca5c6c7650ea51bd63af86f497171dac36b4b89804201c2425c4a110952e1e34686998ebe1a625c2c0d505212e0e3a3872b0d292e061ee855c96ff172c0c1829096fb0f840414b7b877a0dd25bcc2af02be037a5bbc18b09892dd60c184be96e702ec20b4b71835606941484b6f80660e525b6c4830951) (q (ReplayFast.packedGroup 6 0x110a657c0fd015532b621a8612995716b426d8485093532a61ce8376994f03540d14ca580560e640264ca38db21dba650c5bd04dd327e1fc8440993b12841c040b5869202d264dc01100b5326606b804899030f6425a855898fb00540374c6983b2308a632c2110101034606880d90521306e1ec838e980b023c10883e101012fae00a803a97bf00545ca4bb387b600c460144b787b600c4041418f896e063a5d8c05d00022e525c5c02116db101c1bf4b3383fa2e222a5c50303fa152a519c4b5072106a601886e88347068c0d482908eeb00841bf477387b600c403e476b802a1a3434c8b948ecb0f84599476380222e2a3b0c02517611d7e1e18c548eb70f0c1f4475783ae2eca3aac3e114651d4e28a8c648c270f74309475187ba31f2257c5c316d912ae2e184aa895b170c25644a98b8612ba15dc5c30951096e12d82ba881b171420645d58b7e1752317c5c10c5d18c62e086308c571704315462d8b8218b21c2c36b07090df61b5837c87070dac1c1438186d60e023a6c4c9111101ce02a807280df0154037437f86d60dfa02dc05300b5017e029805e80c3014c03046f38de62f7a3a5c3e118d11bce1e18c808dd30f6460246e38de61b8a2c0c75b0b011b663ad86d88d471ba435146dd8ec21b72360c7510d811cf63b287528a131d9428447398eca1d8a353c76b0d4d1cae39587748dcf1cac37347258e9a1dca38bc7570e711c163ab87168df31d5c37c46db8ebe1b6a005c75f00151c0e3af874a8e031d7c39245818eaa1602284c73d0a110eae38283aa8dbb1c0c1d546db8e020eaa13ac6dd04e91b6636d82748cfb1b6413a400b8cfa002a5c4c3cf00aa2e225edc2b517d52f4e2e58bda9777171c5dd4bb98b8e2ee25e1c5c717851fee2e387fa8377172c0dd46418b921902324c5c90c91190e2e486428bbf171c2ef45db8b8e176a2ecc5c70bb1191e2e486468bbb171c2ee44c18b9613025bbc5cb16ed13162e584c496eb172c5ba44bf8b9612fa261c5cb09852dce2e68b72882b173420a44178b9a105a20dc5cd083508761f0821c8b1f163c60d44f189e22f4a64bc08f192b00c41ed8b928e531d3439449d1838603ba347c05d0d1e1d844e84c9387b20ee2648c127191f048c1484c8d880e0eac1bf87030ec21bda105c20b05211d3e395874e9917124424b859c990f0e7c1ba4c838c4e152a63fc3e10422156260ac3e1182902d61ab8c7a80e3008402a836b0d0a1a6c37b803b007a01bc038837f016a0c540bb8b8a98f7009c63d4c5580a6315263dc02905212e2e609803b053e2e2a63bc48f0a55134625084d098d709d436d875b18b71b0c1004c5580223152345c6e90d1531662e8888098ab2fd402d4c51835a0142625c5170412072a622c3a11887181c2214c3b8036304a61cc0cb02a130de00d83a4971b09d42c08b8d0db10876017821d00fd30c62d9861e985f04d41484bdf99060f2c1e68b5c835f06bc14846b58cee31dc33c4689807e1a2435a4bb78a3231fa38dcbdf0e352ece0ec8a1296af066c01f4b418ec21a3a59fc5f70c892cf6303852696772ecc1174b39842e0a42540c025009128ce31c821f0ab52746342803a8e670c7c3998140908f086c5be4741866a1f12399c27d06bd10662e6841884cf099c05746e5866a08ba366c68f0ec21a141d2c0cb0075010602088470dca0e9407983c3079e2a041e58b39026230ba1d2c04107861b941e08847079e2a041e58b3902620f3459f8b3d074a314451943a587860f041e78a8107962ce40988c3d13a2006c1e68b3f074a07640088c3900be17fc34a868f0e561d8436686850c022d0423b8637188a00f41db819b16762d5a372c0410dca0f0c1e78a6a8dcb211c09288470dca021c637472f8eb61cca372c847024a1b9238fc51703991b9602083cb07861b9461880fb14811b3e37486ce8dcb0f044238c3d00820f0c1d283a30e5e01041e18c4307961b945208b5b0c0e30e2372c041108e1c7c1e18c3b18860f041d286e512f225ec522805f0d2a1cac36686e7045e07dc041800d005e00b461b860516ca0d345db46e580821c7c1e18c3b18860f041d186070a4e1d043a287610e9a1b24372822f03ee3154041471f8782211c61e804107860e941d1871f0e5f263c60589e28e3f01041e183cb074a0e8c3978041108e30ec1e18c4307820cdc1968bb70e3e2d9421a8c448e3f211c02083c307820e8c1d085270e821d143b0874d0e6e1c7c61c844507f2292423b8637188a0ebc2198c4b0c3e16cc1bc4c4b8cee19d42b385cf1486066c62984d6976f0f0c1d285ff0c0e29145b2801108ee18dc02f86770d1e159c3b08b610d0a2eda621c1d7160130ee1e183cd16052cbe1f8859c908f01044238b2e9677159c59d4bb783362e62597c3c315c91d4e3a98580908f01045db8b2e900f211c4034c2b8c6e31625dbcc2b176d30b608180b09857075c1d183a101f2181c6258526976f01041e18a9e9667086c28b8c868e5f29046058b5a8d5b1cbc3564b2f87862c02344c74d0d112cb6065803e82db032c0a6404182da2ccc59683c9078a29fc6218b2f00822cdc1de8bb6984b31743854bb798760e8c1d087410e3614942208b79891e2d4e1fc8378966f03cc598c139185d273e3a087610e1501060b68b33185a180459b8b2d078a2cbc62183a51462273c23b8040939f) (ReplayFast.packedGroup 6 0x223a710cc7b009d133e4168885099e222260ecaff183a38841dd8b0f077a38f450d4e3f8a060f1c36d4c498c0e017c62486929c430ef47104c118c6e304271ecb4100be076c57481051c3d38ee0808e1e9c73044420184569baf375c1f54e378e1e0faa71ac1d90a4d11b6088846c975b2eb42204e219c42286a719c42b078a1b72718c3c918f938be01083809c5b1d8c6114e2396821a64711805a980f301c030476187321d82715c1eb1c5314440e7435781ae0d441ab8ca08ec7004400a8bdf00de304c01d8315016608940bb87629c4f036c712c26b0151388607983af1c4203ba685c0971a15388e000806e9c430b0c07d8ae89c3f0ebc5e64e1d80360dfa5e6c2c301dd1fee61283ea8be30efc5e6453d87c2313a27cc4f90ff514d629a83b10a7906160078c09030a0a422f7c5ef0be20ee270dc3170c5904be10f812f010138661cd802b1465385e2788bcb06ed385601883db00fd384e2f1862c86870c341a14e11878a383e1f2876708a138361e483e91bb22e52705c50b0a7117b62f686449c1310ac2214e078002016a702c56507c21562701c3c707d138063ad8dd917112e0631b8b809bff006c6fecdfb19391bf633f86fc9bf7372c3ad4df981ee37266e483e69bef1b6c39f852686470c8c0754d178ad2345a6fac3b70a6d37ce016834a9be30ffc6984def9bb20f9a6f6c4010ee137ae21a8de9820603aa6f3cbf51bcb00446f1c0f700b537866e883e699bf337c3414bc781fa2f1a6efcd2f0b8e13ea697c53d0a6e17bc6974ddd892a2e126edc70b07cd374e1e48dd307cd376635187129baf1b6c3844dd5812a1cea6e9c7090d3231f26e8c68b0e25373e1fb8d929b9b10dc1fb4dcb8df21c326e4cbf300b5371e61284469b8b0f7c2364dc3939e1d6a6e0c0110a4a2e0c02e4dbf802236f63ad8dbb97e601726dcc5bd0b3936de34c86c6891312240074db589720a426d9c3d7072136c634c8da29b5f34942ce4dad886a05026d5c50b0ab51c1e35187069b5316ec1374d298a2e34a2686c3bf1a19369e04481e3040e01a403f83b1001a072a28dc4330a35369621984311b25368e01083cf00dd0eae37c83aa9b43050413e80b91941367e08b83d30042101c229872d199b1a8c6a84c2d999a30b26c4c0cb1b1135061ce8d409b0f040c6c34d9d88a6100c1c74d9b87b2281a6ccc1fd00e51d861ed802b07221d841c74b9f87aa2e7a321c5f9064a190a191c32301dd362e6c5806a8e731ce43044bcd812607c40344341979a0d026cbc4391b2b10dc6c94d7d877a35f26c9c493093216726c8c4030c6e11d2632c08918c9363e6788d511b1b1a8c391451b8a360ee2350c5490e9e1a826c5c1e3013d35f60448d7c9b1300546ab4d87877a36160f1806a9b07101c43e4d81877a35fe0498d7d83c601a26bdc3d10a9135e620384529aef04440754d75826a04dc0d1829101b62a026b9c0bf08352e4e0128b92835f069c0d745b38b66126a6b8c135082d35be1e886da841701f4105807e9673084c59c4817883e053209fc13d027e0a42105c327041508a61148816972702345c94d6d986e1a163428b41193535260558d49016135ae20883f69ad3103c1fb4d67818a05326b2c3690729358e016802f052132761e68c9c985f04dc61746cd802a1b326b0c4810fb9357e06d8c7a83431a0435d81a09abb156c26c855e9ab718dc2404d59822201ba6abc1171aa235560a6869f98c21a7a6a9c035052135461e9811700dd2e1e0378b8700b5353e28185249a9b0b2c0784d4b8a162e726a4c2a901bd351e28b8b9c94670f645194d43877e350a6a2c0870e75350e0f5806a891b05d42464d1f8b62347a6a0c3bb092a0dd2628c09718a134fe2038d329a7b080c0e545bd815216f40554d3b82620f7c61e4d3981160f8410e8bf9187934de045802518070f846014d35854e09ba60bc3e1182d34ce1e684a106f934c62878d2f8a1a1672650c0a9194202aa696c38103ee12742ac4d2b8d221a1c61d4d2984360742393c6dd0e4d349e1dd83b89a4b10e416580ee9a470f4c5ef4d2183ca14da68fc2ab0bb9347628881e50395346e09280829a3310dc2ce4d17811e3014108821d025e04ac5fc8b7106ae095268ac1251975344e0928cb91975344628881e519c9343e1df80911a1b07ac0344d0b83460122684c0971a0f035c6714d05812a07c45df4d038cf619e4680c5ed0c91054e03f8153010533fe19285f90c9133f624284be99f70eb41da853699f31cd413a4cf780fa00b41484cf587e2105a679c50b0aca14da661c3d519852e1628585610a6d037606e8b8499e310ac2204cef8d2e016a676c4530e521bea5d3c0e5086e10e45d381ce99d70eec24c853b0b6a0de2674c5b50c35339e37a868299cb0eec2b784950a6d338e1cc802b009533062b386130c6e3302670c0bd001d337e34c806e99bb18042954cc9812a332266dc0910e75336625a838c973b0f745ce4cd7972a1a84600822c99ab0dcc669c5b9093533463008526999f02ec1c74ccd815616ec154826e999702546624cc983c60192663c3bd00cd33160f18bbe998700545cf4cc1876e15520b3c47902cd32fe04b835d02c932f61cb8376997703f4075446f8abe11bc24e8403070932e61d98cb7840e020265ac3db006207dc041477187fe1672371c6e30ee132ce2938cb18752))) (q (q (ReplayFast.packedGroup 6 0x3e4746871b19113d7607a814e9eb70ce40a7420d841a020418f8252841700bc1054f598b96173401883948b2b035c540412f87860f144ed40bd811e084479c812f0a160f842b2855b017a094c2ca835d0c8934862888d209eaf0f1c1e18abc9eab172c1ca4f5381ee33c2796c3ad1e593d461e68e1c9e9f144410381cc9e9b098c0774d15824a30f41d98d149e97044431184549aef04146bb4f49887234627a3c025011631b27a2cb411e753d0e0858f41824a3b3279fc5110a753cf61d783b70a753cee38583ec9e730f7c09880809e6f0f7c0414e05875a0ed429d4cf797f233da05ec21107c2142c7028c150ab609441298081017a0cac1568b7e9e6b173405f82909e670f1c6f34f318696093a641c3d119053ba678387088ecf0e8c3b340b5812e02d2255c1db09552e9e1db8ba68b4f2f9c2d34bb187922ec2747c3cb1d1d33361e78ccc985b30b47974cc187ba3302605c0531815394623b8ee897170f3c5c54e2f83b23942440c1d9110138161088e04857f07a415f4c6f810e31ba265c3cf1c5d120e26584829cab0f6472a44b18a3212c2097c3e1025d31961f08c64995b04a46564ef585f23bd2797c3bd06f1123628c848c97b716b45ed4f2d876a14e2795c0f31aed3ca618e82209e4f144429c4f258856114a3b3c42b0a860fb43b384549e472e8c1a880fd1d960b0c0f083b701d2073c18181cd024600341358184994f0444766412798da035c07e8097009e02a415381b2816b31b406b80fd194e02d40934f2184123a5278fc0d7195d2f065e0855489bf121426f8b749e3b0e641ba4f1b80ba3c565a08f149e330f0c7434ba382022e8a653cf190096329c0264f198052009c06e81a300a10afe28882bf03992e8620383cb08a51a7601083cf0d3a2e8278bc1d917e70f9c5f98ee297230e745c84f158e16390a3f0c4a10fc13c4e1eb83b89a5f074c6974ebf83363afc3484f1181123052787c3a107cd3c360818b309e1706d43d345af8b5e1762784c5170ad22eba783c36b08560f2c36d4bc7886a2f1a782c3bb06f13c0e00d8b6c9e03006c34686f516d93bfe22087fb878a1fea77ec51103953bee1e987749df30e641b94ef781ce020a396c11707a610ac3964d6f87a601ba371c3f1082917ae2158d6e8abb00940468c1486270c4c2f582bd0dc618b22abc55d076a155a745ce3f0e323a2a5b6c3cb16d91bc61dd849a8b4f191c36b8321060d0a8615085d489f316bc27c42598b4e0962304c6f10c113bd61528ef38b6e09ba778c66b05622e5a777c5ab0bb11b5636a82589a170ca43234685825a04cc68545b180220054342803c855716c41554eed803a007c36c42ab8556177a696c3cf1a593bae2b886150a7131be0928c6e8fb717443ed4ee98c7604cc238469d8d3a3272396c72d08a53b9e60f822e9dcb10ac6bc4ee381ee017a29ec21b0a793b861168299045d3b7e0ea8edd81f6017a76dc6990e121d6a27bc04b09ee012276cc3c9002a066c7534ed799861a6476ac7091c053b4e0088ed180ba3b3e5a0870b1c053b3616180e89d9704145e64ec98062003a763c10300cd3b16081806a9d870cd461c4ec18e1a3afe3438b2c9ba3006c6e84ebd87b600c43b9838f0222100c2294dd19ba21d6a75dc5170abd3a6e01887111d361d3c1d485469d73008464e4eb78422022470a4d618c0a358275ac2111c293ace00e811300dd1f3e302861d0f9d3ac6006836907213abe1e68e868d6f10d435b4ead80560e42396c72d0d4601ba755ce9505860edc0774ea9879200541f48dd19ba200f2753c3e91ba2304a673c75b1ba230ea5ccc01b1732339c64e4ea5821605ba093c12702c901960f3810d00c93a8e07c8c889d430414598430982160d541844e9f81a602ba74ec3df00f93a6e1ed87110e121d3c380845508a204442018083072a07dc24e854c9d33020c0ac807e9beb0ebc6fa44ab8c0e140c603448382f2120c25542fd85fa187260cc3e10422306274bc3e1006212ec1c84e9585860732236c3cf08d93a4e0658e688c5f1dbc3174d2d80421a6437a8d2d1729369e0448069075a369a748c335046533365c58021199a1bfa747c01b080e33b41bf4e8d81f23a2e2158c429b3b0e741ba477588561c0434c8d51022e004c6ce446d8dea1a64010877500de100c2364e898586073a743c01b07013a160ec805c9adb03dc6b64e83817e105a740c44319df33bc3914e6b819639aa73fc0871cfb04c43b94e7b8c2a14d273cc77308be1f2a73bc0f7175b2eb402f4e75802239a26a9c0331aa539ce2d882ab04dd39c61de83729cdf2fcc3ad4dbb87ce074c6dd4e3798c238da736c03107b60e3a66cc3d919b139ae01f86870e1a0fba734c0150792399e6f0803a8d1f00543474e658702372c1f44e6382222df2730c3cf0ee9397e2da86189b6710646d984168b7f16fc15180b30db1397620b87f299bf005466f803c8d1f00443474e5b87922e5210cc21504320a42258c4910962123272cc5631c15395e20b83949cab12ec1ca4e538b9617242af4e5183b62b4a727cadd1103075457547ef90f61fbc21088809c9b0f2403943ed878a0fb2725c19b138939261e48a749c8f172c2e485549c8b0ebc0354e4387920fa2720c033072138f600a8e0c913708bc6db8b8891271a645c447f38fe6223e447889b083e224a447c4230842) (ReplayFast.packedGroup 6 0xa4211ec773047a12da3f2c773096e08f411d87e5028e1fb26e7c69318c2264c0a64dc3829a3c9438086ae9327044480944a79afa10be046832f13560cbc4c984a7085d264e1978993085e36fc0e9901b1a222a940ed8a9a93270cbc50148b79b863e12253cdff154510be54f832f9afa0cbc046842f094e22dc701870b0e122d0437a80f700b6000464e89c2916f0dec04688b9116e264c2508e030e161c44384874f0dea327469980070806373c4ca83bb1e9e321c6e6c2cb1b9a0ffc6c94dcd859637346c94dcf879a0dac2818f9d0a8e38cc214906a894f02342538dcf1ea334444e24dcf80a60dac701870b16823e742148ee303b63b2c4dd4d6d88520f7c6934b8d8c0a0ce432b45a997ea017a253c08d131110be838832f9afa0f345c68f93171a0cbc688842e894b12645d382cb1b9d10be6ff8a1a8813081c812432f971a0cbc70187090dea101600d8b6d1d422862197ce030e121bd47a88f19094a129c2e1871318661c2c5f78c5d1426287428188d90196102420280f90c0e05442218523088e10bc2d4832e971b285c199c0111ad90cbe199832f171941d632d87250e1d41ce7198f3aa0031d1c8005071811a26fa837c1390105371621a81391b893fde2ff84469f2700447c949cf9c06273c7fb46f98df23c0a80cc20703c24062836c5111a4d41ae4c8862307be04e423a505f8272319a7f8c6011fe1328e1a9867a9727181c223455d8666328a046d05f011a15744a8408da0be3d64497905f011a2e4c49e408da0d602340128b9120be3e9c4a2506b926e417a834c73f1a9d419e6be8a3ca0cb35f450750638206331a830c72920b5417e6ba905d804a3022051ccc70096028c7384f4f83ca3d3a6bac025011a081c03d800f02e202346ba505b8e1e0fb27d3cd3f0df31be47d3505997ee415e0008dfca0ab101c44c5053939e353a5c9c3df172541461038d1ca09f0f1c1e28a4e9fbf081c7ef416581fa0592826c12520152fa62c48be89caf166c2c78e56a05707bc8154f7d83de15c47be502b8ae240aa825c47b0f9541260f081caa08f222444384cd10592dde6d680ee956b12745d7456f81f603dc55a450d8ade14d429b8cf304ae09442868ef116ee13ea822c1e50a71410e07b80fb14b905be085835102dd41063028e089cf707bc73d4a93878e2a4a81fc17103a140f607e80a89b7305d405c8db8a0770bd4058503987360e3a81bc4351d953f9608881f71fc940d61e48de6a067189c41f4d5f822e368a028c04d1abe0142818c8fd171224b2817c10501d540b60fb9014a0570d4c12b502987be04e403e4baf8a2e2eba7d9c1111f65409e5b88250a04b078480a4b6f86d22dba811c34b04a93f161308fc4a043082461a501f8c6e315e1048c56a03b312c0068b7ca037081c80a50198586072280bc1d3202b3b2c1db8e94a027081c25b4fe98a060f1c7f483e8a0230d4c127500f985237927f4cfe90e153df61a982528b07160c2c685c91ef9403609280f0a01704040b24c05824a3012804c26304ca0742803c19104994016196824ca0073ee43a790018e22380a7ffc19119cd3ff623c87ca9ff7023c79cc2071e713fe625a8cd91c8215545e084170b2619127fbc6011f093fd610481e1049d3fce01583929197164c30c48c9919623241484ff18a06148a7f7c5c90aad3fb6215843e9fd7076c5334f659eca380a7f4c6dd1fcf10a47654fe587923f8e7218dd900e53f861d4843e9fbf078412649d38856274a628c0d718a13f762e385c90cf103b60948101058603b2519c57307b212d45198e41041e2dc2519c57314653f6e7a480f0895703ec2554fd98a2e3c827ebc1911d5128ce1ec84b5146613fc72080350bae0a44107c20f0c72155a784c3d9096a3c227eac031071d3f4e30084429fa317042e185469f9f10542c483f101a63a7c085826e9c97392c5874fcd86aa04040b44fcb81422eca7e4c2f301512e660cd8b98967330bc59c4fc783960b0c0fa418b8316130a5dacbb51d093ee61e38fb89f8b0a941484fc389ca15da7e0c3c516cd3efe131826518693ef608480a89f770f7c09880829f73140c2a4435b86b614aa7dbc1110ee53ed620181111e493ece20184749f630fb46e58b6c9f5f273c1f24fa183ae3e827d6c1af01ba01427d5c4a109a53ea60808ecc9f4f1c341f64fa5889e22327d1c9cf0a553e86303852a9f3f140c1e686da9f3b140c1e686dc9f370c843234f99878e2b7a7cbce4515a53e56246859c9f27378461b4f91897a0e527a5c3e104361d2c7a58082977b02c405582a917793e3e00385ea9f1b075c7484f8b83222cb2731c0131cc53e2672289ba9f0f075c3038f858a06149a7c1c56717013e060eb8607196703e46594f7f820603ba3aec7350eb93b067608e029efb187c3394ebb87c217242e5821b1d753dee2158ba09ef3188c2af4f778e120fb2745c42b1d153dd623d87d89ee70fa460fcc1f0459034e06980aa9ee300944234f6f820a03ba40ec22b044e2072372c1d70dc9030e06980c29edb04e45054f6b985e12da6dac39b17f636d41c84f6988f621fa59ccb39096d32d60888cb49eb30f6c7ac4b3d83ae2cf26fbc5031bed3d9e7228ae49ec73d8c295418f82e2063a7b2ce3f0e113d8e7b182328e433a3430387209c8b079c16181071c8a03ba7b1cbef0d913d8616183069ebf)) (q (ReplayFast.packedGroup 6 0x1adc1bc848f086a0ee42808511161e2f1c7658aa315d237940ed860711e51ade60e851b128a250420083ff0d6e167228cc51909353ef608780669e6f30747634f1987ba407a74bcbc7154538a61f3870b1b6f31745f78f808f8312041b287c09b63185472c4d6f9ade29bc1e48afe9adf36c46b78db715fe0f1c5888e2915463a5c4e18f191e1a286a74bcc1d1dce0e6474b4f19a01e2bfa773cf1d19a63be2714caff078e2c446b780311b6e2c3c69d8e7f182e270c50d8adb1bf700446148e849adf35bc57a4db79b6e36c66d88b069b6f2bfc60e83c71a962c4264fcc9f06f136c61e28afe9adf0f0c57f48039006018c3d54d45804a3cda658c18709161302294ccb10a51314e30381db00be1a5434987471756110c5c983a907f2314c2944b9b9736003a694c109176133b61e9840719da39825d8c091198d2e767e7841a967705241a144619b263c7222cc46108b20ee24c1c109013d25a600a8d6e927737ec78c491791fa098c1e48e430e121a646d88e0d00de07dc0889009076e03c2481c03107b60e4247bc26101ae40f2477c3dd18f1239e1308fbc91af0efc6a244c5928e235c26288bd00da0a0c1328285118238ac00780370d8e250448f8ed911b5131646b84c50f1e07dc700892c91af235c47e46c787761b1a46bc94711ae0994007803111ce24446df892c91cf417445e48d79c56236a466c3bd0e751b1e24a839706e913162889008885f07dc7df40df83a6081c0e440779812131406f86c720ba233448b807700623e4c4b440df8d8e4174217807703b209dc142826107de1c2c5a0805f01e6037a03bc07711b5235613282631a511b1e03b842f04ca098c36381f711ae23540fe8c3511ed235e262842f11ae240c0ec83ef0e162d0483848d78d8e07dc262842f03fa235c0ec902091af09941318c3513051eee385870916821a645d846c7885e088c36381d30f7623f43e1c3c90f7b37bc5fa8bb08f7701dc46b88d5079223bc7f144c58f9213123c9c4c10abd1e2e1dd84950a65131649384c5078610bc3e1833504ca144413181d103ee244477383e8898b131421787c3066a0994288826303a207dc488807711ce03d4298cb3b00bd131621787c3066a1f1c2888223050209dc1af80770f2613143c780a0898b0f6c1318261098a1eec3de87730a620b5c1dc80e30f151e4e3e382650a22098c0e8828104ee0d7c1418261013a088426287bb0f7a0f6429882d7188e1e2c5ce80e30f2623f408b893a9223074c3e347c38f921f0a483c6150a651f260f487c784ca098c71447c3922210bc03b88d703aa03ec3dccc2900bd070613b828504c2037a03bc42f0446070460481e700ee0094363c2830502099413181c9039e145c110465f83363742262c26304c21eec3de82d90f8d0706715842f120e088c140827706be30243638517124e07043c78025129a197c6db41c1885e145c1db822300ee07044a6842f066a088c262809f0f72197e0fe88fc898b0cd460482230b320a0c13182610062131481887b90f761ef43e287c305b215e42a287c70cbe1f22818cc0904c601d40784077981209941318bbf039201dc04f4f3383fa3832363ce2b085e241c493826504c607440fb8c090026251c37286c718021a64388875b125a00c472d88fc9b6f251c8188db70dc938ae13282631c5524661d48444885f10bc48389191e6623f280cc01117ed388e3858e230e113cce80c90211e6541c602f80f3122540861e4891301e616a280ccf33128e076c493810512253f560088f1a9e9b00844964f339e66040c4894f3391de0f246f783c900de36c60098c089b5b01bc34c8b838e12390a4b2c26504c6408248cc8c1123d23be088826311aa045c078843511dd244e140828504c603a46d68f4c91a336c434648c184ca098c0f28e288fcb07dc61a442f923e23046be826504c630240188913085e1f9448c48c1923e09944608fd51d922342479cb830a5123464798f3311a123ce4b28f9304ca0cbc47988f692cb098c82f89649f270f0c7c94fd59afa247a799c26511e7098c3f248d1811a234419788c29183247c1f6870b011a099447988c120a22332460cc5d011a09947469019118123ce48f83ed0e121bd43858c5d078a11241328de71ae223cc6be901920e123ce6be88e711e60cbc78c88f7093a373e10883e10a1615942ac4d7184ca3b223f2c21118691e3e0158c088f1b0214033478b84c609843c6878b059e1e3a06fc0df015107ce0f98bfc855302ac15480b0828b05146e784a7142a023479989bc828b19dc7ea8dcf0fca11ec0a2423d80620f6c83b4145811a14fc01883db001e0da41ca814520f204145de880d07fe35c411e50799c061c2c62e8a191d1a284a3f2c7e508f614fc0468e030e162d04384805300620f6c0078369072a051402d805f000a076c71f84291d96274a3f2c53f00620f6c23d8e030e162d0464d8145072a0da4007414581e602345de83ff0176105c05f823d0fca051440a50779d62003a7eac6771b9e00c41ed8397072212747ea8e030e221d3c7dc81f7096e02fc23d841707fe0ddc26c887e800f001c0048e3ea0e323bc74688e29b9f373c838506b891e0fe41bb42c7858e3dba5c9c0f91725373e6e78a16a03700442554dcf802210242558ae48fdb032c6f280f71b9d19de09c90128c7719ec33b85d70c76) (ReplayFast.packedGroup 6 0x24ca480c3bd1f791f963f28a2f20ba2402517cd2900ed1f9646a88fd1266236c21787c28d77131449946819266235447e88bd04ca098c00a87e51c1919be1cb8cd9076214541b9837507e2322a0cfce0d1cd237443848177053e1a640cf806f0d760c7e18a80b30d010c763788372851b28bc3008a2a839319bc2be407b863e0c7403d4189851a05c40c481c8910b3dbc1638d18851b05c4007420b851a082a188c311057901ee012807a8cdb19b41b2474d8e9a2212238c3ad075e11c27c8c03507b23e42849c4a7135d42461d68390910f3fcc1c783d906d11d363a6888696ef2ddc074508f82e200bc00741818a06302a0bec18102f942360428760a03b1d6c6e58e609f7f3efc80e46cd80221b32051c39d004a028a35cc1110d720532845c5171fc536d6209813b1b6938263008e08a0632b6c573472d87a61cb264ec021206232724c6cde501ee2632844c08500d1421e08b8afea10b1b5c2ab508384121c7a2fac5f50c81371e0798d4297530f845d447599b8e0f9a39cc7390eb1420628881cc8a5321941678874871731745f785288183003c1c580c1083541fe08781f29beb36946fa4edb9db6368a83ec50b07ba349a83dc3f91fed41e60798472a0e30eec77c50539b260dd2818cdcb1c851f7630e87dca04f12043e55021a0a6380a6b7c01b1add087e10f8b7c9a0310e421b8c8a868f136c67e434584c20a9c148432986523402138c34704e20d1280ec02b0732338c02680bb09be3fca805cd511bb20fb27ddc3bd0f193e7e1fc843e9e8300c470a8fbb014111861dd84609e430e64015804e9d3726ec73dc19b00b12506328894096770a6c59d4215843640720c7c215031d30b60818c2c8a970f542a54d69886235a23b0d05d0ec1399e2b88e7a8187009c061459581161652574c51715d1245603b891492f313144bc4071879e01c2237c3dd08dd393e1e88e9a9b5f17d41dc46cd8d9a37923bac3ff1b5d1cb63ba872d0d1a381a5c8c097172137be1e18def16652b6e1e48ada9c830f4c02a86990db600246a84db5805636d26bdc5031af538d61b58f9e98230f746084df383b21ee209dc13b0592319a6ccc1391a892c4621d8b10999f3c741bb83ad199d309e61384ed0f9928ce1cb8a32841b305401682110ad208348134b0787c22c1a6c7cc15043a37ca6bac19b1cd535be1e18e669a73165c24d4bf197e22cca60ec55517822cfa5dcc0f3088d2e6e19e8aee9623140c71a43b5876a14ca587cbb90b5e0de2583cc030a2e086c00683b90102039c61a4aff87aa366257ace4119e909a618a826895d307847904aa383b22bda537c0d72015286e68f80a89387174444443cd8942140c1e68548928b044465d49439c5e393a193c3270441250632688748b370a142cd841680b3016457f493f9ea603dc6c7872300021a5c6f14059927e286c722805883cf079c239405992822c3c02c8b0707da1c2c62e842b15d2181c221843f01e603ec1fc8c2d1435250649f8eff143524fe60e8059160e0fb438487010dea1c2c5a0842b1ade25144a080531bc6016c55180f301f62ba449f8af5080e3c0c56d8f0708a20df44e18a6f0a82389c69c8b10927f307402c8b0707da1c2c5a0805b01f62ba402e80f31bc62a8c38686870e121a646b7893f12862e6c4e187631e8229ba5cdc3990056035c6848e271736013a60ec059160e0fb438486f50e16317460e8945128200045b68af51aea3bfc50d801113863c7477c849909260fe41ff859d19e203ec57482c788720b1a77fc1031a8535d63858c5d183a314c4e18d750022286a6bacb0f1aea0fe46f0c1031c8a30b26bac059160e10ac678843f01e6181c23981e715d1314e78e802b09123b9a56dc3e71b962e2a35bc42b1dfd121e29580ff891e3cba02ccd6f0d6e03fc56d848714de023c044808d15fe2a8c50d89c3002201646f083a480b303fc56d848714de016458786b7011e02245518145162208441ef801320dd121e02c8c1d1aea270c8108c530042121c57a502197062bfa629c6b701fe2b6c6ba89c3012e2a8c0498a1b00b22c3c07b8c1d18a62ba46b7869900de3c4e0888ec5886a40ba243cf1d06fe121c7734d7595fe35bc01c83e71aea1c2434c8ec49aeb01b435b8bc7013114661ba83730b72146207fcd7514363c4c5518435025203fc075501f88023cba7f1c3dd0abe156431b857c9e272bfc6b78059161e38a45748d751c8a286a762cc7d1d2f04446f54d7580b22c3c0ec8aff1ade2fd46ba4dcd8a1e0ed40158ef908c20fc41c74be5811e129a02ccaff185201621bfc4351e2501666b78c1d128a250474b80011fc63b1450d80111aea270c02c8435203e29bc5f28aff0a2233ac69383d715ea390c3848e230d321bd40888b9506fe319c0fb8403059634746e681750ee20de25f2cecb17c9407e750808d17c93b1660e8ec51fc7074c6ba81eb14353a5e7f18a1b1bc63a5a804c1091a853f8e0f58c1d1d893f3e01290289f7f0f5c79bc02b0722137c0264d759dc63a5a35bcaff1e6e286c5e38aa3086a3b2c57480f50d6e270c6b7894512820f9c385870916821a6437a805f00b6074c5f281db000235d45878a6f0a22349c6758e23172a0f5c08881f715ea319c0e5837f059605d420188f38b3a0ffc1fb46b79e6e1adc1ef8aff14de286c5e3903515451ade79b8a1b183a)))) (q (q (ReplayFast.packedGroup 6 0x123c7cf8f2e9de72a6454e8eff1de53c3e24087d89de73bcc0088a029de70f0c7798a029b2b07ac79783f9077e11cc29d80f31fed363e5538dfd00b133ce081847298870eec6798d1907c22ea42f78d9484ab03ec62141ab9b1e09540d58b71027e18e423d86b49de71f1c5fb4eed894e2a72392c08d212626da2a9c21b108e145c3b2800d1f8d0ca62a983288d9703f4074425f8e4a1b2a12ec51103a1002e12e825f0015335666a8374965f16e45974c258c023bb41fc8ef30a4e0e8c1d483eb184a10fa779c7450e8e2eac3888f0f087d3bb6797848f1f460fba670c0eb064605044e88ce08d13032c3448c389bb337648434daf854e36a20c6c187031a003a5e9c4db17a52cfe59f8daf0c8932361b5842b191904561e78eb31b462e2408a8c6a9b5b36b433d4ed39c4e31ea4eecedb203a380405b89dc9ccb0e6473649dd862a31aa39cc19b15b103d607a81db00bd19a600885d581ee3b4a1b1c3c31cc90c8619082b10cd20d8a2cfc27d13b90c061808ef2853b167c14e87390ba93bae15384fe9cf3075c5524ddd963e2c5c2508b229b9b250c50e417f82fe3ca2502c6071409221e0f78eea8cd700ac44344a587763772233c5ab0cd50fd61fa8466806b0f6401a426384c6129231dcfdd0c751b561ec8ff88b5f0ec46e645839cf239b20a2c14302890d862e3858286370dac7ce40b591ee02d2176c31b054a0bb41b043118daa0c4227ac4f50b5d2f1635686c480ff01fc0ab808284f709ec5e240718022308c5a080709da7045c5c341f1820607c2763c111108d3a5e69687089d07064406280488347068c79841498166052406740278056009c20c436784fa0d9a644c02b207130ae1ee8c2a8a330ec428c469f8d3e3222335c66b0b31334663c83bb06e90d6e7388b7b07f2123c1ad8444976b0f8410d8d628bd307642f481fd00022ed2639c39719b130c65f78c5d0c023f84668444d889a3e12370c5f30c3d1b5636a86e0855b14bc618415b82b631ca11fc2ad047e0d7a5edcbdb0a69358e6b180829cfb170c0bd831e9cb30eec829430b87760dca0d0ccb1001d05de18581770532068272bc50b0ac21552705c3bd010a3ef2350ccc303fa0f543504dd19f5e33726e5c8a71152194c4384dad8a9e19d26bccbf51d09002634c85030db600245cf48b18b9a172c1c648af9b2614ca43bc8af1162194c43b4d198aca382a662c27d04f2050265cc61503d2396263ccda520f931461d48522973310ac300843e966f05c41098efc945f07ac28883e104363bf40e6800d0106039c4694965877e040c76381f1013d251e08381ed08e5119e2338e828a9b189c641854d0752127422884031fe5249e1e48dac83e307c45fe4915998a36044dd8ae5011202545338a9b002a374c8058e9715cd23ee1de8c528e7f07646a7873f0e921a6434b8b9f00023a12478c02b0736013a473ccbb075e34041ba48e384363d023b0c08b0ec1234e28883bf07711f1e0ec8aa503aa074c4698a9b09321f1a46dcb371541234e0e9851111a60eec29d48d383a6075454d86170f8f242c3e38511110b0b0c0e78175110923260da882c806b00d425e839085c710ac67882e3087d230e1e18d7891830efc0f5908881470214051420d87c20832230c3bb08c20ffc77c48bd87fe02aa307c2ed0499138e2888ceb077612541ba8f050a6e14ec1ff84e30c1e3e52425c3dd0ac631e23dcc03f0842135232ec65d0bd90d0e0a383428b330ac42ed417d82fa013a29cc3f11b65069e2fa8be70a7103fe1fc80fe809b101c1d483a320b61ca4228854107da372c1be404b809600a40138fac8097012c02681a701b9163e1e483c713fd0a162ff8e8081bf247c06f8281811a239a06fc91f11ce099413180df123e0a043dc88e7050a01dc7688c0512990a161408057118225944bc897d050a163c2cc47b9802222f2340c39f0fdd16660928cb904c64032140c93311c601da11ac39d18a100de11a891f006e074c3e38281006e074c4bc81d711b6249c4998077021a11ca140c03703b224444a34235918200dc140893303a608d2140c03712f20a04499807704c6074c130835102160c0a11ac23500ed0a0646d81db124d08d604a8bbe806f00dc11a88e704ca41444bc4235806e239c11a87b90ae624cc04689cf11a63b4c6be88fa846b24cc28e88e7006e0a0412282351c2a02343dc8599117a3b4c46d45998b32162c1de849b190d163e044858e8503239c3dc80371b4e0a042c7c08f050b051448a4281806e239c6d3808d0f720a0c1408277050a24cc2c788c91da623c22c7c68111ce24cc03b8a2f006e369c46d86810b1e00dc473808d0f722e644258ed311852e6601b88e7011a0e7a517c28500620f6c73e8e568ed71dac61148e7922e24ca471cccb11b51ee6340894c8c5f00445cc45e983fa0f5466b444d878e140c39f87031fa21d24367869903fa152c5cf8073045e3b841878007089a3bb42f4862e8bc70f1c2818fd10d3207f42a58b9f00e608bc77085e3061e001c2268eed0c5d00de499891f0d02131428e85790aee01dc517803711ce03cc08587b911c5239e517894d098a01dc49388e70bfe40047c248e784c609841aa8304806f131403b8283050a239c06b894d181231bc01b839716f6123c8104a2f929a13143f2c50320022cf2340c6810fca1e3c2178f4d1c1a) (q (ReplayFast.packedGroup 6 0x21fc27f86671119074602c875900d207444f74ab584460b1604e82c483a307443ac8069156a02345084ab583a200941ce8d7f0eb201a403b8ab51d76211c09a8137035e063c5fd8c2e956b0f0c1f58709156a376e37a8a1f143210ac6ed4ab580e238a4202c139086a40bc50941d18eb201a44f780711afe1d6403483c3080a074450885691f5a0f9c38486f50e022ad44c8842b16da004c7a54ab584220f8409c808300262ad41c04d8d9d1a2ba44c541d18786088c71480a11426145c10d8c03001a0b0c0e84405880a129c50f440594220f0c71483eb14261c2437a8405131135fe3ac80691439309e71b814c81e30b0c74a807901e11c3e1f7871318661c446008dcd15d603e419a8e9102a20644062804e80d301c40348c271e620ef402c839d1ce20fe47a68d7f1c8a3d5c6c68b9315b22eac6a3870f1c062b7a7abc91515a53d3601083bd078637bc714900b1c8a2bb46a38ae69e63309c03483bd00e20f0c02c80a31d0635fc5324e839c523cc2659c60707ce1c2c62e8bef1965313e7228deb15cd31060428025189e31040fb8111045a3a0c0a64f319c8a299a613c071184e008476d900b1e3304446c74c27984e01a2787c3ff058e322a613c3bd00b229c41ce8c271b392af628b83dd0a362af2779ce4515cd0fce1ee8c470a360fca74bc5730901309e0428c2680d301646c580689b7b251c6d3c107013e331a6c6cd5f1b1a3a32383c42b0e0e357a6c5c3bd00da418c0818d8a9b1f37ac584406980e2363c6de8da700d1376e0038b6c9b4f0f0c4ce84a71bb626e2034c06900e130fe10881aa984b181c61f4069933a22fc4e38e971372369c03481d3184a272274bc3c31bb738a47c44dbd80e2363c4e24d959c8a3a345694d8f9b1e1d6c3858c5d1b2a251c616891507f22e4a6cac75b0e121bd47818d9514ca3c3456c4d958eb61c2437a83c31e0638a47228ae71e1a299a6c7c75b0e121bd45388f031e1a2c226adcc470a3610c45d2cc8b0ee33cbc80f87708eb301646888758953b1bd44f78b6d15392e861ee85ef15791d660388ba51dfe1d646a083bb174227ec6668cb99a96292a5d0cd4107760f0c1f387090e0200945d484291886292c7638ba098870eec6a54c358856101c228837d0c46127472b475980b2028428585610f161d6430a8f0e8eb3142c2b0878b0bfe12541dd83c3142603e45a98758974b3bfc5d2805900ee30d2271c1e909c530d64c48a1f11be284400d8def092a3ec44f78f0514320ffc20083df1a6210d46934ba59a8201625cdc5111b292cfe19a8b9a9623086c0e54abd87ba391c5d283b8956727bc010900b153b34b41ee8a1894bf28bc46dc09f1a191f96675888488b30f7428d407180e22a7218dc5d108b2229a106cd5b08e901c618d820d011a01c43f28a5900423e7c3ad83dd06c61c2424e8a5f090210d423647e5811a310a038c31b00e215a4106808d0a2e29647cf87bd9c860f7474b47258c6e12042364071841a0c6c038872515661ef452c8021154e140c6058a9b03c240b470647bd9a822a9218dca9915661f1c3de831b0fca236c28e8dbd0002296470083631f3e07dc24e908a88df04440fb846e91b729645528adb0776352c55047e58f7a1f9404e831b00e226ac1ce82c4857f33ac15f47bd95322acc3e383c31b7a00047d888db0b511c7e0fe87bc86372a6438f8ab3154e1f1c02983c31c0616a43858bef16220c6a38fcab300e226ac54c8aa51a821f1c1e18aa720b20162162c7cd0ace409a15fc1e91972142c1f08ba904360afc38f8efd058a05d4658859d0abe10c459f4abb8a1600941f08ba90436211c0738c35196215642af8563065611a459f4ab38fca280a52fc56b175d1f963f2906294bb15ac78c49dd8c6e3eca3f2c7e501260832482c3e90e221c242f1cc010e9e178a3f2ce4515323bfc3f2890514ba297c5598e790c0e0f241f489dd0e15297e1e483e90e1631745f78a5f1cf23d3252fc3bd1a8e40c252ecabb077a351c56d8aca920b241452f8a5d14c20f0c73c8ddb0c0e277662e8bef1e622cf23f2c9dd157a2acc3f28aba93bb24146c7875b0e121a6459989dc9b1f3d5c52e8a631212298263fc1f706c612747f149dd93ba298a621ca590042363a2a0c5410db927766f78aa6921703fc29549099f5e3e1a482c90520c51fee21587fb08852416042820d80e226aa0f6c49d18fd06ae2e58fee80d308441f0875300ee01a40f68f11005a022410e8c650ad206aa034c3e1011215a410680690762391a2dfcdcf196241420bdc48f1c7a3b6c18a893b0946006c6fe875b0e1a1a1c388867f0b862774100819d0d8600fc2df84d680e301c47798223153a006c482890900b23e8c5018dfd1216296471e8ce7127605ec0ce89dc92172a74038805900363e8c5018dfd154e36fc0e9890b1de601dc6218aa503b6067e5748a9a80e33e8c2638ef304462a74482890914063f1c52c807103a6067c55384a5154a076c84182c31535067e7d18a03153a242426389051de6088c7e38a590022006c1e1819f1c053f1e7798a9d1dda2a9c7d6c56907c22ad449d4fa39b0e3bca7cfcadb15413e7621084d690370cdc11948039006206a779ca9d1de63e7454c8aa50eb61c2c5a08c6914053e7654c8ef3154a2a743ad870b17de31747228f9595363dbe0eb8f4d967a181c798c3a90a56) (ReplayFast.packedGroup 6 0x159c31f47f1873a0ddc6808c4e8c7f0f0c0ec83eb0e161c245a0869900be368c07980fb0222145c4778ecd15cd0a3658680ed15dd012e1128021021e0f0c1bd80691126247c51488e11a820e7456d8a2707ba390c38887090e561a6437a8b951b46132c0fb8111093a33041468ae10a2e157c3f8863f0c7a012c490816108d91fc637a84cb093a398420183dd073a35042af86230c7a19544908421194e397c3f84893844a043c44988f514a60eec56d8cb891eb2b6c72187090dea398420184cb093a1a641e18021172a07dc2628039021e350462888f519e511be01086990dea2e542378da298630fac3858dd120d630c23dac1f50f69224e02c83c307d21c2437a84cb093a1a646d181111cc21c44395870b004238341bd8069021e2e2c4494cf38a2e12c41ee855f0c7a24846f68ca7873a0ddc627c3f7191524861d7843119163672449c1f71432145c1ee8cc10abe288431186010caa195c20e8227186108966538225189e1314721870b168222fc4e2805909c612944dd81d31db9089665382251c860044010805507860dac38587090e1a2d0434c800b0d0e2484716422580220f0c673875b17ee1c241128892994f313c02c802100da043c3ad8709143a142c2b08a9c989f313c65389b9189e329c67980f30786362e0ec85a899e7043c4c44ca781e61d7c1bd80fd00d1313e1bd8c4f19e6329c0344cf399e6329e4dc83c303b216a472187090d3203ec6d18ca7137533ce0878bc715b62642627c3c306f6313c0a18de700d1313e1bd8071178e0f0c62780111af237ba627c10f15b62862620c63519152cae0468a7094f72b746a58ad8922b066c7c648b78a7618542bd47e195a6130e08681e6890f0ef40438b0682f72f1c038410f821e05ec6be894703e20f0c1bd83bd1baa01c41f3870b17de31745388b931229043e45b817b090e0f0c1bd8eff077a043c694807107ce1c2c62e8bef188229ec0428e0b15a6423c58384c30aee1f845c98b2a94f729ec5c98f9698830f0c1bd848702f622dc77f810f1a5201c41f3871318661c4460083bd189e02147dd90890f1a03cc0e9857718821f641ef847a989f22dc1bd848702f63bfc0878d2900e20f0c7418a70821f0ef41e1837b190e123c6278a6518de01c41f3870b18ba2fbc67981d308e6043c5698b9315b933ce1e18add19663e5a627c37b189e31bc0388d8b03a633ca6c5c75b0e162fbc6ba8e36989f0f0c1bd8a71189e042408780711c52299a627c75b0e162fbc38686870e121bd4388867f078611cc0e9852b0c0e3e0c0cd8e911c3905ee0bd8eff00420dec69480712016249c1e183e71e321c2c62e8bef1726008449381112016313a0bdceff00420f0c1bd817b199601c41f3900b124e1c2c0888d8f18ba2fbc5c98947122905ee45b8eff090e0dec6c589b9123a0ef40bd8c869b170dec3ad901d0e161c44386867f0d0e362c5f78109077a321c239848f03a638dc0cd8e919f3a00fa71bc9c50a56391430389ba999331745f78b9291b7350c08488da8f1b1e3484480f303a63a425c6c6231719267e1f68b08916f0164243c05706f6131c03481091a86332424388b7098a25244cf8adb1611332602b837b098e01a4637848700ae0dec26380690212350c53841678222059a243c05706f6131c0348d29090d23f61d783ad0c7e04cc23a448780ae0dec26380690212332402b837b098e01a445b88fd090e247c491899f1bdf2b6c56c499f89620ef44cf4d5b9dd20fb2243c3c307d21c2c38486990dea132c24e83bd021211cc0e98b791b4604445f78c5d1c8a2f1c2434cdb87f230b2243cadb19b62b9c1fc8607090d2de65f78cdd16f230c266dcadb167a2bbc6608ae6967b181c7f08b3c933f0f746ad48fd80ae0dec2638069021211cc0e983bd18de22dc1e188fd133e0f9c3858c5d17de39144d08607167a14ac1d4848f16a610fa47ec10908e631bc0e983bd0eb61c2c5f784b11c8a299c47f88fd0c0e1be42958a6d091e38da5d8c433077122de02b837b098e01a445b8bb11bde336c1df8b129bdf2ec445b8f571e9a27b25d8c05706f6131c0348109199222dc7ab805706f6131c0348109176231bc7a689a71bde27327c1ce4513413d5e7ab88b79f06380c384869900ae0dec2638069021211cc0e988b7119a025463786071c8a2b4c5998a669f07015c1bd84c700d231bc5398adb178e2c2a7abcf4d00ae0dec2638069119a31bc04a8b1315ba006c7998a709e9b015c1bd84c7201201a2798c3df20dd215e1128856970315ac5c04ec3877a351a748c71318661c4460083e1188138de1ee8771086614541dc4b938eb203fe07f8b929aff027c8314c51949629346a08990984b10d48364b3f81f23b0a3acc60718a2309222bc1110c46115a11fc0851805074602c8d41138d05de59f8ae106722b4a089c07b047d01a6038875900d207440bb8112911b0ea47e9417780b233347218a190e120f7421a86990dea11b45c484cb090207dc24e8f82822707440388d7f0eb201a4010806d00b2287c46e88d91bde402c7018a1114321c44384870d0e26249c70684350e561bd43438c330222044c0fb84cb093a151471b8039035a0e744468481144220ac30081770cad38de1e180991312032c01f8ecb01d6064450980f3196630e40e9900498eb1c2c3008c748e4b1c9423a488d8ae6))) (q (q (ReplayFast.packedGroup 6 0x2fcc0e981d511251aae08880710242035c07e8fa90d56328414986d88fe32c2c21a8bc7205e01c457685e783aa2fca284c6210bce310c01d837b0a12179c31084c714da2704354c3bb1575179e284803b0eb61c2c62e86210a3a13141e1837b0a22179c0bd80011bfa271c4a88a731a760f7c1dd864580e2349c07b84291b4a327a0bdcdf902f5179e310851100761d6c3858b410a3a13141e1893d161637f4000805b17ee03ec0e987e515cd142601d875b0e121c0437a86210a3a014c1e1842b1ab6191429f8fb1080e230c000802306fa11446fc849f0bce0c6428486a9023d191621587090e021c2c5a0803b1f623e9c46180010222016c07980fb1d9a2bb2310c03b098e19140108c9d0fe22b7c56d8e0d0c422b623f8c03b0c8a327401084c70eb638041b1870903ee127434c8da302222b6c3f8908b0eb61c2c5a083c306f62c244e081d91dc616a403880f301f6035c3658ae71f92224a3f8c75b0e162d041bd87f114f22c4a322c03b0c8a26e453280250eb61c24380800f004a247c56c81391293417c0e38d44923f10ac7d388c31d8e2b7a322c03b0eb61c2c5a084c706f619144a4894d123e00041b1849d156a29c428b821b1fc52ad63ad870b16820dec53cc1d91dc605ea4a6cb0914da270455a8c34929300ec3ad870b16820dec3f8891f000237f458989c714e62ad4628491f9bc605ea3f8c03b07862c2458590571af119163ad87090e020f0c21586451f62230c0098001022235e44238a708c8b00ec1e18fa71f622c4c0008d788c43145c63f454184022f14090450d978e29e2034c09700d10d2607d85a883a308248418ba1210901a62b2820903ca312c841825319620d241ae8baf0aae0f742fc86448077074401d837b178e01a201dc10f03a2286437c810f03a200ec4c4808d13de0dec0348adb13b908d606e862083a308d47c9803b00b208d40a1807707860f9c385870916821a6437a854103a22b6c6d18e61099612bc0888403093a3d446a089490fe2319a0e8c0590a1a26744e2832f092a0eec0e88b8503a63b8a2a0c23507860f9c38486f50d321c2c5a0803b00b203d42a08adb1712368c73084cb0222127448f89bb1d8a270248fc40303ee03d40a1807700b23b8c0e98893086a319c817892b0fe30b2c3f883ff1bda322c2464893a02a2b9a2a0c3c307ce1c2c5a080f50a8226744dd832f0e1f2ba44e3454187860f9c3858b4101ea050c03b808d11fe299c0828e1f1d9634046ce450d811a3504538438594da02344e0423580a60f0c1b58385004208d40088dbf07ce1c2438686990dea002c3438e870b861d8a11ac03b00b20dec0388adb178e08d44e044af93823504584438580760dec0388059095e15046df8e6f03a6326c15d8c3d01f60e1215dc1db0a1a3fec15d45418a8202340478f391381150611a899c8a1b076c53680ed14cd12be1bd80710446037c7d886f900262e4445f899d1a2e01344e342bb95ce023c15d438586f63e4c038808f00360f0c1f3870d0d0e304c0c88385092a0eec2864385811e2bac15dc3511ffe3f7a025c6231b5500ee087803b142200ec0258adf00760aec48f89b88577014c01d836b00b2350456e850318163fa4569428d857612bc282852482630aec1c2403b80b204c40258893129a380c384869916661c2c5a0810f06f600ec1468d41073a29c4012804d16123d1c0388ea10e1d0a3626289c5117e138c76f89ba8077131470187090e161c3434386f50e221cac1e1836b06f6006c0088f930df236fc3af8ce71276387401d8071032208ac210849d03aa074c0298ca70776125478283ff0802377c2b6828d0cb6196421d8540994f2c240768880987b1be461e8a6c929b380c3858bef00a60f0c1b581d91eca3e1421d85a8912701644a6895111262c4c0e88dbf03aa138c576489387860dec0ec8d7900023ec44498b0a9233181c48c8c0a91eb101c3ea404d809a23d2627c9851a8227f247ac3c307ce1c241b58f8f1f6104c61bd80690096016408783c307ce1c2437a8131143a35044c48f0313b904c60878bc71bb5012e47a8131189e012a628cd3b00e1313e02c83c306f60f9c3858b41123e26e469b8d4100e22b747718e2f03a6086c80a491f86f63e4c37c8071178e2b62025c13100962992098c8f50262247a61acd3700e104c602c83c306f604c469b8d4100e20f9c3858b411bc600047d88ab516123b8c7508880956b0764771413187c22ad409883bb094a074c6df8d4b138104c61e1837b026227044e281d911272fcc0bd4131821e0dec7c9889300e22c240988552956b0f0c37c8fb107ce00043848d790dea1c0461a89c4923f23d4025810f078601641f3870b1682247c5368c3d133a0e745e38ab4987b0dec7c9817a923f1be47d8899d000235047428a7091eb012c47a83e106f601a408783c307ce1c2437a8701123e27765e38a18923f10ac78188c31312044461e48f5821e27ba477c39d10fd115e3a58457108d23860128f4a91270f0c112c0111af1012e02c804b044a2b6c1ce806d021e2b641ee8e430e121a6437a8bc7086a368c730809d13ba409a425c5bd110918fe07d90408097012c02c42c58a16212a025cadb009608946a0839d0c7e01b408782c5178e2c2231fc1d90c7e07dc3e1463f878607641ce8c310c7e0dec1e181d917e601c45e38b0c8c7f) (ReplayFast.packedGroup 6 0x17c34686f51716132c57e849d07ba146c63c848d1bda3c12251c9370a3a1aec28581e90fc911d6118850b0016074c0ea891119d624dc4428ae488df002c535846f08ea002c111835706f6127e1cf88c888eb0dec354433d81ee3b8c34a86931802318419e8c8488df002c535837b0d520eec1bd846f0a5a321a237c3bb17520f842858b11043642040068ef686770cec4c4444f8cc217b212fc3370c0a174440d825f0cb5112e0cd80f9066a1a22205cd9707710f3674d8ad2870b0dec2df435786ae26fa1bec5b50bde186a1abce7b15ad0cee73d8a108463002c50b40f597ea03d2113c3b708dd066607d8ad282f70b1c6f641478d3234b46d183b3128904661cf80a10f99043e0cc833b046502f62e085c51c2101365e38a268077143c5d840238dc62262005c10f078600ec0058023143a1d6c38587110e1231745f7872b0d321bd402680bd1312006c6ff893b1c3a287c24e8403023227bc76d8e0d1abe04440fb814714310466087800b017a262401d875b009a1c2437a83c31c3a100c49d849d1bfe287c388872b023228641f0817b04222e04510843502723a8423a8b8d142505ee4c48d7514210466087800b023202f6026803b021e002c0118a1d0eb61c2437a87110e561c2c5f78c5d017a089c50c823113de008476d8e0d203a132c08881f7080612740a3c17b0c4618dc51086010caa195c2648147111a148a118c00b021e02341138a19017a008c09c8552844f002c087803b004628743ad87090d3201346af89ef017a0f84380870b18ba131c1e1837b1d1a10ac28b8f710436284c08882c308aa2edc81f86230f2502f601d810f0016008c50e875b0e121bd4388874f143e02f41e68eb9143207dc6cc89ee809b043c005837b00e22774087800b009a046637c8988816f26242638a11036a026c0cd87a2809b00ec087800b004628743ad87090dea1c44395870b17de236446e804d143e046450c8d3b13de008476d8e0d203a132c0888315016e07dc201849d094605ec31186371442180432a86570992174c29586d9044e316a08cc10f001601341c28a1e809b00ec087800b004628743ad87090dea02f475c8a191a7627ba011c00b021e01340118c431431008e026850b021e002c46c88dd00760f0c1f687110e121cac34c86f506ae2884118802313123a1c70e8197033a066c24e84cd081628446e7856513de2acc6d1811d089e1b6432c86550dda181419f40238462002c0878357144200ec1f6870d0e0a1c2438086f50d3210ac46c88dd07860dec22580711abe27bc0468a11033206547d884070ba2230c011837d08a2109408c867d093e1894284c3fd07f61cf2118c00b021e0fb438486f504623c0c4c442318076002c087835714420fb438487010d321c44600842b009a142c26383c306f6112c0388d5f13de023401283e114220cf411881f716fa044422a86230342157a225c00b021e01341c2cd3706c72b6c4f7435787da1c2437a8f030016043c4c4804d0ac60fb4384850b0016043c1ab89ef00422a721abc04d0ac60fb4384870108560f0c470404d821e002c01d8a1f1bfa00844f7804d14320afe1ef8c24809b043c005804d143d0aee2468dec85231444134c1e91d29098e1dd850b03d20afa0bdc3dd08ea0edc2af4115865a401a061c997011a27fa05ec75b0e121bd4388874f078612842818dfd1a66151c2258006801700ec06180bd1f26004400d805307860dac37c83e71ade1c2406680c90d32002c673893b1c02368c0cb85c304d102f601d80c30ebe03cc6df81d30022197c6ff837b1f2601c408a817b0df22f1c56c80bd14d905ee061837b1f2601c45e380c3002200ec6df865f06f63e4c03886f915b20aec584411594e61be45988b0a8187045428483570186159428587bd02f50456284835701861594285817b00da245c7218adb0e1224f40f28c4b21060b2c34c86f51a5a05d46d18e61076633ec088840301d637b413140c3807605ec64e89c71c861c2437a8e6108061a646d181110186132c2518b8903ee1c2c5a08adb161625444a7894b06ae1424036891704460dec5e380711dc6074c77e8115027605c4149829086af00ec0bd8e430e121bd426584a30d322e246d18315193a142411182010d8a1ab40bd8e430e121a645c48da3062a1bd473080b706c60e141ab8121028610d437a8e6108061a646d1811107ba1c921b1c38506ae00ec0bd8c9d004214241118b091c863b6c706870b203a0d8c05b83151682128c1008ae90d8a2b9c35680f502410e1656d817a86af00ec0bd8c9d06f62c4c7218adb1db61c2c5858111168210d45e3902f00e203d4576417b8a1205ec3108357070a310c2848357070a0f0c1f3870b16820dec322817b0c422f1c0388ee301ea074c355808d1d4226ea355cfd914cd05ee28483c300760d5c1c2837b1bfa00040bd435780760f0c28483e70e121c043858b4106f63ec42038fa71e4a004c00086210222016c6fc80f301f601c460b899d14ce025c1ab8a6e8c8b2cac4e24621938e023453945098076188428e850913720eec3228a65193a2b6c53d8ade8c8b00ec1e183e70e161c243808c5d004a0eec491851d098a0dec288891f15b234ec1ef86448a13188401d83c306f61d6c38486990a123274700901d1b4607dc0fc81fb0b8a044405b8adb0fe2310c49c89c10d56)) (q (ReplayFast.packedGroup 6 0xb6443342d590ba0b5442f43018b6a2f52173cf4901d50b8645588a70ca221c216ec30105c2219416e887485c30b9c170885e8603210c42982df10890b6e430884905ce220a0f8c0af1d3e31c2025cf351aa6306a021c04b03e2010a16bc47b0f450b4e1fc82a58a5a0fb20f8c1f10095018e3d388191046018c40082d705a60b6c4108829107a0a9418043fb813e412a034c43d0f41010e034804311b50c6e5df898308e509b60818bfc80d328bc025c04b00d22bc40218a1704da1b1c1ab81b50636026c1fd80f7153e2f1c3d3856308f21e8a1fdc043009626fc18d8a6b04da01a457886c706ae16c450b431b8096010c13680690eb62bc2162c125108d0a16784805884db012c0348af107b2147435d850e82db1a4c630816c84c7192c23c41478062305a05bcad903aa2b9a025c04300d202dc4de83d900960eec3638059188627041f682630136051c2b189c908f22c3c3ed4263808602dc03489bd00961d6a0b3c26d1109012e1ec856518862704215804b133a390c0a3c3bb117e1474262850b0e163174205853306f102de0218069028e28540b3826308920a14508809b0d8e01640da8e7b016e1e9c2b18478850b0f6446f851d098a142c2b283bb0509098e0348a150086098c2b185650ac22884508809b00b206d473d866284c728644f7801507b2142c1dd86c70cc2390c38486991cb607dc1628dab14422c3c18d416780d2051c50a83d90086142c0b3842b009628441f686ab0e221c3402c81b51cf619fc343866882cf01a40a38a15008628644718a19077611a20a3c0690022059c0a38ad504c629a41e48ed90cb20162131c14702ce01a46218af3078a24bc008851d098a2fdc0e985c5094a098a0a3c06902ce051c53483c9002a00446218af30baa01c41dd8bf71c8639d40e9870b018a346462e83fb195d051e0b380110086051a0b3c0110a3a1314021850b0cbe1cac04d875f078a1b1c02c83ed1bce2fdc38587090e1a074c5a086990d0e326c07980fb0e7a059c73d8ed9007e23fc062884a82cf0f140088bf703a611245328a99077639d44b48db1018a059a3afc6c700b2310c56c8ed914d91cae32f872a8eb70f643a8c21b0e4b385439280a08e7b299c76c8ad28e57086c0218e15096e049405047258062346a234c56507b208445d484b708d236aa299c53307f70fe41fd46d788ba11f2355c3c500620f6425a8e57072a188c2018e0e8d130ea422846699a4e19a410d86888d53100c228468987b200c425b8e9907ea0e5441a849d0f711a0e01883d9120620b441585511d3119a605087730f46116c23d404b878a00c42b28211182a12dc830804a8cc70eec2e88b0f0f51198636383d90a16391c28e84c513f6292c00a8e430e121a6472d81f70ab2156c25d863d1bda35a46c98f048cbf0f6428e84c50a1f0eec28585651c8e0a162058d20828f142c1f085650a3a13140a3850f00e203dc693878b08520a120a3c51d098a051a32dcde700e119666dd84a483a300542ea404383a2010a32bc3f90d6e2a82021c0431a821aa22e1ce190b85010e02181d187b2142c0e846218d262eac630868d0e0203dc08b83d30cae3d4a0e8c02b077630240e8461181ee0f247218f131c45179e72181171c45113e81584f10ce5074678e83991a4e22c46cb40439a8201a45788eff00d229a41e4804315aa0744038850b142a179c57181e9125e147426287e4863b0cd47ae40438aca08240f290831a3a32c40ba8baf0aae0f747968cfb064a1b5c308844f0cc61974310824f0086011418e86e30fdd195e40b8f2483a3343c0e8465584d606ca322ca6703aa2992310c5650412079412945c595aa0754571426983aa3c6a0e8cd4103a209a41cc80350b8a035c13b81b31e4117b605d85d39e4206cc13e84168b8b0eec77c83990056306c1ec88b107e200d46a080d71e4206cc13e8cd1082d09a60348af1188601a40e8892f0b8a01a428e84c50a162b545348af307da1c2c5a08edf15c609a40e987e484d31c2c5a08edf15c61eec0fb82688b8b01a450a45c38732338c6528035171d074614080971a8234240e84581878a0f2454241d18aca0eec285820903ca312c6758d1904a632c40ba81d10cc6155a296c70b18ba3fb21fec53307f717fc7f6423187fa0fec2c0406980d23444118450f87c2391c68b4231846240242878a5f046308c4287852c8b7f12c46f6455381361f32296c00b137e002c0348561092a142c1dd878b06f212942da81d318461a3437a893309622af47818afc8a570494365450f9a8201a2251c0fd194111d6099875088df0434572438582022f32025c3e1022201e40258454828f0eec2878c8680d311bc1c284a300d20dec1dd8c8701be11d429580fd0aca142c00581470d1a1a0c1dd89bf126e00446118beb1b2e016c0e980c501de03ec68c80a905ea2b92295c3bb1a9600841e7800b137e2a7c3348afc88eb0dec1dd8c8701be0f3c005895b13960d5c6cb80110b623cac66f40698776352c237838508ea0dec034800b0aa6333454f44a3870a14ac29684a28aa7002c57e45479a0a2592296c00b0a5a341450b452d80da259450b452b8946002c2f88a168a1f15941f0850b1c8e0eec20544a3801611bc56b438588de002c23a838514d511d60058ad688df3bfc23a846f04620eec28e800b0d7624dc2518ae501f6) (ReplayFast.packedGroup 6 0xb641ce830f90fa0be62038af085b3106c13e8b9c83bb07141ce808b0f99071623d88ee837f076450b40c181822b62023c0470ffa107c2108895179622ca060cb0905f2030416c81dd036a01641a3830f010e20b41cf882d09862b9c0eb8063103207140df81c3103e0e2458581fd14d90e261ec85590712003a1a7cc0b01f60bfe1d185a885f3030457e8a191bf62702060c2d91a522bf416c81dd16120be453683c903e600ac1cc8c53075a0ebc607838f018228640ec8d8b109a03cc4e842f980161d8457942d995fa0b640ee82ff05f10d1e0da830f0f4d0bfe17f81b5061e0c4623d8838861f1ce44e042ff877a314c0f942f985b22bf400581dd169a23ec4f38ac905e339ec73542d985b20b960508f7485b30b6457e42e1873239941ed81a712050b660f982d387323da215bc0bb06ed077656c81dd16110a5e1de809104f1077614b81dd15fa07cc1cb8b7b091e0adc1f742d1872e12d41ec8af518e50ade38584c317de3e84573429796120adc57e8297072e154c0d48a1905a20f1c6bc801113810b466fd89ea856f2bf414b800b13b637ec51c429796122bf40ee82970ec2386453683c914322c2c0ec871e84771c4411d870883bb077456c42a3920a113214bc1f315f9077614b82b115fa077414b82b705450b3e0fe8fb8856f0e6c7b442b1813e3dd2151c071046e002c5a78e291de50a5e57e81dd00ee07cc586827b877a0f6c1cb8e7116f600c41c884b31cda16042f783f1097206a41a3847b082e19ec722859e83bb2b640ee8b0884f3367470c85d51df108ee2f1844c83e7002c57941dd84562bf40f981a903b908ae23d856083e72c2c5508a19078e3c5a0eec071001628e40dcc1d902f330a4771401d83b2140c0fe83d50e7e17a45cf854b16662bfc770854902f2120c00e831919f1069e75880c08297098c021864b034e0d3c0a586271155069e067830f0c4e010c0ee414b861e033e13181a7019e12546a085ff02961f640dc81f3014106e6021864b034e2f9c067814b092a17fc0dc81f385a63cba0dcc0431156189c13c87d9001618942ff81b90d8e28f435d8b348373192c11d8ef1172e0ad40f4822a82bf0eec78e85d520e1033e13180430c96069c5f3814b03ba1f6431380cf02be06e40f982ff0bb5057e0218091036a20e42e48ade819f010c0ee86270c96069c5f3814b019e057c0dcc6c106ca0b64558415f8c96185c2ec82e105fe20340abcaa701ee287a067c0430296069c3258be700161f640ee86250c4e0a5c0a186290b8216440dc80390116252c77788a705c2055c0af827b1e5220543fc84bf10b602cc15188a51cfa1a9406741b98c963bbc45382e102ae057c13d81b9102a1fe425f883901660a8c45284cd02f212b44c08cf8852f192c30b85d904770b3445382e105f20bc40ab815f10c621a440a87f9052e168c18841a7834e08ea149c00b15a908ee325804308f2192c45481dd047619345e188a684f3002c3638b1a834f14443c5414b9a22069c32580430296189c23f81dc8297069c149864b008609e45f3847f0fb217fc28e84c50c96052c170824310a23bd44318aed05ca1fea0a5c59117d217fc2e38bdd0b562f5c233859d10c60adc43885f30ff221a4167814b156d09e602181a70c9611fc32581dd0476188c28582b104f214d20eec64b11563e6c5f381dc8477192c11d41a783ca069a13cc64b0fb2090c11dc50f03bb09e46e541a780860a4c1dd864b034e16640a184790446192c28e88510fb234845f185f310d2420411d823910e220e4168829903b916661dd8f268417082c67b434f8bea2f9c3c542938c96010c0f78293069e189c23f8640869f0a4c1dd864b008607bc0d3847d0f0a1e1c1a78ce50a0241ca1a7c7d903de192c2ed834f047614d428582f1210114d62cc8bd7093214d22edc8ab0c9621c428782e10c9e185c2ed82b70ff22a9c0a5c14b0ff50a4e68880430776192c0f781a70cc211e430b8351028607bc16682230c96147417085db05260772320c64b0d5622ac1968be71a16372c5ed824e8bef17d432085f70771153638887090e9e1c042a642d985b22ada377c6a907dd1b061b2817710e11aa61ed80310c4e0f1438486a91c9e1c040fb849d096e38e41ca46a987b600c41e886270e221c24727874f0e021274641839507521aa235dc0fb0ff51aae4558f9b10e116c60888fa8867f18142d8430f80862c0a0eec87110a222ac187833f0dde1b040ee46698136198e0da83570f4d19861dd81ef1e4d197e74083a11b91191e23c82e084f3191c32082790b0a176a1dac3ad076919667ac8f6a8ca70ecc60e4651886624822e4ce7b138d0a76329829c8603172418045818b9a2cba0bec8d502f9052614d814884170a0c105420f8ad6083a11bc3c30b0105fe11b817e8c3710c46b5454d87a21532004c055001105f675d8bb4805300a40be44e38f92138a2eac36f1f7d082e145820a8b5f0e642d745b181f63a022c8c5870b22186a2b2c47910fd158e40e8857104d158604e87d88a6701c455c41998332288a296c3d9005611a401a80dd009d142e453850b115108ae4388851045620e2294c4030e59143e45588a90c9e21c2285c64d1155012e01a804a843f04dc10f44a590ee2504456864f10e511a62e68f5485bf3d2407742d9866e21c216ac2d50a5221aa16ac2d505be))))) (q (q (q (ReplayFast.packedGroup 6 0x168415081930eba12b20f3c3f90d6e03cc0f343259e5e0fe423d87870f0a228c152851f20e50af60608023000e0714005822b137a01c41f687111802002c73d8f8d05373914571422b8046002c0608007038a130c1f6870b18ba2fbc10ccf6f15c5000e001800520e507160e282b1000e030401184c304320e5c73882d11ce20fe45bd848f07da1adc38580f318ba2fbc2398f6f03a640845764219885606d426183c507da1c2c388870918ba2fbc6008f6f079a1dfc3be88390f4e1b6c71f815d02c205640b185010a0e11cc40087eb102220a40e9829b061a0d0c11686eb03ee1b7c3b482bd0c5a208c41f85f903860c943248389119107160038023018235c463781c504f60e5c23e887e838b31bc01883c5036a11ec3c2878707ca20e438587091c661c0421585031e961722003c02306b60be4003822b018210ac01181c5073200ac1ad83c51cca240c201849d07da1c24380821908ae287a1adc007004603041e281d906b62fcc038435b838a0304011800703b2014c1e2842b17e60fb46bc870b0e1200145a08e3f1dbe2a9c54d8ecb1c320ebc62942f980162852003c0c10046071400382f906c6030401181c505f20d6c50a400786b60be404580250856300c1f687090dea28545b68007143d0e8e06b8b3d07f232ba1adc2f9078a1d844f7814900aa38641f58a1f0e12140c00483a720e50cee79b82b685f30f140ec82f906530fac3858b4100be0616079800b125e24b476f8ae305863c7c16386cb08020ffc2ce8ba31c4e048c5db8c7b03090be6015878f029238641e283eb0e1635e40028b4100a610ac76f8f6515da254478f800f058e05d46f641c5838a0b92112c66f0da9071601180c1038a002c50a8225072e0fb438887cd10fe1d3c04d81590352240c25b849d03ee35ec50f429f9cda3ed425b4225836a0cec3d3809b105a0e7c1ed80310efa1dfc41c8e99043610ac7b28a1e838b07141e283eb1af21c2c384800116821a6476f89bb058614ac3658d59133907161e28224837b19ec1948678823300ac1f8866b001d018e08484728047008c5804045875a3be2019c5bd05cd008e0228023036a0d5c01981190746130c5728607107a2f4479785b500c504660e28023008a00cc334803107b606fc33481b506ae206408c8e99037a003a0e2c023008a0d5c24f40638dc2018a0d0c0fb18910116011814900890636048815a82930e640158c53075a0e3c607818d02920fc4086837682932dcc2e94045806634a402240af8b96171c0e28976808b02bc0198023018206fc16c8045034207d457880390b2a035c582835500b20be449a893114d610ac3fb886f106e33b414f8149061a065408d8bd8808b011447a8af0838b2284264889e83430be442740af8066008c05783770342035c37180c1087a133c0e241a18066035c0118e17018202bc1bb86e3006607143a6818303660a9c81e40af8046030405785970b0e121420a81a1089a1fd41ad444d804606840578597082a121401980c106b610f6155903c86b7411c0e2cd831689068601980d7004600cc81e82a7005206ca057c0230066334c24d85bb01ae02ba019c023006611ec08cc1b506ae20e2019c033077a008c629811882b70ef477c8f1d0b86175203dc07b02b5046601980c11eea021454f842b15e2367c5354033804600cc050866280670b4c0118033023104362c48d388067030423d810d00661582086c47b0dc6043482a8a36821b1b8c1fc847b03b222641cd84070a6500ce0118a17018200cc1f080250436145c0d085588067014c0df842b08f61bcc44887871606140c2f58df70d1a10f402f4023818207140198023072e39c422682d1072e39c41fc8b7b092e124424789bf18de0434215847303a629ac1e9835b12fe25f42618ae502621c6434c896902220b9a1adc00920d1043621580f3021a2b940eb860706b511366bf847b087e39143608ac6887f35c413d41318856181c21f4023806607140608023026224cc57889371e0610ac37f8e8f0d460424637811114d6130c6618b03185a12c420082e685bf0b2c16f4131898e276421584c315ca181c63789a300aa04c438c8cdb087d008e01981c50182008c5788a9f1e061bdc62e8e8d1ecd008e4ec840708f61134233848f00463cba233c9d9080e3784371836f112d113673886e310f50e8e0e981d708de11ca1cdc42b1ced00ce0198a1684330f44380870308a632d46bd4033889a0e6c0e280c108ce31a43468053072e11fc04d83a3090633641ec80350dd20b4425a85cd0b3600cc33786d519022f0410c80d10bae3bac057448398d21a4c5d5868d0d322a3c215896904aa04447d48ae488ff31a434a874f072e240c0d4849d16060f6c6bd81f70e49119e0e289be889b071417243a38a061dec2f5439b838a03044df8af1052e285a098c7010dea1a6420383cb08563c1c71a845108a6141c28289e50c460c64316874b0ede268c3978021171207e409842979e0231a20e2c39d038a0e6c14b8f6887370714694839d038a39c406086e308f62264051839b080e14cc08b8e451ebe2b921cdc40715050e4605f8f70838b071450b4347873a07747908347017632247f983ad09b636721a3cef906ee0eb46558c0e83bb00ac1ce84f109d242446ce41c5838a035c1a38e1903ba23c40c88a6b0bd22c0a1a3c0c1038a) (q (ReplayFast.packedGroup 6 0x2ba134c26915d5037625c81af01ba3c82137c1d7069d011e5e38046846b2ccc578412988ee04a406b8fcc83bb077470b422b95ca0764113cc0b075206820dec0d71d4906ee31b8477079e034c02f81110d1a089c3094185830a017a0c5cbf11f0d061634686990d2a1d1c7c38a8d16662d1a023c0731a1e01cc02181870316011c0398d41008606145148a2d144e3e9c511418580e60b6402380430316147426281bb0016380c38481bd1a2a061210bc3bb07f20dbc1fe418581ae27d479987cd0f121f54009841f0842061464c41bd8d3223a404589f51e662bfc00981111e3e03f4007840102ea0b9a0ddc00b1479062e0238a16830f035c0c3404780e6010c06b8187008e062c56a800b008d062e0c5800b0086035c0c38af283170f1402180d7030e0b641f5870b0e122d0434c827b015e022c7a38a810f121f54210841f030b1f8c27c87d0815f002c53481fd172a0614703404780a601cc0238b1d08562c740218b2307a2350458f80d7030e377458b82d906d6101c69f86f70df61b7439484510a86227c0c58858808f01cc6a0804301ae061c16c80af16ba2d0c5ac84a10d3a2a2c0458f47150206ec023889e815f01cc0578b04830f0eec6a083991df23c74790802b07fe124c5ba83931b660a2c2f640af81ae0eec6a08043207a0aac0578ce31e3a3c841158dae815f0b646a08f1f07fe100447b80fd08560eec187836f015e101c4b18d2f030d02be405889d01f602bc5728d31120d061e1dd8f1f07f210041ff8bad1a6203ec5728615058e22ba0b3c3c9152504c65238a370d3a290a069c8d100bd01ce003807315b903060038073164228ac0988aaf01820f140698de71399034e039800702622c840058b1901be2b8423d8399037a002c58c8399120600ac4ae800f02ce061c24582c7020a389c6f680d3167106f604e87ca82cf002c58c81490056003c1cc8903030e0d1c5fd8659042e0d7c0de413180e6001c59080df15c203040988a2b078a257411a89cd00220f9c3858bf71682074c64d80f301f62bac1aa82c31d960c0c1db8166846b00ac1cc80d7009e31b407e903d0b7a0a9c11a826e82632c840058b1880e701cc1388131000e03041ad82bd078a0f9c3858c5d1b290af623d83c500e200c421583e70e121e1438082bd1e962ac2158c33b0c0e3e5a039c073026203040038271074e11ec158839910fd0b9681082e50d6d0e9e0058a7500e2254c4aa801f1f2d01ce0988271000e03044ac8957155229dc7b3801f87a610ac746801f0e32140c720401f822e10ac74680f90e321c8c34c87011c8230cc6a88eb300e61154283814f003e386c18b855c82630304003813104e10d0e30387e086770fb43858bef18ba10ac22182a501e60fe42398f2f03a631da098cad707da1c2c62e842b09862b4c303813108860b960e9907882632fbc62e8607121604c2169c39705a239c2138c27105ca001c1ad827105a60a4a001c0f7078a2fcc6e487fb0a42000a138c00704e22842182c5fd060909c619d835b01820d0c0038f4301362b841aa8143137200442158053078a0b345fb80bd0f8a1dec1389073123a1bb428385050a4208c4152433b800e2b841a1833b06b50e260058a2286770e24149814904f3338c01583991c3209e41d6833b071d0e261498235829238641a3822b81ae08aa014c10b01ae0b645d18e27005231ec64782348687001c1a180c086c7172c1c94343942238bc1a18ad286b7001c56b434388560682192c6070d750af63c38f64803b30043a7869900390a866e687b4853b002c534427b80162be20e8c00b13e9058e075832301a605020b0cdd907dd047e7148ae28047002c5714007823e001c011815b80162bda08fc11f02b60304011800712f2047c0b08163056211ec4bc827b15a2064e72286c082c70e5c7388c6f07f22dec24884970d6e0fb4079870b0e121c346638c5d0d321c141ff8163119e0b7c645416387f23fb41688397098e064c3c0878310fe41cc0ac81630bca204c43682e3053a222421286671f49064e54b8cc316d50586003816108f606d4725883882c3008c00380c1023e07440da8e4b032620e40b0815902c61fac408882900b21df43bf83ef0e2219fc3858c5d05420fe41b7883b20e60a9417185e50b4a182459d42a19e5e20cc247842309ad074672588c8823f0744169811e8433137c60741d1823e074470c83990072008c00380c10ec208646278a5507de1c2434c8aff02223ea40fa8dcd109908ae1aa810b045605647d4422b8cf2340c195816884331d8470c81e787da1c2c3848b1314e22d0434c8aff1dbe04447d48aea83a3052408fc11f05c9071600881d0823f008c00380c1078a0fac3858b41023e2bac76f8a1c823f047c1cb8f430aa5047e0038023023e03041e283eb0e162d045758edf132a294c0cd81b503ea373440c411f800e047c04d8193836a392c3d3411f85ca0b34003814300da06d472588390f4e05840ac81630fd6204441480b3061a2cec37586a7023d001e0c980070046030472283ed0e162fbc62e800b0431064e003819302b7056c04882d283270714003802301820af4115807107da1c2c5f78c5d001601dc2158b93064a079c0c989bc83cf125c248800b07f2079c35b896101e61dd20c9c00b098e39c427784f309ba11ec3c38785114e20e445288911eca) (ReplayFast.packedGroup 6 0x3032096c0fb1e2a326a094c0fb18a9049e2fe83b882270b0c08280e91c4e30ba078cfcf086a03c206ec1e905220b0c08280e903120c9a06ac1e708fa1f62057c3650c3a201a03dc025022601ec02440919f0e07f43a486cf0dc9022e325856700e5012e01281391292003a023c3d71b6a3222014c0f9005101160ea81d7148900a608b869f210d009e025804501aa0244014802707122892013c04b01aa009c0148045024d00a6014804700960114149404795ae00a60258d4101aa00a4023808b025215e2045c04b008a009c0058d41154600a469d839d008e159c0ad800b14d2002c1e48c3115f5009e013804b008a2bc2013c0291a7629ac014802701aa042c06b804b073a350402380370af224dc1aa847702d204b409981af1c4e3882013c047009600a41ee80d50216035c01b89370ca2009c24b80ab07fe0dc4503402780960e741bb83ff1b3a0ec4023802907ba0f3c01080d51a8202440c68037004e06442728cd703ee157c31e85be804f042c06b804f004e389c47e8e208053012c02280d5012200a409883890262012c6a080d5012200a402280dd008e022c00580ae8263012c6a0804501aa0244023808b01ba00a4149829d00162a8c1158af30016002457c4029809603540238045073a00dc49b8028824f024417c40dd808e012c2b38479008a0e7406a80d702160b6450d87ee815f28e44fa8a3b001228f2025c0d50216035c02381e706aa037423b8169015e00ac1cc83d71e420e3c0ee846b0cea1854025857681bb02bc0a48043024d02be06e80d501220be40578047030e15dc06e8127052502be02381870aee049c06e8047030e15dc1538047030e15dc06a81e701ba002c30a86f315f20fbc385870916821a6409880ae830f035402381e70086012c0c3829301b9012e01583d908d2012a0c3cd3701ba010c02381e7195a08dc0058aa30651012e1ec8c0f0976153c1cc802b18360d5401b81491dce11dc20783af08e2183423a804b1b5a0ad429640dd808e061c2bb80dd024e2bc20c3c0d5030e2bf41ee804703ce18dc23b804301ba0d5401b893715e200ac1cc8c1b18a6303c20783af097611d430681d10a59061e02180dd08920524578413183d22cdc2ca86550611037606a804703ce04041aa80dd0aee18540f48f608123024403240dd9a6e035402381e701ba04a457e40dd81aa3ea40888fe719da29aa06acd1501aa0374022cd411c32011206ec0d5008e03742bb812787763c7424980d71e42062c0c340dd824e035669480d515ae0b3c0058a23033217142d440d582620e64015826f037601161cc8047006e15dc2bc81851e42035402285cb09b2037478e8377075a0ebc6448e51017501161cc802b181e3fcc29c804484df04c4093c399005600d470c812684770f5c28d423581f6075402f86950d261d1c5d582ec83a3077433a41bb9a820eec78e80d7030e124c027818b87ae2dd4607418589ca13b460783ad1e3904c6023813103a235042bc81850316010469481bb1a8200e411a89ff1212313a0c5c64b1a820104694800b043208ac0c58b3512be0a8a115c00b16aa28ec0fe87c28317002c1378a3d11ca08ec70141859a5204c46a08185151a08ac4fb4185826235046948185168e08ac51b4185826234a40e88d4115ca0614523818b14890616572888104562d8c07d8184846b002c1378a8683a304c40238567073a035c5e38f1f207a1b8c23c8d1f0fdd06ee0058a7e826304c40dd8d29053a002c571800b142a0f240ea871f04f504c65358047037615dc0e88d0f0261074657281d501f6017c34686990dea08d45a4802116da2f1c5ae41bb9a52010c0dd830f03a234a40058a311476390c3858c5d17de0e8a187c1bb1a52285a0ddc043008206ec0058ae311020d220ddc04315ca220402381e701f6017c34686f5044e010c5468b4703760e4a176c0fb1f4241ac48c42cf87863922155c3c714f9059e1e2816684d30f246bc826884e33ccc50f400987920fb421580090e1101760ec801d00b908666268aeb03b228c2045c0250116035c27b41f383ee0a420f3c57d008615ea00ec695003a1a320dfc10b1ec106360df8b00808f011c0c683bb1e3a010c06b81871e420f5c10c414b83aa14c2023c04715aa002c56b8047831a052c0f38d3b008e033c69d81f283cf079c14e814a83cf0634021814b1a1e002c13d8a15079201b4138414b831a011c5e3814b15f906361558add008e0bb4187818d0556079a15ec399059d079e3b08039057a386450e8bc703cd0af61cc805901ae0af44e141e783ce12ba187c2ed0556056a167cbbb057b077479042ab9a520aac50882bd0556011c32582cf073218041ad8e1915be035c4e7830f1c5d0b3e15e82ab05250af656b82ab85560af4023860105f21d841cc89ef07920f94388874f06b6386450f835f059e0f5c24e8eac86b7192c02c85d111123bbc44542ab808e0764325860106b60aaa1e6c3c9078a27e21d3c1fd0a990d7e8278a19143e07f42a683ea866f174483a83ee85db2b5c1af80910e760ebc06b804700ca192c572861d066e181443c903d05da3dfa1c9cb8b16b50d7e58082bd808e180415e80470c960d6e06b830f82162f1c16384790b7a186445442bd808e2b9430181d7008e192c155c61d03ea2152153c0431a7609ec1e382719c061c2c3848b410d32))) (q (q (ReplayFast.packedGroup 6 0x34740ba892b006504b60968aea823b0e5c1bb83731ad2310423840d9807a047404c80d902f605ac4f7851d078e14fc00a8a0307ce1c2438686990d0e2e540fb81e1032e0d4c7c5824c832f12042ba87d882f70f1c0088df914b207848168e3c82d70e5c3e68e970f95036608e8099007a03644f782cd06f60f1c29f8055002a05ac0f78e030e121a645ca81f703fe3df42408a0320163acc3d987790f96077c35f86bd0e2a1b7c12d87bf0c861f7c2a285430fae375c1c3842d081a1f4a0b5c015141a402c4938f131499036608e83c7002203646fc8a5881b30f1c06c811d078e2e0c34c8bdf03ee3c540d041319b921c240e980f30d322f7c0fb8eaa823b04741e380151c061c2434c85b100dd047647f8f2281b3390c384869903e62f7a01ec11d1afa036408e8be5094e037c01e86f91e72286206cc0df023a35f450a803d8022002c01e84ab15c6380c3858b411936308c07981d3040e3aaa01ec3c70cb6002c01e80d9073e380c3858b41193603cc07d8aeb12c2049407583bb1b2e0dd206cce030e162d0464d80f306a2023c0058125166205ac23c810106a2023c8268125205e03a406c83b3075e0edc160820b110e25aa08ec11d0243002c6c38a14812b332c50a4065812a019208ec3c7002237e408e8071002212ac005892f1e462b8a08ec11d0242056c00589651429048600581211a0a2852090cccb147504761e38de701be01c401e815b1c061c2c5a08c9b01f6002c1cf83bb190e0c2c24983ff023a2f1c573896702f5047629f844907c612641dd800b125e019e698840a807b34440ad4017807a04740988017024241940658a1f077a0224033877301e61ae2090c11d201e2a9a00cc1db0545005e098803d0016419c098803d023a01c4005896d12de00446f280f70d221a4c5a0868718c22eac385819716aa04840658b2d074a30e41f3814d0032005c1868299188a0d020cbcde50d2e03dc5ff83f902d33c141858495073d04c601e811d042204c40cb8031096e3c440b4819f027228620cfc19f00620f1478883e70e1631747468ae91425067e0188f11140505a6108801102d2084425b819f02722a820eec1db044d067e2158157033d065e01e81971afa0be20cec6010ff5065e01e811d032e01c2098c043023a06740188f11143a084408e819d0086068434886931e8a1a1c6308011096e010c09c8acb01ee04c20d0cc9b1846405c2b7419d808601c400581971afa28ea0cbc211002205a607b8de50d221a1c3498c610263032c1d28e63029904766028c9704f5046e1e28f2481570ef42f78bcf17a23cba01ecd87007a04c4055894b0236287a05ec011002a0f247218e3d01661c247538e6908561a640cb819d019202f4037811d18d5046e0d0811b02d1068650f8011002a0f2406f8b1312a2390c5fb8e750e161c240e980c516821a6464d806f01f6044481e8aed0d9632ec17a8d971e7905a600883c91c862fdc384870d0d321a1c4a78762819f2bbc0678ae6815700541e4803d008602ac0d08fd503a605a42b58e430e161c243868b410d321a1c64d8bdf182603ec0fb819120222baa0b4c0150792390c73a870b0e1203145a08699193601bc07980fb02222f1c575847906a205a20d0c0ab007a037c08d81a100b215a47ea80110016076c57183511fae3fd20d0c05901a30774068411b802200541e481431c8638f405987091d520c942158699032e067405e806f02360c5410086c30db222d479189248167004400a83c91c8638f43848e691d521a640cb806f062a02cc2a040ab808600f46c38225143a037c05580df00b20be4068c3d9072e22c40d040ab8086002c00a83c91c7a0fa450a88df03ee1c2c38483d918ba1a6403781110d9632ec07e83af076e10e4128856b0ab6156431c84bd0976034405542519432131c23c8a21161e18042e88b99115a0fe481d861c844b2f1c01e41dd8ad20f741cb8c73096a22c4209840f0cde15545e0863d16e2322c27e41319b0e29cc09889ee834315a41cb8a330449055e0ed81a082630fbc3858b41193603ec16740ab9bda02aa090c6010cbd00f66c38099024204c40ee803d141e390c3858b4102ae326a01ec0150792010c50680111c8639d45fb870b0e121c3406281d316821a643438c9b17be01bc01e80f30ade07dc08881910152183c07441dd84a240d40218a1c826307745398043201e27f2090cd87026204845538251a06a287a090c1311b0e0484038903505f104866c3809902620bb481a8285002200541e48e431c7a406475387091cd207dc0e98191033a065c34c8251049a01bc2b5832d062a02cc10086c30d8a1ab409082a7085602f448d86d885db280c06f82ed0612016446f8a3314410c2632584810fb215a402c42ed802a374c8058111143210d48178a1305b309bc52e8a20854f180419b41319b0e04c44ff900f14c504c615382cd13de00448218c9b03b62d0409842a785b20a9c574904285b30a9c6148c9a859f2ba453342a795d227ca151c1a107422fda137c60506720cda115c0431549078e5448043150d0776530804314c507461cb8b7b092239c41de8c7305a211642c041bb877a06ea072c1e3210636140728c468377078c28b90831b0a0394649419999921c2a0c6c42b1c81062e288837e830f079484041318e1604c41f3414981f63b3c64d41318c0e) (ReplayFast.packedGroup 6 0x12dc83680e707ea359412e40b387b600c468d80638a5600ce0e3800e8033005c019801900c501960218adc8033006418d81d300860ef456e8065195a0dfc570850118ea0fba032cad900860ac456e4033802e00cc031cd7f003100ce00b80190066019456f83e90e162fbc03181d315ba0d0c7c2403391b6006604d80330166284400c900f14b500661e48de7002a00441ec80430a7e037c557890f121a02f4556839718e612d4337840301de2aac21a80190f962b4c22f902e81df0f2421580ef1eed02ce03280331422004405981231bf2296a091c01100ca048c0948e93086a00445578ab109563b2c56941299bf22aaa091c01100ca071455783ed1e36372438481d31c5e03cc34c81468167284403280330166379c52d40b3942200cc059818b00223a4c55540b380ca00cc0e28a98809b1f2c22e855e806700cc091804d0a1a004405986e9001a2f1c28b8043164e3c6c0e98e891c5d02ce29f8143178e02cc5924123942210ac1e283d90286037c091839718e622c42018f770e02065c229412394ca14fc48e80bd00b103be34c8701172a11440fb8f788067026c01980ef009a019409180ed02522b4a091cad901df0194224842b01de0e5c091801107d63724385870901e603ec5a0869915a6308c0e981479d5607dc6918a64824727c45168a2b00aa1ddc7b240ef8aee0304070c2630fb101961e482aa80670eec288837f15b21b1c508803315a607a40704033878a04a200bc01700660192058c0f9033a007a01ec6990079019600589bc8067005c0198d7d002e02c4019803104222df409c8147008603bc57480650752274c2158c0b13d10196091806502ae000c5734123935a055c4da40ef808626444ca8987078a0fac3858c5d1b1902c600b80330162102401940b1816219dc4eb81230a3a0192058c677192e01940a289ad130e26cc02980fb09560014745406587b6404c0e689c4806700cc05881bb00c903961de80e480cb26a41e480ef02b2275c0328dbc82b3332c4db819907cd03be2a389ec816300cc38780b101de26144d089a7028303ec60581db05fd03be4dd83c907d61c2c5a080ee8247265c4f6832513d503be4c480fb00be076c4e240b18086271a019cd87006500f608b803d031900ce06f8033206e00cc0588397020a0b1c7658e1f076610dc1ba88b1191502c605880330a7e0b0c0f08105202a3b2c0748189040a0ecc1db8cc502823cd45b781ce813304041a881e1058606fc18185b7013102c6058803281c30b0c28883851f52073c1d983f5001a3592058c1e105863c8c80a86cb1fca22ea04ccd250c3100ce4c480b1006602644c489bb01c210d44e283d720d9038607d83c701c2269c4da85e713d103861e383eb1eea1c2c2b88c5d138218fc4e440cf80a60f1c7b280051b9100ce0198989016306044dd40678a224112019c033138900f63b38e4c806703f45e383bb0d8e02c420083ff00660dd4249803d01de048c20b8067019e05640aa843d0fdd033e07e8bc701c206dc06740679162019a0dbc35d07760dd407e80b107fe077c297860b04a6095c72c820304fe06da0efc1e51e59033e23c80cf01f61e42077c0eb05ce0ecc45840e18ae23ff201ec49301620ffc20088b905be364a019c0fd01620ffc20083f907762f1c1b780331a4215c401e824501c20df479f40e18766381407785f319d100f62b884f508f21e4407d8aef0fb62752019c8b91316264401e8d31054a349c2ff860500660ed2058cf05055236a4058403d876e0ecc1dd88b9130a262c4c88e4308161c2c5a98f0518ba0a9410b8605006715c44cc4017802e00cc6be8017006600f406f81df01c1049e2fd812683bf00f40198c970a7e404c082820081c303840a283c70a7e404c64b83e70e162d040ef80f3040304d40ffc3db00622cc4007819f1cda0e541cb836883bf326c50287fb1ed9019e1dd849900cd07367a781a181ce41b20cfccf51779038664b83c70a7e00c40078f59202605c40ba8139026a30bc09b817b01c203cc7a7847b2026044464a820707b600c40cf8397120639b420184170b12164c1ff86490c3e0dcc1bb83b109b613640e68671048612945688b690196370a0cfc369072a0f9c201870b0e122d043808c9b1e4a29320bdcd251bda0aa2096c53b0a6e15c467441158d6e29b2019cd87006503661ff8ba480670f1c096803d01b20454019904318a900ce01e80d9025a0454019801109560f1c6fc8a9a806700f406c812d006604564f7809902f6380c3898c330e1a1a1c3858bef002a38340fb8a130c0e3e1450181d301f2032c61c8115007d05ee04c817b143a062e1dd818a82f700541e38e430e121a645ca81f70a7e11ec3e58397143a079468e908106d233fc3eb85450fbd04b606c80df025a05ec0cf80110956299a0cfc015002212ac1e38e431da239d47068dc90e12074c062869900de044407981f7125632ec2de82e7076e05d40e5417b82f627ba0cbc11111cd05ee5098607002a140c1e38e030e161c245f786990a4601bc24781110c0e2f1c65d8a19075e2d4c152416b87fe35a2096c0df025a27bc50e851103ca00541e388df1c061c2434c806f172a33ac08881f71a3a05d40a4cf49197504b606c83c7006604a4533403381be04b40a4801500220f1c7218e750e123724062869901e62f7c03781f70222)) (q (ReplayFast.packedGroup 6 0x39c41f881c50bde322a026c1b1033a039c0548c730dd2004c25a80170446026c1eb839700d20fbc28b87090d3227bc1e48b9503ee01320d8c0a9033a01a450f858f002e0fa43848699198627ba0cec0e701520e5c034801704463d040d4890303ee12740c5c0632006287a0b5cc1f07dd02a6073816b096a005c11181d1072e098413b82830b1600dc03b81b1119a042405484ff02aa33042ee416b82d6062c2618197078e005c76b80e314cd065e00b806307de1c2c62e8bef1ede2bb20c5c0e7072e0ef41ba849107ae0dcc0b580170446027c03b823b0b020e3426c87cc82d7039c73f80771eb20f5c1de839706ea05ac0dd40e780d2005c00580e702fa062c4fa8ed71479062e073812904f60f1c011c4c3004505f6034800b142a051e6378129801614cc005806307de1c2c62e8bef1c8a04765c98ae281cf01a40058ec31429008e01180e380c6005c1f5870b01bb31745f78f6e80d3018c6fd801680c7002c0348063137901a6031815b0016018c0218af900d2018c06e801701c639ec68680871d8201c206ece030e16317424a8b9a80d3018c03480170016037450a80430de6002c11180111bf201c402c8ed9203229a47a185c481bb002c50a80430de6002c008892f1b9203ec2718ae280d3018c034804304f501a600b8ed70016018c15f8a6880c7018c03489c4818312d4337856704020302031c06301ba038e105801681bb01a4031898900860fbc3858b41002e088c76f80dd1375018e03489c500c613141ed8f59032d018e0348063138901f6114884480c7010c363814700c6010c01883db002e088c05080e300f903661e389c681ab066c34140bd8182098c41c40b7802e088c05e407980fe19d2034c06901aa02dc03c80d9002e39ec11183ef0e161c443868c5d18021a1c01f80c500b22c246ba8e45154a2bac18d8caf03a60fe4171823281b3005c0348079016e0ef45388ed71a8e2c4a06ac069077a0e5c5bd80b700f2005c26280d503a2005c5898a7119861a64384899e81ab125c248839706e613141eb823b1162322c2c083f308620e341dc849d0a022c4c3508a70816f005c03c80b700d231bc1788aa4816f01e40348017044631bc1cb8b7b077a00c41ed8f59098a0dcc24481cd01b101e677f806980f201a450e4079816e01a403c80171cf600447548a70817f088c73d8f0a816f005c11183db0ea2005c0348079044615dc00880b702fa001c32583eb1b921c2c0798b411846074c44085a7044639ec0da8b0920662c4a05bc11d00d301e40348017016e010c00a8270816f3b6402c406980f2131403489ef002e00c41ed8e7b031602dc11181b5017e039c03f8130817f005c11181b51cf6018c05ec0a105ad018e0188062816f005c021904f00620f6c05e8f7280d3144400b8223016e026c00b8223008606d473d87a70af600441dd80bf0f3e074c3228a730c2a0f1c29d87ab1b920dbc03440bf9852308a05ec1f7017902de28883db1eb20eec0218017044602dc0f481291e86028406a8615081614ea05bc043031602dc1e383c5161502de021801704460fa480c87090e0202fc05b41319d32158a03cc01700f21b1c50e819d00220f2478d813107d5067650e801104d101e603c8043035229c203cc6c714e201e43638a1d023a05f40088df91e862a9208ecb1300220f1c6fc8bc7154901e600b822300f2010c28b8aeb03520e5c04d89fd1dbe2d0408e8f3b152104760218aeb096a08043e78a9680f301e4363817d042d01e600b84c504460f5c3638aeb043e0e5c1d083c711622a5452a8f410426240c73680110966103c2098583067e028403c8b6b033a047210fc6c7042f005c1118dcd20322872100c3dd0401082e11188da81cf0f6c70a84b7014207ac46980e7210107be09c8772823707bc08d86150ae2113c733420787920f144d24203820636141d78de906463682100c6370ace15520ffc3c7078a2ca20efc6ef00e506de3548ad8833f051457b417d878e3f02096c1db15c504ae2e68362823733fc2d38615060d006628881e50259005e00b8019137102fe36383db00621c940078369072a100c08d81110ee6018c05040b3807a3b5200cc0170526005c00c81b71e1a04ac0db80b301be00c47ac8103017e3e4472a884702f630ba05fc103043e067c13e80bf02f904ae63781b682470f6c0188e15096e054c0958155024506de3ad80b2815b09ac056836d07fe10046f68d9b0bde0c120ccca2d0d52289a059c0b3072e240c2598e6d07b6037c0cc86c7036e0ef45bd8e710b0207362f7851b038b0e5c73883ff12062dec26c84db1cda11ec20b843f00e60d9c6e541b78166066436383971206127473680a11c2a1dcc0fb80bf0b06067c1f780f3036d06660cc80b28377146c645411d88ee0d3408e863b1bda0c0423885ee836f1c2c3888b410e9e326c5168fb91455067625983970af2136423b811d06ea37b431a847083330e5c7ac80df024a239a0a3c3db006202f2059c0b30062051c8148f0d0141051e05983db028e0ef40cc857700e6192c2fb80730c9611f432583bd02062c3c035850b05fa191a0ccc0df1eb20f6c0a381979a8607ac28888d319d62e9a0a3c0b30142051c0acc57700e6192c06a4147816602843b980e3826a0f6c0ff80e320d904a61dd851103d241b46fa8da5116d048e45e8416817b) (ReplayFast.packedGroup 6 0x14015839904f206b4049804f00d2123c7f885230eb217fc03e857314020634528407d800a09e404985030a3a11ec1a387870f0a17ac5288ca315cd01e61d68c0f034e0e3a034c02b0732333a023c00500470f5c6078077073200ac09580050056003c0238368802f002428e8005011a423400b81ff006e0fac039819900462ca40018ab08047001404683eb0a3a06dc0394017800a02340048f99002e140c0028399120612740158e030e221d3c0114017800a023456f8009802e0024111851d000a01a404e806f84f20562034c009002e059c111851d000a0e645bd8e71091e0fe403180731ba218041f281d30e1611cc62e8bb880c700141cc8e7116f600ac2bb818509b2013602780bb1fe5005e00482230a3a001401583db211a00dc0398017078e0f148278acd03b20cf200bc0090a3a088c01b8073000a423402681d9139e005a026c009009900de00283991206399401585771f8600da026c0050732240c24e908d07d61c44384874f0e02287c281854903ee0a7c50c403f8176013a01bc4d9056e013a004c00500ee0024111803f006e027201fc00507320f5c03b802b071e104c6078ce3194a036c09d8b7e8047008c2a440378096001200bca1f17e62a9a004c39900560f5c1c7840f181e04ac1de8b7b1ce212142dc851b0b390016004803f000a04bc5e38009006e002c00289af01ee005a002c03f000a00240348063009a081a031cbc700d1005e00b80371be6018a034c03f000a005c01b80570012088c05080691766081a034c03f0792005c01b806303b200240348179133501a601b8057002e088c05081ee807f01a401f8063002e002401b8d7903b20fac38486990002089c4ce806f02223ea44dd4069802e018c01b81d900122fcc4d5403f801600244de803f000a013601882c4807f005c01b800500ae01a2002c00901b2005c01b806303b20fac3858b4117de017c00283a90876149a002c01700c600dc6bc800500a600247b289c6806f00dc0048988806f0fbc3858c5d17de002403180171ede3e22004c0170016002401f803700f23b64534403f801205f201bc009009a0be2004c01700c637ec03c8017033601f401b804d079a0fa43868687007e0314384869900fe27bc00b8e310222018c28e8223009a026c0438009036a1e8c0e48164810f0384039407f809a01e403f801680fb11240268017044600dc04d80790336002400580630a3a06d405f857703ce14fc32586370f5a021c2a887a501521b4403e40a98e621da4318862b04e615fc2544087809a005c111809b001206d40cd80630a3a02fc2bb81e70c6e1eb4325853f08921e5c18b86310eda1b4c03ec07d08ee1e8a03ec009002e088c03180bf03ce192c28e85770a7e01340da819b00fa1e540ec807f9aea280a03ec1f5059a0c4c3cd82f705e60bbc3d587990f3a0a5412c406984463f2a01bc04d002e01e40cd8009044606d4034807f016e0f6c01880630a3a02f401b81e700fa1d5c1aa821b026101f603c801703360fbc3868687007e03143888c0100c6002411181b501aa3d641ed8031009a1474610832d045a07dc25b81531d3201f409181f51f2239540568bf880ff005c111804d11c501a60048017044606d40cd804d00c614742bb80bd009a005c1118f4103ee013400b82230012018c28e8577017e028403480ed0ead01a600b819b02d501360438079002e066c034804d079238f41f481f90e161c44384870d18021a643438e31007e0ef400b8063019a038c4928929063e0424375847303a608cc5bc8b3a809b021c1de807f009a018c53386070676351c53640878986005c1118da700ff0134243806980d2391400b806307de1c2c62e8bef1f2901a60348078809b013403f8017001609ec70187090d32330c534407f80c601fc026851d0012005c1118577001602fc043853300f2380c3888c01122a0a6a03fc04d04f501e60048058809b013400b82230012018c28e8577017e027c73d81b500f2018c3be877f07de3d9441c870b02ba2fbc239880103a610ec7c24079802e088c00480630a3a15dc05f8197013d01a66ba8016809b018c28e8009002e088c2bb8c6f036a39ec1888c6f0062002400b805900d2380c00b800900c639ec388870d18021a1c01f804d03a6075c239810701962a6a034cd75154d013600b822d004707dc798400980d2008c0058a15009a01a4011807900120e5c25a83d90dd231cc45880130806166c3378a1901de27ba03cc00b00d2008c00481a914290026034804d004601e450c8a1f00c6008c0348017001227ba03cc0690046002c50a8023072e240c24e814703ee039c00b822300c6147402680a90c9601cc7e183db006201a4827812900fe3a642b18078828f008c034818a80f3018c00b80690046013482783eb0e221d3c3858bef072e240c28e82230c9601cc270849d07b600c450f8e4f1f0a3ee431185ff03ee01e2094c01707d61c243808023072e088c050842b1d79039e011804d00d22862054c04d00c6005c111851d0af2159203ec07d1081008e054804d01ce08dc011812881cf0e5c738804d05a20e5c054804d01ce051c0cb8e7107f22dec24782e500c5065e2618196828f005c11183fa81cf059c00b83e90e121a645858cc314d902a60268147077a005c11180630a3a00c41ed8f5918de0e5c6b8838f16f6)))) (q (q (ReplayFast.packedGroup 6 0x38641cc81d31536000c4498a5d057a2bbc2408c58806b050400340098012005a011c001002e001470c8058802f001c005812d069e2b8a004cd090009001e0038ae90001001e00282810002360400380d105f1001e0008043000e0014046800914a62bac50689fd1c86002c13787091476295c1cc83d914ba3bec526400994260004003800500860be41cc802b18360f6460784bb18a60ebc09580350502005c079800900b1005e191817b1e6a03aa004c6070ff6280c16c8a18800f001404b8d0702410006003827b001600241e38007000a0004046802700e2005c01e8a14802f001400b88c10001005e00380050002023400483c7004e01c400b802317e608647178b18802f00040028085177e02340138009198e01ec0e98007078e01c401b80a3002e15dc3a08aea806f0014013807115a632cc58c4023800a009c0388a23146238a451d400980160f1c003800500020234013807120ba00245f981d300462cdc4978112804700140468af7000a009c03880f71fce033a004c001000e00147058a1480030004003827a800300040048023000a009c00cc0d7094609fc1dd8f1f016a03f41b78d250031008e0008009000a009c1a880970776144444381bd14de11e422d846320d900060048007006e0a740008071078e002c011803d8b8a2fca011c071078e002c1f387111802000417c8ae315aa07f419a822f03a609b2000c29d00e20f1c00583e70e121a6483f80231bf200045cf8ad4806f001c0048037053a001c03883c70a3a13140028d41001600f45f98df907ce074c000870920161a6472d81f70a2234740c38ceb00b22b8c4978af302e205d416582c904de37b42ce8afb0c3615c40d1403d800e002c00285f1142900de003807100120a7400285f1078e008c1f38df90e12000434c81f31cb5008e0058e030e1200f481b8a388013001c13d800702b6001c14e8007001201c400280271c061c2c3848699006e074c5f78503001600140138023025a0252011c005004e0d44011809902020b0c71d85ff1d560c0c29181f7091e39341bc8111014a32fa01bce030e1601c45f78f850c0e17fc0058ae300470d440f081be8013008c003800b00122c6c5448b55079238a459a8e451e2e28f2004c00b0046001c0048b19150e0fbc0b0870b0e122d3c5a0869915fe2e7c08880011bc637ac51d4009800e002472280168047008c003800500162a245aa80371b0228f201bc00b000e00dc0018b50806f001c00583c901ea184459a4023801236040024017878e0fac3858bef18ba002c08e4009800e002c53483c707d61c2434c800b05f22fcc6fc8001172a07dc0e98af7202a04b2003c005073201340038057002e011c011800900de027401b807316121bbc5894007800a0e6401f80071a8208f4002803f000e057c00b8047013a371c01f8007000a005c83880230cad001e00b8047004600240028399159628345578acf211a018c1f78007074e298201fc005073200fc026cd41047a00141cc801720e2057c023809d0046059c02683f907d61c2c62e8d4303d603cc35b84470bfe41fc05382db15cd0136011801708f500fe00b80470046002401f8a5500c601cc325847d032500fe0118047002e0024002803f211a00dc0ef8a4c807f008c00b8047000a01bc04e806300e6192c23e86c1007e0ecc02680f319c211ca026c107101900fe1cc8e7116f600ac607838f09be00fa023c023000a005c0048077008e01340348067159d01a6002808d00ce03dc0158399152a2d9c49f83f91df20eb4294838e809b0014011801700ee0134033c39907760dd424c849302be41c4015812b0b5e35040f2811900fe16747f980bb009e08e412481870be6019a026c04d002e0024552404d808e0014046802302ce005c03b804d20e20fe403480f7022901a6002839907760dd424c849301ee00ac09583e71c4604447a48d4d08c10136002808d0046005c0048a71000a02340b383e70e1200f45844047800a008c0498017001201dc1cc802b0256011c5278a0f14aa41c41dd83f906ea124c6f686b701f20b1c51a4047804600140498017011a059c0048077073200ac0958047141a282c6a085af20e2057c1dd83f906ea0fac3858c5d1fda17fc03381e5049201fc02640478046001404980170012011c0af8005073241c46a0802b08f60ffc007887f0cd609245b9804e808f00140468a4d016627f2011c0050046005e00283990056009c04b8c6c8013005c02381670012147403483eb0e1631745f7806f013a14740318073000a0e6473883f900f22e64594406f80de001203cc51d000a0e645bd8063091e3fc40394069802e011c0348079154e000c58540799296001404981670a3a0e6401c8a4f0186283c47c8117016202a451a851907d61c2434c8e4d03ee026c8244069800a011c28e807d00f202b40c08077000a0e64015812b035a013c0348491092e2a6c7a48eca815b060407b8003019e3f9c57340938732024c5bd85d51ce102a64a5816700ee00141cc802b025600e413c81ad0126013c52780c311f203140348117016228d46138497092203cc7878f4902c501f6023851d000a01f403c800504f2024c501407d802e011c0b3851d000a0f9c385870918ba2fbc03e807881370e640ba8eb1075a3b9a03fc3691a7a33f203cc02b073201e4629407d8a06) (q (ReplayFast.packedGroup 6 0x39146928141191602440a3402980da03d404f80911f7a050200ec05500da14fc00c8007013a00742bb802902823b2c21a8086805314fc2bb82cd01220a8200ec01900da001c04e8045003a0e7401481411d9610d4825402983fa14fc03682cd0052000419a809103ea03b40a389790f5e1ec409d817f00a1007607a811902b201e40ec801d1dc501160228039003201b4003809f20c6002202ac01900e1011600c800707aa1b3405b81fd0f8e1daa015c0cb13190086082891303c23b2c81282c7020a0b0c1db8437040a2ddc07481cf051e36e200cc01902fa1b3402e4019801600640be805d01ee06b41ea8d1101e2140c0108077022e01540c680a50d5e359c4784021886a3b2c0ee81408033016400c804500160eec11180df0a7e41c41cc802b1e3a0ffc0958d930776088c06f8020808b006400580670446037c02e8063014a3ae466686ff00ee1a8c28881e5027610d45c48da301ae22140fb811118ce347416581751bda16744798f05012e10442478d351f8a011412740198032131c29f800b073200ac0c29076803303c40be8503014a00640ee816a830b0eb4629405d80ba05f20c0c06d1c8a050410180f91bd604440c0417d801205f41ea81850196251c0a080f9030236240888deb00ed061600380168303355463e417d80163604004416b9fce050202ac36b00aa1c1a0a1ccef19e10176036805c800f01b400390090285017602b805c82cf39140a0414382ce05ac0a1800b02fa06020b5c16b00e10606261814082fb330c34d817997de05be7c380f082d7332c0a1c14300da01720b3c06d028634a402e407b85f601ea0b2c58d05bd05260818ce082370edc32940d782e234f204bc26503e101be2a1845080cf12642008f0480bb001c00b40218476019a00cc3d500aa0dac1d58eb8800f14fc004811d023e001c013807100160594008869b00ba2d040788c2303a607540a0829105862e8c0c48220800f001c00580190282018c791401980220054032806307aa03ec5c3805b02221a3434c8bdf03ee406c0788d1d0a2207940ba8ceb0291001e032806307aa015429f80d7012e00641a8810b000e05bc537807708f20444215811b01e2140c67180a506d61c9c77240198042006407840458ae201142e8806e8043025c06b83d500aa140c67180a500422f1c646807682cb01c4661800a82c7009c005416183b601820aec0710d3a0292022c4d10dfa3ae2000c0010089056e000835682b30004462415380022d8a0a3c00112f505060008ae48267000447541318002291a097c001148904b60008972825300044b8412180022b1208fc001126104760008934823300044c7411580022822086c0011491041e000897e820300044ba40fd80022d8207ac00113c503c60008b0081df00045a340ed80022d6a075c00116c9039e0008ac281c7000459040e18002256206cc00112ad03560008a4081a300045af40cf80022afa061c00113bd02fe0008b5c817b00044f240bb80022c7205bc001155102d60008ac6816700044f040b180022b02057c00112ed02b60008b48815300045a140a780022762052c00115e1026e0008b448133000451b409580022c5a049c00112c501fe0008b4a80fb00044d840798002231a03bc00115f901c60008ad680df0004582406980022c0a032c0011265018e0008936808f0004512403f8002290a01ac00111d9008e0008a6a802f000454f400b800226fa004c001142d001630280ae80072b4c3028ae08003001400580090002010c001804c8017002c00b400380060004011800b002e00d402183ef0e162d0476f8ea115d5000e0008003006a0192011c00b000200d40028043002e008c8468a1c8047009411f8a3a8013002c01a80090001005e01a8023000214fc00b81e2806b001401a8001008600fc023804d80560e6460d8e19009a018a023c04700060014013803500d20e6411a81b9007e3a8454d4069800a00d41cc80010086386428c8003008e00fc034817903a603c47174069800a009c54c4047800a000402180351c3200fc026802b0732306c02380638722105a026c399021a04641bb4047800a00d40018027007e42340238a0307de1c2c5f78c5d1f021012023c005006a00fc8468003142100fe00b8034807b08c43b74035806a00140018027007e01c201ac03505f20014001802700e200f41de800500021e341f7403d8016008c534403787c204e41068dc4806b00140018023000200d4005853d14e900d600183888047008c01a806d002e00f401b803f8372002c0018ad4807b008c01e8e4505f100f617c803700160f24721870b18ba2fbc08f800317262b4a01bc0050006009c038802380da005e000800507b2303c25d8e190732000c01380430b8633541de809c800f025c1a88a6f0216035c0998ed30d09000e0018001000e010c5958004800f008c01b8005002e0e6400083d9181e12ec0218e1919aa0ebc00380f70792390c6bb8e22804700040118003045500de00280170732000401180070006010c2b780050056306c20183d91c322a94396805900862bac1378b0914ba2c5201ac0010086056a011c005012e341c00bc00b0002000c004c04315ed000e0008ae90046000c0038005011a3fac004817914b1000e1e48007001200d40018bf31535000e01a8009000208240038017000a) (ReplayFast.packedGroup 6 0x4c425380988067023405e84a7014d00a6776812080430234005401d819e02fc19780a88033023c6894001806600640008e0b002e41740128ea1020a0b0c765800f08f603a40b883f50226399401a8101012603dc20388088033000472280a10002005c750810508f60112000c071007600740a0801700020064847808520ba00940a083351f76028c5df857700f621c4240847b06c20f7c74e813f0156119401086728033050400e803b002e00040a080f9003202f40a981d700522cfa00cc01901ea075c28187211e1a030a00ccb3f02f21ac2000c0f9025e04c40008f870a061d143908c6301aa006415c905e807701c400e803b1182002201dc069002e0074020800b02822cfc06586b30d0e2d5c02b80cb02822cfc35986870d5e1bd45ab83bf1c56018c05280591e063abc24a8077093a3c141ef803b0575015e36380588083050419a80f90266046401a80a1167e032c03387c10d621acc62e868716ae00fc24a80651be23c1200ec14101f6015c0a0801d03ba038a00ec8810282017c34a868d0d261d1c6308bab00f22cfc751811100fa027c020801d1f02054a00ec09f066a3e1c077806f003a3512037c70100a603b40a5842b1e0e101c037407d81ea3e1c05e407982423e1c073405780e2015c0128c090122050407d81d500be1a4c630868d0dea1a543738017066a0c740a88111018a019c6a0800f009605d403c8101012602bc69f810680f33f6c15c82cb05d237b413340578122050407d81d500be1a4c5d586950cfe021c02b807d014202f419a87c10776144403280788123050407d81d500be1a4c6308087013a024204fc1d500be1a4c630831d022212dc00ec1f7003902763c78f5907b61b1c836846108660b82048c05700fa02843b981110639021e02b80390022028402d86910d261a1c6308087016e30dc06580951f6e0532043c01100b61a4c6308b3f002d0186348868718760292019cf4300660184637800880c305044a18069004e002c00880610956038a030c0fb0022018434a874702dd00ce034803311ae0022032c4950ada3c1483d878a806700cc0a083bb004e019403180710016029407d81d50c5e017c02c868d092a1bd47828f031d5e01dc24e83df0a360aea03cc0a702b6321c059848f1f5500ce02b83db0062009c092872500661b2a036c1d70465015630e836502ee21d2028c14103ae01c2002c0e301ce050419a800501d5006619a860705d500560a0861d06ca181c4034007800e01a402180f100aa01dc028806d0122021c0a0801505a6037437b8f0301490056043814100a201e41de806d007206d40ad8607002a321c1cf8bd1105d005600c8051012201e40368015021211cc0e983d30072056c66b81f7010e145c1ec8e53077a324c0a08607085e06d46168439080237b430f84bb105e0dbc246409180f201c2043c0510986006203cc05119960062036c00b00a234a400c406b8b12232a02ec60703b60584603869307522eac12a405180a201565e3801880a303c402a800900d60174263805100da001c05480bb025a04a41e781d918d21a3c3b586950d1a033406481fb03f21d1c37a827509961cd4146405180f2002402a806b00ba0144634868d0d3225a408880191f520504215815680a3131c1e9809501b20384028407980aa058c00c406d8032009c061406b8012015400c83d9004e01741cb8c7305a222c42cd8cbd091e01ac05d80c303b231a434a874719ba0304068406b85a232f42478c730b360f641cb88b10cde100c25a8019004e0f4c03881d9001631a43b5868d03ee1c042af86230d12370202ec01900aa009c00480710016005463486910d0e056c609405580ee00242158157010d014678186f70dfe2d0434586a31c5901260ed8086803f042c7124019802e0064021801e80571c8c6198b3e805300ac358401f8032007c111806d0092027c83180288057317430380ff071500a600f802902820cd40248051005604ba028c029003e01240a08001044e046459f8db70d6100a600f822300da012404f8901003e0124111806d0052041404f80510f21012600f822300da01241de810300d601540a08c2d1a8e0cd423d814908722f3c07c8805101e1ccc30387ff022e03b202ace450093007c111806d013a01240a08335000203e402a812f1dc61a4c3108c6101da054421a80c519c6017407740558282000419a822300da027430381f50f621ecc33687b68093007c111806d013a04142e18ecb086a11ec3c880f70132333406a402b805603d2010c0db056a012200fc071003e360402a8008803f007c02a812f01ea032c00a83bd000e054c4a3814101f2355c048401f8032007c02a8ec30011007e02a801f01aa030c06980cb0782060200fc0210232056403c8117128e050407c8e8d003e1c6c7ad40219b1201b407c802081a7039406a409797c2017a048cd4701d9021e574814080ab0154078405d81ee0f7477180d30d1a044437a846d1cc23644240405580e201b40ee80218042050200cc069000f001c00c801680a340dc23d40458f2200a607b8008803b03dc19a814a8033007477f801d003201b4003809d008a14fc0058d4102be016400c815c803b007402a83bd008a0064003802900a223ec081847303a6059c0fe83350122226c0774051877a0e746ce8e7107fe01b408189130206))) (q (q (ReplayFast.packedGroup 6 0x9c14b80768077018c2b380448067075c07c8607167e0e2c35840238066008a000c0010075018e000806280070004001405180020142034c0010115019e00082ae800b0004002401580020052032cbb300450186091802280bf00040ad405d960e008a02dc1a900450166637802280af240c01140559ae2008a029c8d50045013e7368022809b300c011404b896e008a024ce990045011e0008c5e808b1d2c011404380020282020c3e1004500fe00080e2806f000405b40318436008a017c001012900b600081b4804f0004038401b8002011a00cc3db0045004e018802280231fa4418841f1069003675d80228003008c00c80350046361c0208141000202340058013001a006c008810c8037008c046800b000201040a08d870036004c00686070c3a0ce42408875049622a2009c023008205046c38013008a039a00dc041000218740a0801b1ac203aa00dc0230002006c026847c8037000402081410c0e1f72006c013001a0452009c0fb01f20452000c0230446037c0008049004211ec1f08043042215ac0d580270082013c009801b06961ad431c8b71005a093c2eb804b0cf6106c5e788a711321074448401b80460694017818e8027008c01082110ad6013c02081410002012411180df03560f84013804308f6023400d82b31792004c1208247006e060c5d74037804e00b41a282b505ba2f3c30f85891cb9004e0118049004200dc2b580010025006e0118021006e010402180490446037c2b5821103560f84013800100ae145c5d781d300a60234027847b0016015400d8765207e2edc0888c2f069600fc33d85b3179e133c1c3888f02f6002400b80f3012d015e011856b042206ac11180df049e0d2c0b88c4a80a7008c01082110ad601040248057049e0c84029405780460104739804900420504000856b07c211ec62b86390642197416a80558046070c0e98ec9003700dc010856b0002006a029c0230e960082027c02307c218cc28a855a8097008c1f08753096a175c27d82ad0cf50106574802080273ad410e8012807f00fc02080b0806f008c11180df004215ac10881ab07c2009c024800108f602340448f111d6e319410e80371ae604dc0168b7105660ad434040498032008a01bc023005e01d48114027804609f414481351ac5004e011802704220f84009822301be00b41ac803703a6006e0048023011a002c0298c230d1a1bd403b80a51e0e006c1e583810a0207b201bc0230422010c046800b049e064401b800900460234005804900c2308a01bc12f01ce03bc6958de4805b008c6178d62804f008c1438755004e083a009c0230066129c61f8106802303e4006c01100b90006011843502720f7c5e3808d0016012c0098031005a2cc407980010422010c63280370102100c20c8bed001a0e7c2b4805508ba18dc0358215175e090c24e84e7009d01562ad8557076213741bc400d8046012c0168031178e10d400080370832165c2c48bed001a0dcc3788376801b008c025802d00622f1c21a8001006e10641ef8139042202045f6840318ca010c59880f3005e004c006808d001615a41b983770762357460c8c110dae12745e9806b0396090c027c04f0022016c34686910dea1a1c02a83830a6501566e58c3700fd013e6e5810c809b04e41ef8cb68097008c79882110041010607b804080530cd42478f62804f144c26040259d7e3792007c027011a008a003c0210016001c01183e1004a30240148141020a003c1638e2700963aec61781731bd9012e012800f0106071c074403b836a056c3f340298052002a019cf59012500a6011802900660022014c023011a01c400383f903aa0e6c0258076803b008429e8022800f001c0118029000e00740048023011a01341cc80710086013c07b805300463dc429f811f023a03c405281d91dc600ec09c8076809f008c0468027002d01361bb848f00463dc40888043009a0234013811f002e047402c807101e203dc0ec805f0d2a1a4c3a38c010cfe3184292810f075214142838e77029e053428483310846031c33e819509ad0136026802320ba02340138d41073a0dcc1bb83ad0762123c00b807101e2002407b81d900be1a54349874718c201542478023011a009c012821b1ee23aec6ae8111065606bc02780c500c6015c05a8cdd01cd018e31b808a80af03dc0a6405581e2353c034404d800e008c00e8055000e008c00e8057051609f4046802708f60e443f9804d09e232a40d9404d800e008c046802708f60074021804d0722015c3f983e1051609f4031839d0bbe17842c385ad0c9613041bc80730762199451f4063851e0a2413e905d1c42015e05c8f7080ab04f47b84023800e008a022c08d001635f401a812f002237943488687186e01044c980ee808305b46f2403d800e007402180f080770f2c203842b0d1a1a4c3808f0717563dec22885050a0e33c47048443063200f47094035800e010c00e4033800e00a6042802518060072010c0070039000e0018054803b008c000c0011afa000400c801d006a00840148033002237943488687186e067c0564035822a04bc0a2813080430084000401d803200ec01a8033005203dc0088de50d221a1c61b80930d262eac11180df011a019c0b483f907fe050c2208d311ada007201dc3db1e9e0684809402180421fb400c8016806b) (ReplayFast.packedGroup 4 0x3cbc80f83f907fe366c214800d002a02c40738e790336006c36487370042004c00c80010046097c05a806d045a0cb40fb804b07ea0e5472a849d1bda13542f784590c66173c23d8674803703740a04015802a181c07c802b08890036000802307fe00846cd842907f2004c0a08037007e181c07c844501961c743828427080639547a44005828201640028037007e181c07c800c800b123c0a0800300b2002c00280b101ce066c7d087430e2e134c24e805706de30b2002c00b000a005622580fc800b00cc00540038016000404d802f01de066c0eb860700b20ef42998029190d00061bd8027002e001c01c803d0002006c1de80050282000c64380f9006a00fc0a08607001b2f44028802d00be200a001c0050002009c01a8017001a1204001400d806a00ec0104005807a0004722801a800300840138017008a0ef41bd80051c8a01740a08335000e00e402f802d073e209403380cb0001001601a8021006200146158068800b011401a8027002e391400a8141066a00340798004802b0144078400d804e005c0228021001a12c40298007007200542c28164802b00540e087711bda2e947388bbd09d6137408d83f6802b07041de84591bda2e9430d8d48800b00540024045801200f601380170666001a013c059001200f4007800b178e)) (q (ReplayFast.packedGroup 2 0x4c010800d0072010c026400d8016001c00b400b800202940008003006a003c010803100a601045e3802300260194030804b0092013c72a8f9102aa324402f802d002200c4029804106da37b4093801f008d00260018008800b00040524003806a00747228141000601540058001004601641de8021000a) (ReplayFast.packedGroup 1 0xa000402d80208003002c00480010006026c0178533004a001a001c00b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25898 : (runProg 6 (evenMask 217) (s25898,get4 s25898 0) p25898).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h36 h38 h44 h46 h48 h56 h74 h77 h82 h85 h98 h104 h108 h110
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s25898 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5084 u56 56),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1170 u21 21),Z6900,(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R u98 (R u74 Z2163 74) 98),(R u46 Z3172 46)⟩,⟨⟨(R Z350 u69 69),(R (R Z5771 u36 36) u48 48),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u91 Z1383 91),(R Z7120 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R (R (R Z2487 u104 104) u108 108) u110 110),Z3341⟩,⟨⟨(R u77 Z700 77),(R Z6138 u104 104),(R u77 Z700 77),(R u77 Z700 77)⟩,⟨Z1544,(R (R (R Z7543 u18 18) u82 82) u104 104),Z1544,Z1544⟩,Z2700,Z3661⟩,⟨⟨(R u91 Z970 91),Z6693,(R u91 Z970 91),(R u91 Z970 91)⟩,(R Z1788 u36 36),(R u57 Z2929 57),(R (R Z4573 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5348 u56 56),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1199,(R (R Z6958 u18 18) u82 82),Z1199,Z1199⟩,(R u44 Z2233 44),(R Z3210 u110 110)⟩,⟨⟨(R Z405 u104 104),(R Z5832 u56 56),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u27 Z1403 27),(R (R Z7406 u18 18) u82 82),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2600,Z3388⟩,⟨⟨(R Z747 u13 13),(R (R Z6355 u18 18) u82 82),(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u91 Z1586 91),(R Z7664 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2762,Z3747⟩,⟨⟨Z1014,Z6737,Z1014,Z1014⟩,(R u37 Z1879 37),(R u57 Z2949 57),(R Z4790 u8 8)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z5424 u48 48),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1239,(R Z7011 u104 104),Z1239,Z1239⟩,(R (R u46 (R Z2351 u38 38) 46) u48 48),Z3258⟩,⟨⟨(R u91 Z558 91),Z5986,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u77 Z1476 77),(R Z7464 u104 104),(R u77 Z1476 77),(R u77 Z1476 77)⟩,Z2644,Z3531⟩,⟨⟨Z775,(R (R Z6386 u18 18) u82 82),Z775,Z775⟩,⟨Z1628,(R Z7711 u104 104),Z1628,Z1628⟩,Z2817,Z3811⟩,⟨⟨(R u85 Z1072 85),(R (R Z6801 u18 18) u82 82),(R u85 Z1072 85),(R u85 Z1072 85)⟩,Z1958,(R u57 (R u27 Z3012 27) 57),(R (R Z4852 u8 8) u48 48)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z5610 u36 36) u48 48),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7079,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2416,Z3293⟩,⟨⟨(R u77 Z647 77),Z6056,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1515,(R (R Z7511 u18 18) u82 82),Z1515,Z1515⟩,Z2678,Z3593⟩,⟨⟨Z821,Z6500,Z821,Z821⟩,⟨Z1654,(R Z7812 u104 104),Z1654,Z1654⟩,Z2886,Z3868⟩,⟨⟨(R u85 Z1123 85),(R Z6859 u104 104),(R u85 Z1123 85),(R u85 Z1123 85)⟩,(R u101 Z2000 101),(R Z3103 u108 108),(R (R Z4894 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5165 u48 48),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 Z1178 85),(R Z6938 u104 104),(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R u44 Z2179 44),Z3180⟩,⟨⟨Z382,(R (R Z5783 u36 36) u56 56),Z382,Z382⟩,⟨(R u91 Z1388 91),Z7143,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u121 Z2523 121),Z3355⟩,⟨⟨(R u74 Z708 74),(R (R Z6295 u18 18) u82 82),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1552,(R (R Z7558 u18 18) u82 82),Z1552,Z1552⟩,(R Z2722 u21 21),Z3689⟩,⟨⟨(R u91 Z979 91),(R (R Z6717 u18 18) u82 82),(R u91 Z979 91),(R u91 Z979 91)⟩,Z1801,(R u121 Z2933 121),(R (R Z4747 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5369 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1206,Z6978,Z1206,Z1206⟩,Z2276,Z3221⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R (R Z5848 u48 48) u56 56),(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u91 Z1423 91),(R Z7426 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2616,Z3462⟩,⟨⟨(R u77 Z754 77),(R (R Z6359 u18 18) u82 82),(R u77 Z754 77),(R u77 Z754 77)⟩,⟨(R u91 Z1597 91),Z7680,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2778 u38 38),Z3754⟩,⟨⟨Z1032,Z6746,Z1032,Z1032⟩,(R u37 Z1885 37),(R u57 Z2954 57),(R Z4796 u8 8)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R Z5466 u36 36) u48 48),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1246,(R Z7015 u104 104),Z1246,Z1246⟩,Z2382,Z3263⟩,⟨⟨(R u44 Z574 44),Z6014,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u85 (R u77 Z1487 77) 85),Z7479,(R u85 (R u77 Z1487 77) 85),(R u85 (R u77 Z1487 77) 85)⟩,Z2649,Z3546⟩,⟨⟨Z783,(R (R Z6392 u18 18) u82 82),Z783,Z783⟩,⟨Z1640,(R Z7774 u104 104),Z1640,Z1640⟩,(R Z2829 u56 56),Z3817⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),(R (R Z6805 u18 18) u82 82),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R u37 Z1962 37),(R u121 (R u91 Z3038 91) 121),(R Z4858 u8 8)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z5689 u48 48) u56 56),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R Z1330 u10 10),(R (R Z7086 u18 18) u82 82),(R Z1330 u10 10),(R Z1330 u10 10)⟩,Z2424,Z3297⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),Z6068,(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨Z1521,(R (R Z7518 u18 18) u82 82),Z1521,Z1521⟩,Z2682,Z3613⟩,⟨⟨Z826,Z6590,Z826,Z826⟩,⟨Z1658,Z7847,Z1658,Z1658⟩,Z2892,Z3880⟩,⟨⟨(R u85 Z1130 85),Z6875,(R u85 Z1130 85),(R u85 Z1130 85)⟩,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R u57 Z3117 57),(R Z4945 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5204 u56 56),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1184,(R (R Z6947 u18 18) u82 82),Z1184,Z1184⟩,Z2209,Z3195⟩,⟨⟨Z390,(R (R Z5798 u48 48) u56 56),Z390,Z390⟩,⟨(R u91 Z1393 91),Z7164,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u98 Z2570 98),Z3375⟩,⟨⟨Z724,Z6306,Z724,Z724⟩,⟨(R u27 Z1565 27),(R (R Z7562 u18 18) u82 82),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u101 (R u85 Z2736 85) 101),Z3694⟩,⟨⟨Z989,Z6726,Z989,Z989⟩,(R Z1814 u97 97),(R u121 Z2939 121),(R (R Z4761 u8 8) u48 48)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5383 u48 48),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1226 u8 8) u56 56),Z6983,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,(R u101 Z2313 101),Z3236⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R Z5852 u48 48),(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u91 Z1427 91),Z7432,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2621,Z3470⟩,⟨⟨Z759,(R (R (R Z6369 u18 18) u82 82) u104 104),Z759,Z759⟩,⟨Z1614,Z7701,Z1614,Z1614⟩,Z2799,Z3784⟩,⟨⟨(R Z1036 u82 82),(R Z6785 u104 104),(R Z1036 u82 82),(R Z1036 u82 82)⟩,(R u101 Z1892 101),(R u121 Z2976 121),(R Z4802 u8 8)⟩⟩,⟨⟨⟨(R Z193 u66 66),(R (R Z5490 u48 48) u56 56),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1250,Z7030,Z1250,Z1250⟩,(R Z2403 u48 48),Z3271⟩,⟨⟨(R u74 Z592 74),Z6022,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1502,Z7487,Z1502,Z1502⟩,(R (R Z2668 u36 36) u56 56),Z3563⟩,⟨⟨(R (R Z803 u8 8) u48 48),(R (R Z6396 u18 18) u82 82),(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨Z1646,Z7789,Z1646,Z1646⟩,Z2839,Z3830⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),(R Z6831 u104 104),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R u37 Z1972 37),(R u44 Z3069 44),(R (R Z4872 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R Z5734 u48 48) u56 56),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u27 Z1363 27),(R (R Z7092 u18 18) u82 82),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2432,Z3311⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),Z6086,(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨Z1530,(R (R (R Z7531 u18 18) u82 82) u104 104),Z1530,Z1530⟩,Z2688,Z3619⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z6609 u104 104),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u98 Z1755 98),Z2900,Z3886⟩,⟨⟨Z1137,Z6889,Z1137,Z1137⟩,(R u121 Z2093 121),(R u121 Z3137 121),(R Z5019 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z5323 u56 56),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1189 85),(R (R Z6954 u18 18) u82 82),(R u85 Z1189 85),(R u85 Z1189 85)⟩,(R Z2220 u108 108),(R Z3205 u110 110)⟩,⟨⟨(R Z401 u104 104),(R (R Z5819 u48 48) u56 56),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u27 Z1399 27),(R (R Z7399 u18 18) u82 82),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u98 Z2584 98),Z3382⟩,⟨⟨Z734,Z6342,Z734,Z734⟩,⟨(R u27 Z1572 27),Z7657,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u101 (R u85 Z2745 85) 101),Z3742⟩,⟨⟨Z1007,Z6730,Z1007,Z1007⟩,(R u98 Z1848 98),(R u121 Z2943 121),(R Z4786 u8 8)⟩⟩,⟨⟨⟨Z141,(R (R Z5399 u48 48) u56 56),Z141,Z141⟩,⟨Z1233,Z7004,Z1233,Z1233⟩,(R u101 (R u77 Z2322 77) 101),Z3246⟩,⟨⟨(R u91 Z544 91),Z5956,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1447,(R Z7453 u104 104),Z1447,Z1447⟩,Z2630,Z3475⟩,⟨⟨(R u77 Z765 77),(R (R Z6381 u18 18) u82 82),(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1622,(R Z7707 u104 104),Z1622,Z1622⟩,Z2803,Z3795⟩,⟨⟨Z1040,(R (R Z6794 u18 18) u82 82),Z1040,Z1040⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u121 Z2980 121),(R Z4815 u8 8)⟩⟩,⟨⟨⟨Z264,(R Z5562 u56 56),Z264,Z264⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7068 u18 18) u82 82),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2411,(R (R Z3289 u48 48) u56 56)⟩,⟨⟨(R u74 Z603 74),(R (R Z6045 u18 18) u82 82),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1507,(R (R Z7507 u18 18) u82 82),Z1507,Z1507⟩,Z2674,Z3574⟩,⟨⟨Z812,(R Z6463 u104 104),Z812,Z812⟩,⟨Z1650,(R Z7808 u104 104),Z1650,Z1650⟩,Z2855,Z3859⟩,⟨⟨Z1111,(R Z6848 u104 104),Z1111,Z1111⟩,(R u101 Z1996 101),(R Z3099 u108 108),(R (R (R Z4885 u8 8) u48 48) u56 56)⟩⟩,⟨⟨⟨Z334,(R Z5748 u56 56),Z334,Z334⟩,⟨(R u91 Z1379 91),Z7113,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R (R (R Z2482 u104 104) u108 108) u110 110),Z3315⟩,⟨⟨(R u46 Z687 46),Z6095,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨Z1539,(R (R Z7537 u18 18) u82 82),Z1539,Z1539⟩,Z2693,Z3645⟩,⟨⟨(R u27 Z945 27),(R Z6618 u104 104),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R Z2909 u104 104),(R (R Z4023 u8 8) u48 48)⟩,⟨⟨Z1154,Z6896,Z1154,Z1154⟩,Z2117,(R u121 Z3144 121),(R (R Z5038 u48 48) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5086,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u85 Z1175 85),(R (R Z6932 u18 18) u82 82),(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2170,Z3173⟩,⟨⟨(R Z352 u69 69),(R (R Z5772 u36 36) u48 48),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z1384 91),(R Z7137 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u57 Z2490 57),Z3351⟩,⟨⟨(R u77 (R u74 Z702 74) 77),Z6158,(R u77 (R u74 Z702 74) 77),(R u77 (R u74 Z702 74) 77)⟩,⟨Z1547,(R (R (R Z7544 u18 18) u82 82) u104 104),Z1547,Z1547⟩,(R u37 Z2703 37),Z3663⟩,⟨⟨(R u91 Z971 91),Z6702,(R u91 Z971 91),(R u91 Z971 91)⟩,(R Z1789 u36 36),(R u121 Z2930 121),(R (R Z4575 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5359 u56 56),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1201,Z6973,Z1201,Z1201⟩,(R u44 Z2239 44),Z3211⟩,⟨⟨(R u74 Z498 74),(R (R Z5839 u48 48) u56 56),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1404 27),(R (R Z7407 u18 18) u82 82),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2604,Z3390⟩,⟨⟨(R u77 Z751 77),(R (R Z6356 u18 18) u82 82),(R u77 Z751 77),(R u77 Z751 77)⟩,⟨(R u91 Z1591 91),(R Z7665 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R Z2774 u38 38) u56 56),Z3749⟩,⟨⟨Z1021,(R Z6740 u104 104),Z1021,Z1021⟩,(R u37 Z1880 37),(R u57 Z2950 57),(R (R Z4792 u8 8) u48 48)⟩⟩,⟨⟨⟨Z184,(R Z5436 u48 48),Z184,Z184⟩,⟨Z1241,(R Z7012 u104 104),Z1241,Z1241⟩,(R (R u46 (R Z2353 u38 38) 46) u48 48),Z3259⟩,⟨⟨(R Z560 u73 73),Z5994,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u85 (R u77 Z1481 77) 85),(R Z7465 u104 104),(R u85 (R u77 Z1481 77) 85),(R u85 (R u77 Z1481 77) 85)⟩,Z2645,Z3539⟩,⟨⟨Z777,(R (R Z6387 u18 18) u82 82),Z777,Z777⟩,⟨Z1629,(R Z7771 u104 104),Z1629,Z1629⟩,Z2821,Z3813⟩,⟨⟨(R u85 Z1073 85),(R (R Z6802 u18 18) u82 82),(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u37 Z1959 37),(R u57 (R u27 Z3014 27) 57),(R Z4854 u8 8)⟩⟩,⟨⟨⟨Z287,(R (R Z5634 u48 48) u56 56),Z287,Z287⟩,⟨(R u121 (R u91 Z1293 91) 121),Z7080,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2417,Z3294⟩,⟨⟨(R u77 Z648 77),Z6058,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨Z1516,(R (R Z7513 u18 18) u82 82),Z1516,Z1516⟩,Z2679,Z3596⟩,⟨⟨Z823,(R Z6572 u104 104),Z823,Z823⟩,⟨Z1655,(R Z7815 u104 104),Z1655,Z1655⟩,Z2887,Z3874⟩,⟨⟨(R u85 Z1124 85),(R Z6860 u104 104),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R Z2009 u104 104),(R u57 Z3106 57),(R (R Z4898 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5168 u56 56),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1180,Z6941,Z1180,Z1180⟩,Z2188,Z3186⟩,⟨⟨Z384,(R (R Z5784 u36 36) u56 56),Z384,Z384⟩,⟨(R u91 Z1390 91),(R Z7147 u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u121 Z2529 121),Z3359⟩,⟨⟨(R u74 Z709 74),(R (R Z6296 u18 18) u82 82),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u27 Z1558 27),(R (R Z7559 u18 18) u82 82),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u101 Z2729 101),Z3690⟩,⟨⟨(R u91 Z980 91),Z6720,(R u91 Z980 91),(R u91 Z980 91)⟩,Z1811,(R u121 Z2934 121),(R Z4755 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5375 u36 36) u48 48),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1212,Z6979,Z1212,Z1212⟩,(R u46 (R u37 Z2278 37) 46),Z3232⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R (R Z5849 u48 48) u56 56),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u91 Z1424 91),Z7429,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2618,Z3463⟩,⟨⟨Z755,(R (R Z6360 u18 18) u82 82),Z755,Z755⟩,⟨(R u91 Z1598 91),Z7685,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R (R Z2779 u38 38) u56 56),Z3756⟩,⟨⟨Z1033,(R (R Z6779 u18 18) u82 82),Z1033,Z1033⟩,(R (R u37 Z1888 37) u38 38),(R u121 Z2973 121),(R Z4797 u8 8)⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z5468 u36 36),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1247,Z7027,Z1247,Z1247⟩,Z2394,Z3264⟩,⟨⟨(R u44 Z583 44),Z6016,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u85 (R u77 Z1493 77) 85),Z7480,(R u85 (R u77 Z1493 77) 85),(R u85 (R u77 Z1493 77) 85)⟩,Z2651,Z3548⟩,⟨⟨Z789,(R (R Z6393 u18 18) u82 82),Z789,Z789⟩,⟨Z1641,(R Z7775 u104 104),Z1641,Z1641⟩,(R Z2830 u56 56),Z3818⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),(R Z6821 u104 104),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,(R u37 Z1969 37),(R u121 (R u91 Z3040 91) 121),(R (R (R Z4861 u8 8) u36 36) u48 48)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z5691 u48 48),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u74 Z1345 74),(R (R (R Z7087 u18 18) u82 82) u104 104),(R u74 Z1345 74),(R u74 Z1345 74)⟩,Z2427,Z3303⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),(R Z6070 u104 104),(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨Z1524,(R (R Z7519 u18 18) u82 82),Z1524,Z1524⟩,Z2685,Z3614⟩,⟨⟨Z827,Z6592,Z827,Z827⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7852,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2894,Z3881⟩,⟨⟨(R u85 Z1131 85),Z6876,(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R u57 Z3118 57),(R Z4948 u56 56)⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z5273 u36 36) u56 56),Z88,Z88⟩,⟨(R u85 Z1186 85),(R (R Z6948 u18 18) u82 82),(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2214,Z3197⟩,⟨⟨Z391,(R Z5799 u48 48),Z391,Z391⟩,⟨Z1394,Z7165,Z1394,Z1394⟩,(R u98 Z2573 98),Z3376⟩,⟨⟨Z729,Z6314,Z729,Z729⟩,⟨(R u27 Z1566 27),(R (R Z7564 u18 18) u82 82),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u101 Z2738 101),Z3696⟩,⟨⟨Z995,Z6727,Z995,Z995⟩,(R Z1815 u97 97),(R u121 Z2940 121),(R Z4773 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5386 u56 56),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z6984 u104 104),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,(R u101 Z2316 101),Z3239⟩,⟨⟨(R u27 Z518 27),(R Z5863 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1428 91),Z7435,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2623,Z3471⟩,⟨⟨Z760,(R (R (R Z6370 u18 18) u82 82) u104 104),Z760,Z760⟩,⟨Z1618,Z7702,Z1618,Z1618⟩,Z2800,Z3787⟩,⟨⟨(R Z1037 u82 82),Z6788,(R Z1037 u82 82),(R Z1037 u82 82)⟩,(R u101 Z1895 101),(R u121 Z2977 121),(R (R Z4806 u8 8) u48 48)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z5492 u48 48),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1251,Z7031,Z1251,Z1251⟩,(R Z2404 u48 48),Z3277⟩,⟨⟨(R u74 Z593 74),Z6026,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1503,(R (R Z7501 u18 18) u82 82),Z1503,Z1503⟩,(R (R Z2670 u36 36) u56 56),Z3564⟩,⟨⟨Z805,Z6457,Z805,Z805⟩,⟨Z1647,Z7791,Z1647,Z1647⟩,Z2850,Z3835⟩,⟨⟨Z1095,Z6834,Z1095,Z1095⟩,(R u37 Z1973 37),Z3070,(R (R Z4876 u8 8) u48 48)⟩⟩,⟨⟨⟨(R Z324 u8 8),(R Z5735 u48 48),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u27 Z1371 27),(R (R Z7093 u18 18) u82 82),(R u27 Z1371 27),(R u27 Z1371 27)⟩,Z2433,Z3312⟩,⟨⟨Z671,Z6090,Z671,Z671⟩,⟨Z1531,(R (R Z7534 u18 18) u82 82),Z1531,Z1531⟩,Z2689,Z3620⟩,⟨⟨(R u65 Z872 65),(R Z6611 u104 104),(R u65 Z872 65),(R u65 Z872 65)⟩,(R u98 (R (R Z1760 u66 66) u97 97) 98),Z2903,Z3890⟩,⟨⟨Z1141,Z6890,Z1141,Z1141⟩,(R u121 Z2096 121),(R u121 Z3138 121),(R Z5022 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z5325,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1190 85),(R (R Z6955 u18 18) u82 82),(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R Z2221 u108 108),(R Z3207 u110 110)⟩,⟨⟨(R Z402 u104 104),(R Z5820 u48 48),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u27 Z1400 27),(R (R Z7400 u18 18) u82 82),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R Z2589 u82 82),Z3384⟩,⟨⟨Z742,Z6345,Z742,Z742⟩,⟨(R u91 Z1580 91),Z7658,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u101 (R u85 Z2746 85) 101),Z3743⟩,⟨⟨Z1008,Z6733,Z1008,Z1008⟩,Z1854,(R u121 Z2944 121),(R Z4787 u8 8)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z5404 u56 56),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1235,Z7006,Z1235,Z1235⟩,(R u46 Z2339 46),Z3247⟩,⟨⟨(R u91 Z548 91),Z5960,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1468 u13 13) u21 21),Z7458,(R (R Z1468 u13 13) u21 21),(R (R Z1468 u13 13) u21 21)⟩,Z2632,Z3508⟩,⟨⟨(R u77 Z766 77),(R (R Z6382 u18 18) u82 82),(R u77 Z766 77),(R u77 Z766 77)⟩,⟨Z1623,(R Z7708 u104 104),Z1623,Z1623⟩,Z2804,Z3799⟩,⟨⟨(R Z1041 u82 82),(R (R Z6795 u18 18) u82 82),(R Z1041 u82 82),(R Z1041 u82 82)⟩,(R u101 (R u98 Z1937 98) 101),(R u121 Z2981 121),(R Z4827 u8 8)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z5568 u48 48) u56 56),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7070,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2412,(R (R Z3290 u48 48) u56 56)⟩,⟨⟨(R u74 Z605 74),(R (R Z6046 u18 18) u82 82),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1510,(R (R Z7508 u18 18) u82 82),Z1510,Z1510⟩,Z2675,Z3575⟩,⟨⟨Z815,(R Z6464 u104 104),Z815,Z815⟩,⟨Z1651,(R Z7809 u104 104),Z1651,Z1651⟩,Z2856,Z3861⟩,⟨⟨Z1115,Z6851,Z1115,Z1115⟩,(R u101 Z1997 101),Z3100,(R (R Z4886 u8 8) u48 48)⟩⟩,⟨⟨⟨(R Z347 u69 69),(R (R Z5761 u36 36) u48 48),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u91 Z1380 91),Z7115,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R (R (R Z2483 u104 104) u108 108) u110 110),Z3316⟩,⟨⟨(R u46 Z691 46),Z6098,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1540,(R (R Z7538 u18 18) u82 82),Z1540,Z1540⟩,Z2695,Z3647⟩,⟨⟨(R u27 Z954 27),(R Z6620 u104 104),(R u27 Z954 27),(R u27 Z954 27)⟩,Z1765,(R Z2910 u104 104),(R (R Z4035 u8 8) u56 56)⟩,⟨⟨Z1156,Z6897,Z1156,Z1156⟩,(R u46 (R u44 Z2118 44) 46),(R u121 Z3149 121),(R Z5039 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5141 u48 48),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u85 Z1176 85),Z6935,(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R u44 Z2172 44),(R u46 Z3174 46)⟩,⟨⟨Z380,(R (R Z5775 u36 36) u56 56),Z380,Z380⟩,⟨(R u91 Z1385 91),Z7140,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u121 Z2516 121),Z3352⟩,⟨⟨(R u77 (R u74 Z703 74) 77),(R (R Z6293 u18 18) u82 82),(R u77 (R u74 Z703 74) 77),(R u77 (R u74 Z703 74) 77)⟩,⟨Z1549,(R (R (R Z7545 u18 18) u82 82) u104 104),Z1549,Z1549⟩,(R u37 Z2706 37),Z3665⟩,⟨⟨(R u91 Z973 91),Z6713,(R u91 Z973 91),(R u91 Z973 91)⟩,Z1791,(R u121 Z2931 121),(R (R Z4657 u48 48) u56 56)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5363 u36 36),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1202,(R Z6974 u104 104),Z1202,Z1202⟩,(R (R u44 (R Z2244 u36 36) 44) u48 48),Z3214⟩,⟨⟨(R u74 Z501 74),(R (R Z5843 u48 48) u56 56),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1421 91),(R (R Z7408 u18 18) u82 82),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2606,Z3432⟩,⟨⟨(R u77 Z752 77),(R (R Z6357 u18 18) u82 82),(R u77 Z752 77),(R u77 Z752 77)⟩,⟨(R u91 Z1592 91),Z7678,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R (R Z2776 u38 38) u56 56),Z3750⟩,⟨⟨Z1022,Z6743,Z1022,Z1022⟩,(R u37 Z1881 37),(R u57 Z2951 57),(R Z4794 u8 8)⟩⟩,⟨⟨⟨Z186,(R Z5457 u48 48),Z186,Z186⟩,⟨Z1243,(R Z7013 u104 104),Z1243,Z1243⟩,(R u46 (R Z2354 u38 38) 46),Z3260⟩,⟨⟨Z565,(R Z5997 u104 104),Z565,Z565⟩,⟨(R u85 Z1482 85),(R Z7466 u104 104),(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2646,Z3542⟩,⟨⟨Z778,(R (R Z6388 u18 18) u82 82),Z778,Z778⟩,⟨Z1630,(R Z7772 u104 104),Z1630,Z1630⟩,Z2824,Z3814⟩,⟨⟨(R u85 Z1077 85),(R (R Z6803 u18 18) u82 82),(R u85 Z1077 85),(R u85 Z1077 85)⟩,(R u37 Z1960 37),(R u57 (R u27 Z3015 27) 57),(R (R Z4855 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z5636 u48 48),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7083 u18 18) u82 82),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2418,Z3295⟩,⟨⟨(R u77 Z654 77),Z6065,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨Z1517,(R (R (R Z7514 u18 18) u82 82) u104 104),Z1517,Z1517⟩,Z2680,Z3602⟩,⟨⟨Z824,Z6582,Z824,Z824⟩,⟨Z1656,(R Z7816 u104 104),Z1656,Z1656⟩,Z2889,Z3875⟩,⟨⟨(R u85 Z1125 85),(R Z6861 u104 104),(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R u57 Z3110 57),(R Z4933 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5174 u48 48) u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1182,Z6943,Z1182,Z1182⟩,Z2196,Z3188⟩,⟨⟨Z385,(R (R Z5785 u36 36) u56 56),Z385,Z385⟩,⟨(R u91 Z1391 91),(R Z7149 u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R Z2537 u97 97),Z3372⟩,⟨⟨Z711,Z6301,Z711,Z711⟩,⟨(R u27 Z1559 27),(R (R Z7560 u18 18) u82 82),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u101 Z2732 101),Z3691⟩,⟨⟨(R u91 Z982 91),Z6722,(R u91 Z982 91),(R u91 Z982 91)⟩,(R Z1812 u97 97),(R u121 Z2935 121),(R Z4756 u8 8)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5378 u36 36) u56 56),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z6980,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,(R u46 (R u37 Z2281 37) 46),Z3233⟩,⟨⟨(R u74 (R Z508 u73 73) 74),(R Z5850 u48 48),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u91 Z1425 91),Z7430,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2619,Z3465⟩,⟨⟨Z757,(R (R Z6366 u18 18) u82 82),Z757,Z757⟩,⟨Z1606,(R Z7697 u104 104),Z1606,Z1606⟩,Z2792,Z3757⟩,⟨⟨Z1034,Z6782,Z1034,Z1034⟩,(R u101 Z1889 101),(R u121 Z2974 121),(R Z4798 u8 8)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z5469 u36 36) u56 56),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1248,Z7028,Z1248,Z1248⟩,Z2398,Z3265⟩,⟨⟨(R u44 Z585 44),Z6018,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1500,Z7481,Z1500,Z1500⟩,Z2656,Z3550⟩,⟨⟨(R (R Z799 u8 8) u48 48),(R (R Z6394 u18 18) u82 82),(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨Z1642,Z7787,Z1642,Z1642⟩,(R Z2831 u56 56),Z3823⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z6826,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R u37 Z1970 37),(R u121 (R u91 Z3041 91) 121),(R (R (R Z4864 u8 8) u36 36) u56 56)⟩⟩,⟨⟨⟨Z300,(R (R Z5713 u36 36) u56 56),Z300,Z300⟩,⟨(R u74 Z1352 74),(R (R Z7090 u18 18) u82 82),(R u74 Z1352 74),(R u74 Z1352 74)⟩,Z2430,Z3306⟩,⟨⟨(R u77 (R Z668 u69 69) 77),(R Z6072 u104 104),(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨Z1527,(R (R Z7520 u18 18) u82 82),Z1527,Z1527⟩,Z2686,Z3616⟩,⟨⟨Z828,Z6593,Z828,Z828⟩,(R u98 Z1749 98),Z2896,Z3882⟩,⟨⟨Z1135,Z6881,Z1135,Z1135⟩,(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R u121 Z3132 121),(R Z5008 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z5294 u48 48) u56 56),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1187 85),(R (R Z6950 u18 18) u82 82),(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R Z2217 u108 108),Z3199⟩,⟨⟨Z393,(R Z5807 u56 56),Z393,Z393⟩,⟨(R u27 Z1395 27),Z7170,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u98 Z2579 98),Z3378⟩,⟨⟨Z732,(R Z6318 u104 104),Z732,Z732⟩,⟨(R u27 Z1570 27),(R (R Z7565 u18 18) u82 82),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u101 Z2740 101),Z3719⟩,⟨⟨Z996,Z6728,Z996,Z996⟩,(R Z1817 u97 97),(R u121 Z2941 121),(R Z4784 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5390 u48 48),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1231,Z6990,Z1231,Z1231⟩,(R u101 (R u77 Z2317 77) 101),Z3240⟩,⟨⟨(R u27 Z522 27),(R (R Z5898 u18 18) u82 82),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1429 91),Z7441,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2626,Z3472⟩,⟨⟨(R u77 Z761 77),(R (R (R Z6371 u18 18) u82 82) u104 104),(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1620,Z7703,Z1620,Z1620⟩,Z2801,Z3789⟩,⟨⟨(R Z1038 u82 82),Z6790,(R Z1038 u82 82),(R Z1038 u82 82)⟩,(R u101 Z1896 101),(R u121 Z2978 121),(R (R Z4809 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z5504 u56 56),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1252,Z7034,Z1252,Z1252⟩,(R Z2406 u48 48),(R (R Z3285 u48 48) u56 56)⟩,⟨⟨Z596,Z6030,Z596,Z596⟩,⟨Z1504,(R (R Z7503 u18 18) u82 82),Z1504,Z1504⟩,(R (R Z2672 u36 36) u56 56),Z3566⟩,⟨⟨Z808,Z6459,Z808,Z808⟩,⟨Z1648,Z7794,Z1648,Z1648⟩,Z2853,Z3837⟩,⟨⟨Z1109,Z6835,Z1109,Z1109⟩,(R u37 Z1974 37),Z3074,(R (R Z4879 u8 8) u56 56)⟩⟩,⟨⟨⟨Z331,(R Z5736 u48 48),Z331,Z331⟩,⟨(R u27 Z1377 27),Z7109,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2434,Z3313⟩,⟨⟨Z685,Z6092,Z685,Z685⟩,⟨Z1533,(R (R Z7535 u18 18) u82 82),Z1533,Z1533⟩,Z2690,Z3642⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z6612 u104 104),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R Z2906 u104 104),Z3891⟩,⟨⟨(R Z1147 u82 82),Z6892,(R Z1147 u82 82),(R Z1147 u82 82)⟩,(R u121 Z2102 121),(R u121 Z3142 121),(R Z5029 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z5333 u48 48),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1193,(R (R Z6956 u18 18) u82 82),Z1193,Z1193⟩,(R u44 Z2226 44),(R Z3208 u110 110)⟩,⟨⟨(R Z403 u104 104),(R Z5824 u56 56),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u27 Z1401 27),(R (R Z7402 u18 18) u82 82),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2594,Z3385⟩,⟨⟨Z744,(R (R Z6353 u18 18) u82 82),Z744,Z744⟩,⟨(R u91 Z1584 91),(R Z7662 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2753,Z3745⟩,⟨⟨Z1009,(R (R Z6734 u18 18) u82 82),Z1009,Z1009⟩,(R u98 Z1860 98),(R u121 Z2945 121),(R Z4788 u8 8)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z5413 u56 56),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1237,Z7007,Z1237,Z1237⟩,(R u46 Z2348 46),Z3251⟩,⟨⟨(R u91 Z555 91),(R (R Z5974 u18 18) u82 82),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1469 u21 21),Z7459,(R Z1469 u21 21),(R Z1469 u21 21)⟩,Z2639,Z3527⟩,⟨⟨Z768,(R (R Z6384 u18 18) u82 82),Z768,Z768⟩,⟨Z1626,(R Z7709 u104 104),Z1626,Z1626⟩,Z2805,Z3803⟩,⟨⟨(R u85 Z1069 85),(R (R Z6797 u18 18) u82 82),(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u101 (R u98 Z1938 98) 101),(R u121 Z2982 121),(R Z4838 u8 8)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z5591 u48 48),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z7071,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2414,Z3291⟩,⟨⟨Z608,(R (R Z6047 u18 18) u82 82),Z608,Z608⟩,⟨Z1511,(R (R Z7509 u18 18) u82 82),Z1511,Z1511⟩,Z2676,Z3577⟩,⟨⟨Z818,Z6484,Z818,Z818⟩,⟨Z1652,(R Z7810 u104 104),Z1652,Z1652⟩,Z2857,Z3862⟩,⟨⟨(R (R Z1117 u18 18) u21 21),Z6853,(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,(R u101 Z1998 101),(R Z3101 u108 108),(R (R Z4887 u8 8) u48 48)⟩⟩,⟨⟨⟨(R Z348 u69 69),(R (R Z5764 u36 36) u56 56),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u91 Z1381 91),Z7116,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R (R Z2485 u104 104) u110 110),Z3317⟩,⟨⟨(R u77 (R u74 Z698 74) 77),(R (R Z6114 u18 18) u82 82),(R u77 (R u74 Z698 74) 77),(R u77 (R u74 Z698 74) 77)⟩,⟨Z1541,(R (R (R Z7541 u18 18) u82 82) u104 104),Z1541,Z1541⟩,Z2696,Z3649⟩,⟨⟨(R u91 Z964 91),(R Z6622 u104 104),(R u91 Z964 91),(R u91 Z964 91)⟩,(R Z1786 u36 36),(R Z2911 u104 104),(R Z4297 u56 56)⟩,⟨⟨Z1158,Z6898,Z1158,Z1158⟩,(R u46 (R u44 Z2129 44) 46),(R u121 Z3150 121),(R Z5047 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5146,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u85 Z1177 85),Z6937,(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u44 Z2175 44),(R u46 Z3178 46)⟩,⟨⟨Z381,(R (R Z5779 u36 36) u56 56),Z381,Z381⟩,⟨(R u91 Z1387 91),Z7142,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u121 Z2519 121),Z3353⟩,⟨⟨(R u77 Z705 77),(R (R Z6294 u18 18) u82 82),(R u77 Z705 77),(R u77 Z705 77)⟩,⟨Z1550,(R (R Z7557 u18 18) u82 82),Z1550,Z1550⟩,(R u37 Z2708 37),Z3670⟩,⟨⟨(R u91 Z977 91),Z6716,(R u91 Z977 91),(R u91 Z977 91)⟩,Z1799,(R u121 Z2932 121),(R (R Z4659 u48 48) u56 56)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5366 u48 48),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1203,Z6977,Z1203,Z1203⟩,(R (R u44 (R Z2245 u36 36) 44) u48 48),Z3219⟩,⟨⟨(R u74 Z504 74),(R (R Z5847 u48 48) u56 56),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1422 91),(R (R Z7409 u18 18) u82 82),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2613,Z3460⟩,⟨⟨(R u77 Z753 77),(R (R Z6358 u18 18) u82 82),(R u77 Z753 77),(R u77 Z753 77)⟩,⟨(R u91 Z1596 91),Z7679,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R (R Z2777 u38 38) u56 56),Z3752⟩,⟨⟨Z1025,Z6745,Z1025,Z1025⟩,(R u37 Z1882 37),(R u57 Z2953 57),(R (R Z4795 u8 8) u56 56)⟩⟩,⟨⟨⟨Z187,Z5462,Z187,Z187⟩,⟨Z1244,(R Z7014 u104 104),Z1244,Z1244⟩,(R (R u46 (R Z2355 u38 38) 46) u48 48),Z3262⟩,⟨⟨(R u44 Z572 44),(R Z5999 u104 104),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u77 Z1483 77),(R Z7467 u104 104),(R u77 Z1483 77),(R u77 Z1483 77)⟩,Z2647,Z3545⟩,⟨⟨Z780,(R (R Z6390 u18 18) u82 82),Z780,Z780⟩,⟨Z1632,(R Z7773 u104 104),Z1632,Z1632⟩,(R Z2827 u56 56),Z3816⟩,⟨⟨(R u85 Z1079 85),(R (R Z6804 u18 18) u82 82),(R u85 Z1079 85),(R u85 Z1079 85)⟩,(R u37 Z1961 37),(R u121 (R u91 Z3029 91) 121),(R Z4857 u8 8)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z5656 u48 48),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1307,(R (R Z7084 u18 18) u82 82),Z1307,Z1307⟩,Z2421,Z3296⟩,⟨⟨(R u77 Z660 77),Z6066,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1518,(R (R Z7517 u18 18) u82 82),Z1518,Z1518⟩,Z2681,Z3603⟩,⟨⟨Z825,Z6584,Z825,Z825⟩,⟨Z1657,Z7846,Z1657,Z1657⟩,Z2890,Z3879⟩,⟨⟨(R u85 Z1129 85),Z6874,(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R u57 Z3116 57),(R Z4942 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R Z5176 u48 48),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,⟨Z1183,Z6944,Z1183,Z1183⟩,Z2207,Z3193⟩,⟨⟨Z387,(R Z5789 u48 48),Z387,Z387⟩,⟨(R u91 Z1392 91),(R Z7150 u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2541,Z3373⟩,⟨⟨(R u74 Z714 74),Z6304,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u27 Z1560 27),(R (R Z7561 u18 18) u82 82),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u101 Z2734 101),Z3692⟩,⟨⟨Z985,(R Z6723 u104 104),Z985,Z985⟩,(R Z1813 u97 97),(R u121 Z2938 121),(R Z4757 u8 8)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5380 u36 36),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1225 u8 8) u56 56),Z6981,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,(R u46 (R u37 Z2284 37) 46),Z3234⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R Z5851 u48 48),(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u91 Z1426 91),Z7431,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2620,Z3469⟩,⟨⟨Z758,(R (R Z6368 u18 18) u82 82),Z758,Z758⟩,⟨Z1609,Z7700,Z1609,Z1609⟩,Z2797,Z3763⟩,⟨⟨Z1035,Z6784,Z1035,Z1035⟩,(R u101 Z1891 101),(R u121 Z2975 121),(R Z4799 u8 8)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z5484 u56 56),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1249,Z7029,Z1249,Z1249⟩,Z2401,Z3268⟩,⟨⟨(R Z586 u10 10),Z6020,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1501,Z7486,Z1501,Z1501⟩,Z2662,Z3551⟩,⟨⟨(R (R Z801 u8 8) u48 48),(R (R Z6395 u18 18) u82 82),(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨Z1643,Z7788,Z1643,Z1643⟩,Z2837,Z3824⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),Z6830,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,(R u37 Z1971 37),Z3052,(R (R Z4866 u8 8) u36 36)⟩⟩,⟨⟨⟨(R Z322 u8 8),(R Z5728 u56 56),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1355 u82 82),(R (R Z7091 u18 18) u82 82),(R Z1355 u82 82),(R Z1355 u82 82)⟩,Z2431,Z3310⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),Z6082,(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨Z1528,(R (R Z7521 u18 18) u82 82),Z1528,Z1528⟩,Z2687,Z3617⟩,⟨⟨Z829,Z6595,Z829,Z829⟩,(R u98 Z1752 98),Z2898,Z3883⟩,⟨⟨Z1136,(R (R Z6887 u18 18) u82 82),Z1136,Z1136⟩,(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R u121 Z3136 121),(R (R Z5014 u36 36) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z5320 u48 48),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1188 85),(R (R (R Z6951 u18 18) u82 82) u104 104),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R Z2219 u108 108),Z3202⟩,⟨⟨Z396,(R Z5817 u48 48),Z396,Z396⟩,⟨(R u27 Z1397 27),Z7171,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u98 Z2581 98),Z3380⟩,⟨⟨Z733,Z6338,Z733,Z733⟩,⟨(R u27 Z1571 27),(R Z7652 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u101 (R u85 Z2742 85) 101),Z3727⟩,⟨⟨Z999,Z6729,Z999,Z999⟩,(R u98 Z1847 98),(R u121 Z2942 121),(R Z4785 u8 8)⟩⟩,⟨⟨⟨Z139,(R Z5393 u56 56),Z139,Z139⟩,⟨Z1232,(R Z7001 u104 104),Z1232,Z1232⟩,(R u101 (R u77 Z2320 77) 101),Z3245⟩,⟨⟨(R u27 Z531 27),Z5954,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1430 91),Z7442,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2627,Z3473⟩,⟨⟨(R u77 Z764 77),(R (R (R Z6372 u18 18) u82 82) u104 104),(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1621,Z7704,Z1621,Z1621⟩,Z2802,Z3794⟩,⟨⟨(R Z1039 u82 82),Z6791,(R Z1039 u82 82),(R Z1039 u82 82)⟩,(R u101 Z1901 101),(R u121 Z2979 121),(R Z4811 u8 8)⟩⟩,⟨⟨⟨Z247,(R Z5535 u48 48),Z247,Z247⟩,⟨Z1253,Z7035,Z1253,Z1253⟩,(R Z2407 u48 48),(R (R Z3288 u48 48) u56 56)⟩,⟨⟨(R u74 Z602 74),Z6042,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1506,(R (R (R Z7504 u18 18) u82 82) u104 104),Z1506,Z1506⟩,(R (R Z2673 u36 36) u56 56),Z3572⟩,⟨⟨Z811,(R Z6461 u104 104),Z811,Z811⟩,⟨Z1649,Z7795,Z1649,Z1649⟩,Z2854,Z3854⟩,⟨⟨Z1110,Z6837,Z1110,Z1110⟩,(R u101 Z1995 101),Z3096,(R (R Z4884 u8 8) u48 48)⟩⟩,⟨⟨⟨Z332,(R Z5737 u48 48),Z332,Z332⟩,⟨(R u91 Z1378 91),(R Z7110 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2471,Z3314⟩,⟨⟨(R u46 Z686 46),Z6094,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨Z1535,(R (R Z7536 u18 18) u82 82),Z1535,Z1535⟩,Z2692,Z3644⟩,⟨⟨(R u27 Z941 27),(R Z6616 u104 104),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R Z2908 u104 104),(R (R Z4011 u8 8) u36 36)⟩,⟨⟨Z1148,(R Z6893 u104 104),Z1148,Z1148⟩,(R (R Z2112 u73 73) u97 97),(R u121 Z3143 121),(R Z5032 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z5336 u56 56),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1194,(R (R Z6957 u18 18) u82 82),Z1194,Z1194⟩,(R u44 Z2227 44),(R Z3209 u110 110)⟩,⟨⟨(R Z404 u104 104),(R Z5828 u56 56),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u27 Z1402 27),(R (R (R Z7403 u18 18) u82 82) u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2597,Z3386⟩,⟨⟨(R Z745 u13 13),(R (R Z6354 u18 18) u82 82),(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u91 Z1585 91),(R Z7663 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2758,Z3746⟩,⟨⟨(R Z1011 u18 18),Z6736,(R Z1011 u18 18),(R Z1011 u18 18)⟩,(R (R Z1869 u104 104) u108 108),(R u57 Z2947 57),(R (R Z4789 u8 8) u36 36)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z5414 u56 56),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1238,Z7008,Z1238,Z1238⟩,(R (R u46 (R Z2350 u38 38) 46) u48 48),Z3257⟩,⟨⟨(R u91 Z557 91),(R (R Z5976 u18 18) u82 82),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u85 Z1475 85),(R Z7463 u104 104),(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2642,Z3530⟩,⟨⟨Z770,(R (R Z6385 u18 18) u82 82),Z770,Z770⟩,⟨Z1627,(R Z7710 u104 104),Z1627,Z1627⟩,Z2806,Z3810⟩,⟨⟨(R u85 Z1070 85),(R (R (R Z6798 u18 18) u82 82) u104 104),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u101 Z1941 101),(R u57 (R u27 Z3003 27) 57),(R (R Z4842 u8 8) u48 48)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R Z5601 u48 48),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z7073,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2415,Z3292⟩,⟨⟨(R Z616 u108 108),(R (R Z6048 u18 18) u82 82),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1513,(R (R Z7510 u18 18) u82 82),Z1513,Z1513⟩,Z2677,Z3589⟩,⟨⟨Z820,Z6497,Z820,Z820⟩,⟨Z1653,(R Z7811 u104 104),Z1653,Z1653⟩,Z2858,Z3866⟩,⟨⟨(R Z1119 u21 21),(R Z6858 u104 104),(R Z1119 u21 21),(R Z1119 u21 21)⟩,(R u101 Z1999 101),(R Z3102 u108 108),(R (R Z4888 u8 8) u48 48)⟩⟩,⟨⟨⟨(R Z349 u69 69),(R (R (R Z5770 u36 36) u48 48) u56 56),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u91 Z1382 91),Z7119,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R (R Z2486 u104 104) u108 108),Z3326⟩,⟨⟨(R u77 Z699 77),(R (R Z6116 u18 18) u82 82),(R u77 Z699 77),(R u77 Z699 77)⟩,⟨Z1542,(R (R (R Z7542 u18 18) u82 82) u104 104),Z1542,Z1542⟩,Z2698,Z3651⟩,⟨⟨(R u91 Z967 91),(R Z6624 u104 104),(R u91 Z967 91),(R u91 Z967 91)⟩,(R Z1787 u36 36),(R u57 Z2923 57),(R Z4299 u56 56)⟩,⟨⟨Z1168,Z6899,Z1168,Z1168⟩,(R u98 (R u74 Z2152 74) 98),Z3158,(R Z5066 u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25898 ok25898)
