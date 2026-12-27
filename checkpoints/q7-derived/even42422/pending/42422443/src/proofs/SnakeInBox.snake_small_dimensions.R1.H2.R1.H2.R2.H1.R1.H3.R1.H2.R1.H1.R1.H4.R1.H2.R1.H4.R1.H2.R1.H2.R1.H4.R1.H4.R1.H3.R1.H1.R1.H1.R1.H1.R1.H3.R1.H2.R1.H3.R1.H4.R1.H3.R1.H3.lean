import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s24378 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1144037463741677664) (lf 155655) (lf 155655)) (node (lf 9150449853405299277976) (lf 127550328561706) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6510321745) (lf 8781641055673546145818) (lf 6510321745) (lf 6510321745)) (lf 9445881521099734106302)) (node (node (lf 10268893331) (lf 9298167905236374257692) (lf 10268893331) (lf 10268893331)) (node (lf 1581247) (lf 1062970466325332060) (lf 1581247) (lf 1581247)) (node (lf 57731273498665) (lf 1153024867290284074) (lf 57731273498665) (lf 57731273498665)) (lf 3260687)) (node (node (lf 15101075609) (lf 1135012667536048192) (lf 15101075609) (lf 15101075609)) (node (lf 14832738501) (lf 1071964470836232200) (lf 14832738501) (lf 14832738501)) (node (lf 1144045712696787118) (lf 891820483728162884) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3211609)) (node (node (lf 25841409253391) (lf 90163376324622) (lf 25841409253391) (lf 25841409253391)) (node (lf 8120967193) (lf 107757508788238) (lf 8120967193) (lf 8120967193)) (node (lf 136905641238713) (lf 9445804943405474496604) (lf 136905641238713) (lf 136905641238713)) (lf 878307491728326696))) (node (node (node (lf 1597579) (lf 1144050657881211000) (lf 1597579) (lf 1597579)) (node (lf 68723839311931) (lf 990895278289027123) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 1044925280483098660) (lf 1876069) (lf 1876069)) (lf 70926889590849)) (node (node (lf 32437673631771) (lf 1008916278968844328) (lf 32437673631771) (lf 32437673631771)) (node (lf 1613893) (lf 5368823816) (lf 1613893) (lf 1613893)) (node (lf 136904835899593) (lf 120952453726250) (lf 136904835899593) (lf 136904835899593)) (lf 3424553)) (node (node (lf 125906229436579) (lf 1144037464077221984) (lf 125906229436579) (lf 125906229436579)) (node (lf 16040845519) (lf 1153042459476590600) (lf 16040845519) (lf 16040845519)) (node (lf 1007715) (lf 9445723865418042146884) (lf 1007715) (lf 1007715)) (lf 3195245)) (node (node (lf 417827) (lf 135805524606990) (lf 417827) (lf 417827)) (node (lf 68725987057749) (lf 130849266335758) (lf 68725987057749) (lf 68725987057749)) (lf 17114816747) (lf 1116999922052169780))) (node (node (node (lf 145138219294726) (lf 9150593950447406153752) (lf 145138219294726) (lf 145138219294726)) (node (lf 139100906021045) (lf 990899678147739716) (lf 139100906021045) (lf 139100906021045)) (node (lf 134705812644005) (lf 8707745998485074772004) (lf 134705812644005) (lf 134705812644005)) (lf 141304358772929)) (node (node (lf 4093878299) (lf 7084387492795500675124) (lf 4093878299) (lf 4093878299)) (node (lf 127008023060679) (lf 891802890870751240) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846282987) (lf 1153049056546455594) (lf 16846282987) (lf 16846282987)) (lf 3309881)) (node (node (lf 15503532199) (lf 1117015860944175200) (lf 15503532199) (lf 15503532199)) (node (lf 6241820741) (lf 1062934181702746126) (lf 6241820741) (lf 6241820741)) (node (lf 8389599349) (lf 8560280150977884684358) (lf 8389599349) (lf 8389599349)) (lf 3187075)) (node (node (lf 93696104730989123072213014) (lf 98417296883748) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9298167940976811344076) (lf 1153052355081388046) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304224768221) (lf 1035935129564659776))) (node (node (node (lf 945853788618670227) (lf 900822190524940316) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 4228243487) (lf 1112511167039520838) (lf 4228243487) (lf 4228243487)) (node (lf 108203214782563847118798886) (lf 9445723847825856102436) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3383707)) (node (node (lf 14966579355) (lf 864793390553235514) (lf 14966579355) (lf 14966579355)) (node (lf 876635) (lf 140746078633992) (lf 876635) (lf 876635)) (node (lf 69826572574823) (lf 990895278289190972) (lf 69826572574823) (lf 69826572574823)) (lf 3227975)) (node (node (lf 128105521160357) (lf 12012830728) (lf 128105521160357) (lf 128105521160357)) (node (lf 122609976631495) (lf 120952453414926) (lf 122609976631495) (lf 122609976631495)) (node (lf 16443547861) (lf 1062971565098647632) (lf 16443547861) (lf 16443547861)) (lf 1008913529116033048)) (node (node (lf 8120639541) (lf 1071946878650048548) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862871) (lf 8707709964190497603610) (lf 140202833862871) (lf 140202833862871)) (lf 9445872513900345131196) (lf 136352865214584)))) (node (node (node (node (lf 1161964990027153414) (lf 1135032463510175844) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 105016045559963) (lf 130849266098218) (lf 105016045559963) (lf 105016045559963)) (node (lf 141302345490653) (lf 8781650062872800903194) (lf 141302345490653) (lf 141302345490653)) (lf 2105473)) (node (node (lf 14429708439) (lf 1035913683719208988) (lf 14429708439) (lf 14429708439)) (node (lf 17248559293) (lf 1071978764487606323) (lf 17248559293) (lf 17248559293)) (node (lf 66528037642341) (lf 999906875724562474) (lf 66528037642341) (lf 66528037642341)) (lf 3227925)) (node (node (lf 87650737709102135901454371) (lf 9372081002112122585152) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 5436465223) (lf 1062958370958917640) (lf 5436465223) (lf 5436465223)) (node (lf 62129856946257) (lf 8707755023276515573828) (lf 62129856946257) (lf 62129856946257)) (lf 3244381)) (node (node (lf 61027123585039) (lf 12012830734) (lf 61027123585039) (lf 61027123585039)) (node (lf 6241869851) (lf 1062957271447273486) (lf 6241869851) (lf 6241869851)) (node (lf 1153058410315284664) (lf 9445795937305731367006) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1026927928699289640))) (node (node (node (lf 7158066364012550996100) (lf 900825488791437336) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8389107771) (lf 1044938479656304700) (lf 8389107771) (lf 8389107771)) (node (lf 59930162274341) (lf 7231970443788607258660) (lf 59930162274341) (lf 59930162274341)) (lf 70926621089889)) (node (node (lf 10404369013426366930962) (lf 1117002670025932840) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 125908377215173) (lf 129749619949576) (lf 125908377215173) (lf 125908377215173)) (node (lf 1117020816129425576) (lf 130849266335786) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3359023)) (node (node (lf 125906229436549) (lf 126457259884646) (lf 125906229436549) (lf 125906229436549)) (node (lf 1513271053890756686) (lf 1153043558988234760) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2007267) (lf 9445732872617296904260) (lf 2007267) (lf 2007267)) (lf 3375473)) (node (node (lf 1466531) (lf 140754065293326) (lf 1466531) (lf 1466531)) (node (lf 12839366271999406669852) (lf 1062970465587003406) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 16846119099) (lf 109964250529850))) (node (node (node (lf 25840603750407) (lf 900812294920142876) (lf 25840603750407) (lf 25840603750407)) (node (lf 864795044787683484) (lf 1112516664463523908) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 130307497435301) (lf 8191246171619522560036) (lf 130307497435301) (lf 130307497435301)) (lf 141303956119745)) (node (node (lf 6241624093) (lf 864790092018352180) (lf 6241624093) (lf 6241624093)) (node (lf 7896134315035445444742) (lf 1044925280483049480) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389533805) (lf 7305793462074738245692) (lf 8389533805) (lf 8389533805)) (lf 3408193)) (node (node (lf 1384489) (lf 9372063005305799114848) (lf 1384489) (lf 1384489)) (node (lf 121510330785989) (lf 882795691481792526) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389566565) (lf 8707863110767084290118) (lf 8389566565) (lf 8389566565)) (lf 3539325)) (node (node (lf 1515671) (lf 882803944261713956) (lf 1515671) (lf 1515671)) (node (lf 9298154428528259072156) (lf 846761396367867930) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 139105067049149) (lf 1116999922857476160))) (node (node (node (lf 3557007385) (lf 8265006121918684200988) (lf 3557007385) (lf 3557007385)) (node (lf 17114341567) (lf 1153057307581481030) (lf 17114341567) (lf 17114341567)) (node (lf 131407277777063) (lf 8707908128071660404772) (lf 131407277777063) (lf 131407277777063)) (lf 3260681)) (node (node (lf 1302685) (lf 1135009369001164858) (lf 1302685) (lf 1302685)) (node (lf 1794253) (lf 990895278289027080) (lf 1794253) (lf 1794253)) (node (lf 69826438324271) (lf 8560280145480326545468) (lf 69826438324271) (lf 69826438324271)) (lf 3162443)) (node (node (lf 3959808043) (lf 12013142024) (lf 3959808043) (lf 3959808043)) (node (lf 1108007568553951382) (lf 130849266024462) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1040503) (lf 1153049056546455632) (lf 1040503) (lf 1040503)) (lf 878300893853155356)) (node (node (lf 3825541145) (lf 103358119960618) (lf 3825541145) (lf 3825541145)) (node (lf 8265145767599913156766) (lf 882790194729222170) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9445872510601273245884) (lf 1008922877850550356)))) (node (node (node (node (lf 1335429) (lf 1144040762276560998) (lf 1335429) (lf 1335429)) (node (lf 1126004373065261234) (lf 882808885621522483) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140752589668572) (lf 9445795899922336022554) (lf 140752589668572) (lf 140752589668572)) (lf 70927023808625)) (node (node (lf 1677910025) (lf 1144000075715706908) (lf 1677910025) (lf 1677910025)) (node (lf 17248559289) (lf 1112519965414375528) (lf 17248559289) (lf 17248559289)) (node (lf 13282196226605860044900) (lf 1153029265336860714) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3244315)) (node (node (lf 2751766563) (lf 1008923977697722454) (lf 2751766563) (lf 2751766563)) (node (lf 6375989319) (lf 127550328799240) (lf 6375989319) (lf 6375989319)) (node (lf 70926084186217) (lf 1044942872669454404) (lf 70926084186217) (lf 70926084186217)) (lf 3318163)) (node (node (lf 130854635823270) (lf 5369126926) (lf 130854635823270) (lf 130854635823270)) (node (lf 16846135515) (lf 999907975236206606) (lf 16846135515) (lf 16846135515)) (node (lf 8523849851) (lf 9445804952201567518828) (lf 8523849851) (lf 8523849851)) (lf 1135014319756378152))) (node (node (node (lf 2617319431) (lf 1035937875659374616) (lf 2617319431) (lf 2617319431)) (node (lf 4362575901) (lf 1071960077420576828) (lf 4362575901) (lf 4362575901)) (node (lf 128108474425509) (lf 8560136017098110894116) (lf 128108474425509) (lf 128108474425509)) (lf 116061638510497148659695712)) (node (node (lf 6862900449933387776138) (lf 9150611973642008690728) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8412670170696942895236) (lf 846761396367736840) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1117020815994978472) (lf 1062970465587003434) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3375413)) (node (node (lf 8412526037914533249156) (lf 139651399532656) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14430150867) (lf 1153052355081388040) (lf 14430150867) (lf 14430150867)) (node (lf 2023635) (lf 8781713136357328388164) (lf 2023635) (lf 2023635)) (lf 3391859)) (node (node (lf 93091568025198314593337380) (lf 846775146571595802) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139103322218715) (lf 1062971565098647566) (lf 139103322218715) (lf 139103322218715)) (lf 70926889492573) (lf 1144021520219095098))) (node (node (node (lf 1216014783430770703) (lf 9150341751067296202780) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1135011022429913244) (lf 1071964470836232243) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 8707908163813707907236) (lf 999889283538616356) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 1157564758855778496)) (node (node (lf 14832607389) (lf 1035937877538422836) (lf 14832607389) (lf 14832607389)) (node (lf 128106595147973) (lf 107756703268872) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127590605) (lf 8560172059089269456956) (lf 139104127590605) (lf 139104127590605)) (lf 3178821)) (node (node (lf 57727112224777) (lf 1117019159479058534) (lf 57727112224777) (lf 57727112224777)) (node (lf 134155184283858) (lf 999889283538255886) (lf 134155184283858) (lf 134155184283858)) (node (lf 7852564533) (lf 9445777909713082318918) (lf 7852564533) (lf 7852564533)) (lf 3441023)) (node (node (lf 1466519) (lf 990890335318802468) (lf 1466519) (lf 1466519)) (node (lf 53332690001951) (lf 999883785980166170) (lf 53332690001951) (lf 53332690001951)) (lf 141304224653533) (lf 117661167542358))) (node (node (node (lf 1243022086335823890) (lf 963880281889751068) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 12819226783) (lf 135805524607056) (lf 12819226783) (lf 12819226783)) (node (lf 9076870068535266394310) (lf 882808885621522474) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3195149)) (node (node (lf 1286297) (lf 109964048597056) (lf 1286297) (lf 1286297)) (node (lf 1794255) (lf 1071960072789655560) (lf 1794255) (lf 1794255)) (node (lf 110621361578709332567638062) (lf 8707863105269526151228) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3342667)) (node (node (lf 352293) (lf 135804584968200) (lf 352293) (lf 352293)) (node (lf 8120885333) (lf 103359462211598) (lf 8120885333) (lf 8120885333)) (node (lf 2089207) (lf 8707863122861712195676) (lf 2089207) (lf 2089207)) (lf 1008913529384468508)) (node (node (lf 12953526453) (lf 107764152565802) (lf 12953526453) (lf 12953526453)) (node (lf 9371950412022486253726) (lf 8781532969282489057306) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304358985967) (lf 1144030866671910996)))) (node (node (node (node (lf 1335431) (lf 138551552344176) (lf 1335431) (lf 1335431)) (node (lf 1548349) (lf 891816092325429308) (lf 1548349) (lf 1548349)) (node (lf 15504023779) (lf 891802890870800420) (lf 15504023779) (lf 15504023779)) (lf 70927023743041)) (node (node (lf 3825410057) (lf 109961766895646) (lf 3825410057) (lf 3825410057)) (node (lf 1614019) (lf 90162369511432) (lf 1614019) (lf 1614019)) (node (lf 128108608659625) (lf 1044943972181000234) (lf 128108608659625) (lf 128108608659625)) (lf 3490079)) (node (node (lf 6778331173) (lf 1035951073020133472) (lf 6778331173) (lf 6778331173)) (node (lf 6375989263) (lf 999920069864292360) (lf 6375989263) (lf 6375989263)) (node (lf 111225898279995991999184976) (lf 8191345268403510935620) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3457381)) (node (node (lf 1581225) (lf 120958292295694) (lf 1581225) (lf 1581225)) (node (lf 14967070875) (lf 120952453726222) (lf 14967070875) (lf 14967070875)) (lf 17114833147) (lf 878304193998700596))) (node (node (node (lf 13356032135) (lf 8265096191712208519192) (lf 13356032135) (lf 13356032135)) (node (lf 8389107765) (lf 1112497972765573188) (lf 8389107765) (lf 8389107765)) (node (lf 134706081112293) (lf 882795692287361060) (lf 134706081112293) (lf 134706081112293)) (lf 141304359002337)) (node (node (lf 8043618172539877081226) (lf 900825490267832366) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12027664488512300269574) (lf 1071941381091704840) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040960235) (lf 1062971565098647594) (lf 16040960235) (lf 16040960235)) (lf 3408183)) (node (node (lf 3154452519) (lf 9150593983432754987092) (lf 3154452519) (lf 3154452519)) (node (lf 14430134419) (lf 882790193923571726) (lf 14430134419) (lf 14430134419)) (node (lf 2056371) (lf 999907975236288582) (lf 2056371) (lf 2056371)) (lf 3424633)) (node (node (lf 1098981675520925874) (lf 98416626106394) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 123709890928797) (lf 1071984262045827086) (lf 123709890928797) (lf 123709890928797)) (lf 114852675792889672658419772) (lf 963877535526600768))) (node (node (node (lf 679955) (lf 8264952078723155656732) (lf 679955) (lf 679955)) (node (lf 4362592303) (lf 1153057307447263300) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 8191345250811324891172) (lf 1892455) (lf 1892455)) (lf 3227907)) (node (node (lf 52228882882575) (lf 9298167918430513791028) (lf 52228882882575) (lf 52228882882575)) (node (lf 15570903238) (lf 122052099260424) (lf 15570903238) (lf 15570903238)) (node (lf 138554371817676) (lf 891816085681651772) (lf 138554371817676) (lf 138554371817676)) (lf 3293509)) (node (node (lf 128104447402149) (lf 9372081032898448162936) (lf 128104447402149) (lf 128104447402149)) (node (lf 1761367) (lf 103358119886862) (lf 1761367) (lf 1761367)) (node (lf 16712114357) (lf 1044956066809086032) (lf 16712114357) (lf 16712114357)) (lf 878307490654584856)) (node (node (lf 1368215) (lf 1044933530847346724) (lf 1368215) (lf 1368215)) (node (lf 69825364451359) (lf 7305757414586021543962) (lf 69825364451359) (lf 69825364451359)) (lf 139104664527037) (lf 126457260564582))) (node (node (node (lf 1243039680132513816) (lf 1135017067730141212) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 1441187619047702584) (lf 1044956071842349148) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9076870067985174806694) (lf 999902477677985834) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326221)) (node (node (lf 1843357) (lf 9150593972437638709312) (lf 1843357) (lf 1843357)) (node (lf 1925315) (lf 990899676335603720) (lf 1925315) (lf 1925315)) (node (lf 140203773255855) (lf 9445777904215524180028) (lf 140203773255855) (lf 140203773255855)) (lf 3260753)) (node (node (lf 892965) (lf 130849266098184) (lf 892965) (lf 892965)) (node (lf 8120885273) (lf 1062952873400696846) (lf 8120885273) (lf 8120885273)) (node (lf 8658034793) (lf 8781695135152958406748) (lf 8658034793) (lf 8658034793)) (lf 1144021518205829148)) (node (node (lf 16711688377) (lf 7986610218) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329693) (lf 1062934181703188506) (lf 70925010329693) (lf 70925010329693)) (lf 140204578824415) (lf 123158389456992))))) (node (node (node (node (node (lf 286727) (lf 1035953271707844708) (lf 286727) (lf 286727)) (node (lf 1531963) (lf 127555362160682) (lf 1531963) (lf 1531963)) (node (lf 8657838173) (lf 9445723842328297963546) (lf 8657838173) (lf 8657838173)) (lf 9445881521099733975230)) (node (node (lf 10268893319) (lf 9371954881531346681884) (lf 10268893319) (lf 10268893319)) (node (lf 17248559295) (lf 1071977664975962163) (lf 17248559295) (lf 17248559295)) (node (lf 66528037642343) (lf 891820483057057834) (lf 66528037642343) (lf 66528037642343)) (lf 3293455)) (node (node (lf 1843393) (lf 1144019866925006912) (lf 1843393) (lf 1843393)) (node (lf 15906480325) (lf 1153029265336860680) (lf 15906480325) (lf 15906480325)) (node (lf 1144045712428351662) (lf 8117459212916736180292) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3227993)) (node (node (lf 34637770743823) (lf 98417296834574) (lf 34637770743823) (lf 34637770743823)) (node (lf 1549304248956272664) (lf 990899676335603726) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 141303956185273) (lf 8707908159957497610334) (lf 141303956185273) (lf 141303956185273)) (lf 109962438205480))) (node (node (node (lf 1335443) (lf 1144052856904466556) (lf 1335443) (lf 1335443)) (node (lf 4094124085) (lf 990895284127760444) (lf 4094124085) (lf 4094124085)) (node (lf 59930430971973) (lf 1062939679261016100) (lf 59930430971973) (lf 59930430971973)) (lf 70926889525345)) (node (node (lf 10404224882845128286226) (lf 1026930677478359080) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1459221260487139394) (lf 120952453185544) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 136904835899561) (lf 122052099571754) (lf 136904835899561) (lf 136904835899561)) (lf 3244331)) (node (node (lf 99517145063557) (lf 1035953272043389028) (lf 99517145063557) (lf 99517145063557)) (node (lf 184724396580942) (lf 1044957166320730120) (lf 184724396580942) (lf 184724396580942)) (node (lf 111830139851395718072385586) (lf 8560289157077627813956) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3309933)) (node (node (lf 417811) (lf 130849266098190) (lf 417811) (lf 417811)) (node (lf 68725987057693) (lf 140746078945294) (lf 68725987057693) (lf 68725987057693)) (lf 17114816731) (lf 1135014320561684532))) (node (node (node (lf 145138219417609) (lf 1143997876692451352) (lf 145138219417609) (lf 145138219417609)) (node (lf 139100906021021) (lf 1112510067393658948) (lf 139100906021021) (lf 139100906021021)) (node (lf 128108474179749) (lf 8781532974780047196196) (lf 128108474179749) (lf 128108474179749)) (lf 141304224751841)) (node (node (lf 6241361947) (lf 837768494254080052) (lf 6241361947) (lf 6241361947)) (node (lf 127008023109831) (lf 90165322481672) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941613) (lf 1071986461069115434) (lf 1941613) (lf 1941613)) (lf 3440955)) (node (node (lf 15503515811) (lf 1135030259722092640) (lf 15503515811) (lf 15503515811)) (node (lf 761941) (lf 1071941381091704846) (lf 761941) (lf 761941)) (node (lf 8121131109) (lf 8707854103567829532742) (lf 8121131109) (lf 8121131109)) (lf 3219847)) (node (node (lf 1515699) (lf 135800692228132) (lf 1515699) (lf 1515699)) (node (lf 8265136760400524181660) (lf 6936714446720102334490) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304224768189) (lf 105562445316160))) (node (node (node (lf 1946361875) (lf 837755300114546716) (lf 1946361875) (lf 1946361875)) (node (lf 8523341871) (lf 1112516664597741638) (lf 8523341871) (lf 8523341871)) (node (lf 131407277777123) (lf 8560289139485441769508) (lf 131407277777123) (lf 131407277777123)) (lf 3178761)) (node (node (lf 14966579351) (lf 9298023806540972556346) (lf 14966579351) (lf 14966579351)) (node (lf 1486246157188972610) (lf 882808885621522440) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 62129856897071) (lf 1062952873400860732) (lf 62129856897071) (lf 62129856897071)) (lf 3260743)) (node (node (lf 15637881001) (lf 16576233480) (lf 15637881001) (lf 15637881001)) (node (lf 118211661586583) (lf 122052099260430) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547829) (lf 1153043558988234832) (lf 16443547829) (lf 16443547829)) (lf 107212585173016)) (node (node (lf 4362543145) (lf 1071955128611618852) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862863) (lf 8781496940485470027802) (lf 140202833862863) (lf 140202833862863)) (lf 9445872513900345000124) (lf 138551888470140)))) (node (node (node (node (lf 1106053) (lf 126456924340326) (lf 1106053) (lf 1106053)) (node (lf 138001394393243) (lf 130853897093162) (lf 138001394393243) (lf 138001394393243)) (node (lf 15101321437) (lf 8707908122574102265882) (lf 15101321437) (lf 15101321437)) (lf 70927023841401)) (node (node (lf 14429642887) (lf 9150620974244193681436) (lf 14429642887) (lf 14429642887)) (node (lf 17248559293) (lf 1062977062656868403) (lf 17248559293) (lf 17248559293)) (node (lf 62129454227497) (lf 1044942872669356074) (lf 62129454227497) (lf 62129454227497)) (lf 3277077)) (node (node (lf 11208532131) (lf 1008922878186094676) (lf 11208532131) (lf 11208532131)) (node (lf 6376005711) (lf 1153030364848504840) (lf 6376005711) (lf 6376005711)) (node (lf 70926084202601) (lf 9445624786226239815748) (lf 70926084202601) (lf 70926084202601)) (lf 3277149)) (node (node (lf 11142328850567594852390) (lf 16576233486) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6376087579) (lf 1071964470836232206) (lf 6376087579) (lf 6376087579)) (node (lf 1121531563521933496) (lf 9445804944504986124382) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 1035935127954047016))) (node (node (node (lf 13221798021) (lf 954873082366558232) (lf 13221798021) (lf 13221798021)) (node (lf 68723570860061) (lf 1062952873400696883) (lf 68723570860061) (lf 68723570860061)) (node (lf 107598678076773038304280612) (lf 7305757420083579682852) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 70926621089857)) (node (node (lf 10404369013426501148690) (lf 9371954888128416448552) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 8412670172896167502018) (lf 130849265795080) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1049465172316979368) (lf 140746078945322) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3440943)) (node (node (lf 810740302977712260) (lf 1117019164847833190) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 184725470445649) (lf 1062977062656868360) (lf 184725470445649) (lf 184725470445649)) (node (lf 2007251) (lf 8707908145663846449220) (lf 2007251) (lf 2007251)) (lf 3457393)) (node (node (lf 1466515) (lf 84665818234906) (lf 1466515) (lf 1466515)) (node (lf 12839492374438441861148) (lf 1071977664975962126) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 9372081034554964132026) (lf 954870335869190202))) (node (node (node (lf 1215997190170861574) (lf 8412471988117571960860) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1135012671898730676) (lf 1062957271447273523) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 134705543946405) (lf 8707755005684329529380) (lf 134705543946405) (lf 134705543946405)) (lf 1157564759124410592)) (node (node (lf 12684861595) (lf 9298023803242437673012) (lf 12684861595) (lf 12684861595)) (node (lf 8486430125394151096454) (lf 1062939679260966920) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389501029) (lf 882808886426894396) (lf 8389501029) (lf 8389501029)) (lf 3440961)) (node (node (lf 57727112241161) (lf 1035953266137808996) (lf 57727112241161) (lf 57727112241161)) (node (lf 134705007206597) (lf 891802890870751246) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389566549) (lf 8781650087062056714310) (lf 8389566549) (lf 8389566549)) (lf 3359103)) (node (node (lf 2023609) (lf 1112496871106445348) (lf 2023609) (lf 2023609)) (node (lf 9298167940976408625308) (lf 882790193923702810) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304224719085) (lf 1135014321366990912))) (node (node (node (lf 5704491033) (lf 864776897878818844) (lf 5704491033) (lf 5704491033)) (node (lf 12819325103) (lf 120958292295760) (lf 12819325103) (lf 12819325103)) (node (lf 128108608413863) (lf 8781713118765142343716) (lf 128108608413863) (lf 128108608413863)) (lf 3293449)) (node (node (lf 15100797081) (lf 1144016568390123578) (lf 15100797081) (lf 15100797081)) (node (lf 1925325) (lf 999902477677985800) (lf 1925325) (lf 1925325)) (node (lf 69826438291503) (lf 8707854098070271393852) (lf 69826438291503) (lf 69826438291503)) (lf 3195211)) (node (node (lf 7181033515) (lf 16576544776) (lf 7181033515) (lf 7181033515)) (node (lf 1108003719927611542) (lf 140746078633998) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 974951) (lf 1071986461069115472) (lf 974951) (lf 974951)) (lf 878307490923020316)) (node (node (lf 8120639529) (lf 103366105989162) (lf 8120639529) (lf 8120639529)) (node (lf 9371954918371161194654) (lf 8117450182627737239578) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 2089087) (lf 116561319690324)))) (node (node (node (node (lf 1597573) (lf 136348770959472) (lf 1597573) (lf 1597573)) (node (lf 9224227824150620029082) (lf 882808893070671932) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6913040483) (lf 9445804907121590779930) (lf 6913040483) (lf 6913040483)) (lf 70927023808609)) (node (node (lf 1677910025) (lf 9298275991627431346204) (lf 1677910025) (lf 1677910025)) (node (lf 2105537) (lf 1153057309863182440) (lf 2105537) (lf 2105537)) (node (lf 13282196226605860044840) (lf 108857020432426) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3277083)) (node (node (lf 3557072931) (lf 1035945575461994582) (lf 3557072931) (lf 3557072931)) (node (lf 7449731143) (lf 129749620490248) (lf 7449731143) (lf 7449731143)) (node (lf 62129722695761) (lf 1062957271447371844) (lf 62129722695761) (lf 62129722695761)) (lf 3514795)) (node (node (lf 12953444521) (lf 12013142030) (lf 12953444521) (lf 12953444521)) (node (lf 14832853147) (lf 1062958370958917646) (lf 14832853147) (lf 14832853147)) (lf 8389615723) (lf 109964250431534))) (node (node (node (lf 4764803079) (lf 109961364242456) (lf 4764803079) (lf 4764803079)) (node (lf 8389140541) (lf 1153024867290284083) (lf 8389140541) (lf 8389140541)) (node (lf 130307497681093) (lf 8707709969688055742500) (lf 130307497681093) (lf 130307497681093)) (lf 116061638510497148122693696)) (node (node (lf 8043492070650799079562) (lf 1035920280788975656) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8412670172895966150788) (lf 84667764260872) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925227) (lf 1071977664975962154) (lf 1925227) (lf 1925227)) (lf 3391797)) (node (node (lf 1026919682161262724) (lf 1144050658216755320) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14698586323) (lf 738675003700232206) (lf 14698586323) (lf 14698586323)) (node (lf 2023603) (lf 9445795923012080205892) (lf 2023603) (lf 2023603)) (lf 3252619)) (node (node (lf 103916265447589) (lf 846761400327438362) (lf 103916265447589) (lf 103916265447589)) (node (lf 139103053766869) (lf 1071978764487606286) (lf 139103053766869) (lf 139103053766869)) (lf 70926889492541) (lf 109964048818240))) (node (node (node (lf 1204243) (lf 6862999529118679597084) (lf 1204243) (lf 1204243)) (node (lf 1135012671898681500) (lf 1071964471440556100) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 9003056068993060733092) (lf 1044925280483409956) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 1157563659344150720)) (node (node (lf 120958896808090) (lf 109963243290676) (lf 120958896808090) (lf 120958896808090)) (node (lf 127556839325892) (lf 108856349114376) (lf 127556839325892) (lf 127556839325892)) (node (lf 1135037413930598604) (lf 8707746011679214305340) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3195205)) (node (node (lf 57728185999369) (lf 1135043453861691504) (lf 57728185999369) (lf 57728185999369)) (node (lf 134154714497220) (lf 1044925280483049486) (lf 134154714497220) (lf 134154714497220)) (node (lf 16980582645) (lf 8781713137456840015942) (lf 16980582645) (lf 16980582645)) (lf 3473791)) (node (node (lf 1564839) (lf 1112510065246175268) (lf 1564839) (lf 1564839)) (node (lf 69825498701855) (lf 1071941381091835930) (lf 69825498701855) (lf 69825498701855)) (lf 141304224653501) (lf 123158725681248))) (node (node (node (lf 1243039678521868306) (lf 1008916278163537948) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 17114325167) (lf 130849266335795) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266394278) (lf 891816085010481194) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244301)) (node (node (lf 12953297049) (lf 1117002671636545600) (lf 12953297049) (lf 12953297049)) (node (lf 1925327) (lf 1153024867290284040) (lf 1925327) (lf 1925327)) (node (lf 140203773485231) (lf 9445732868219250393148) (lf 140203773485231) (lf 140203773485231)) (lf 3178833)) (node (node (lf 499755) (lf 135805256138760) (lf 499755) (lf 499755)) (node (lf 5839167513) (lf 990895278289027086) (lf 5839167513) (lf 5839167513)) (node (lf 2023655) (lf 8781650099156684619868) (lf 2023655) (lf 2023655)) (lf 107212853608476)) (node (node (lf 12416622761) (lf 135802839924778) (lf 12416622761) (lf 12416622761)) (node (lf 1843297) (lf 8781541976481743814682) (lf 1843297) (lf 1843297)) (lf 141304358887647) (lf 1008923977362178134)))) (node (node (node (node (lf 1597575) (lf 139651063988336) (lf 1597575) (lf 1597575)) (node (lf 35738222026805) (lf 1112497972228702268) (lf 35738222026805) (lf 35738222026805)) (node (lf 15772475619) (lf 90165322530852) (lf 15772475619) (lf 15772475619)) (lf 70927023611969)) (node (node (lf 12349284502) (lf 900818892795314216) (lf 12349284502) (lf 12349284502)) (node (lf 1630403) (lf 2818686984) (lf 1630403) (lf 1630403)) (node (lf 136904835915977) (lf 1062958370958917674) (lf 136904835915977) (lf 136904835915977)) (lf 3359011)) (node (node (lf 55528894308389) (lf 123158725001312) (lf 55528894308389) (lf 55528894308389)) (node (lf 7449731087) (lf 1044956066809085960) (lf 7449731087) (lf 7449731087)) (node (lf 13577380161132323242088) (lf 8560280149878373056580) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3359079)) (node (node (lf 12886327464) (lf 135804450734094) (lf 12886327464) (lf 12886327464)) (node (lf 14698569883) (lf 122052099571726) (lf 14698569883) (lf 14698569883)) (lf 16980599019) (lf 878307492533633076))) (node (node (node (lf 108862792450183) (lf 9150539907251877609496) (lf 108862792450183) (lf 108862792450183)) (node (lf 8389107741) (lf 107764152664132) (lf 8389107741) (lf 8389107741)) (node (lf 130307766132933) (lf 8117450188125295378468) (lf 130307766132933) (lf 130307766132933)) (lf 141304359002305)) (node (node (lf 1286173) (lf 1008916279371497518) (lf 1286173) (lf 1286173)) (node (lf 12027736546106338197510) (lf 90162772344840) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726115) (lf 1071978764487606314) (lf 15906726115) (lf 15906726115)) (lf 3424567)) (node (node (lf 6912548903) (lf 1144030862041284692) (lf 6912548903) (lf 6912548903)) (node (lf 8043744303020015894674) (lf 84667764260878) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859795) (lf 1062958370958999622) (lf 1859795) (lf 1859795)) (lf 3449251)) (node (node (lf 1098979476296319140) (lf 135800021450778) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 139103322218701) (lf 1153049056546455566) (lf 139103322218701) (lf 139103322218701)) (lf 114852675792889672121417788) (lf 1008911878976176192))) (node (node (node (lf 10403111059) (lf 810733702350274588) (lf 10403111059) (lf 10403111059)) (node (lf 4362592287) (lf 108863664291910) (lf 4362592287) (lf 4362592287)) (node (lf 57731273482311) (lf 8560280132286187012132) (lf 57731273482311) (lf 57731273482311)) (lf 3318163)) (node (node (lf 10551960982613777399830) (lf 1116991671688364084) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15570903236) (lf 127550328487944) (lf 15570903236) (lf 15570903236)) (node (lf 1135037413930598604) (lf 8117459208518689669180) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3342661)) (node (node (lf 15637749927) (lf 16576004104) (lf 15637749927) (lf 15637749927)) (node (lf 6376054855) (lf 107756703268878) (lf 6376054855) (lf 6376054855)) (node (lf 16980549861) (lf 1062970465587003472) (lf 16980549861) (lf 16980549861)) (lf 109964250251288)) (node (node (lf 9076653869361316282518) (lf 1062939679261089828) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105785658228184424664186958) (lf 8117414153830718210074) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 139104664395965) (lf 13422911600))) (node (node (node (lf 2080579607) (lf 8412724189696705167388) (lf 2080579607) (lf 2080579607)) (node (lf 11806492703664705601592) (lf 1044956067815817308) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1908841) (lf 1044938474622779434) (lf 1908841) (lf 1908841)) (lf 3162383)) (node (node (lf 15101075613) (lf 9298167925027583557696) (lf 15101075613) (lf 15101075613)) (node (lf 1925339) (lf 999906875724562440) (lf 1925339) (lf 1925339)) (node (lf 1144045712696983758) (lf 8781713131959281877052) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3293521)) (node (node (lf 892989) (lf 135805658841096) (lf 892989) (lf 892989)) (node (lf 8120967253) (lf 1071960072789655566) (lf 8120967253) (lf 8120967253)) (node (lf 8121032761) (lf 9445777921807710224476) (lf 8121032761) (lf 8121032761)) (lf 878300893987373086)) (node (node (lf 12416524441) (lf 16576544810) (lf 12416524441) (lf 12416524441)) (node (lf 6510338129) (lf 1071941381092147226) (lf 6510338129) (lf 6510338129)) (lf 140204578824383) (lf 1117015862219309152))))) (node (node (node (node (node (lf 548871) (lf 125357412712548) (lf 548871) (lf 548871)) (node (lf 33539064422427) (lf 127551335628842) (lf 33539064422427) (lf 33539064422427)) (node (lf 70925010313297) (lf 8560289133987883630618) (lf 70925010313297) (lf 70925010313297)) (lf 9445881518900173848766)) (node (node (lf 14429659287) (lf 1026906484464451612) (lf 14429659287) (lf 14429659287)) (node (lf 12953559225) (lf 1153042462899437660) (lf 12953559225) (lf 12953559225)) (node (lf 62129454243881) (lf 107757508788266) (lf 62129454243881) (lf 62129454243881)) (lf 3326223)) (node (node (lf 1008911880251736216) (lf 9298276011418640646208) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 15906611405) (lf 108857020432392) (lf 15906611405) (lf 15906611405)) (node (lf 62129856946281) (lf 8191246189211708604484) (lf 62129856946281) (lf 62129856946281)) (lf 3178845)) (node (node (lf 61026049810447) (lf 135800692178958) (lf 61026049810447) (lf 61026049810447)) (node (lf 1549304248956256280) (lf 999906875724562446) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 1153058410315284712) (lf 9445777922907221852254) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 109964250382376))) (node (node (node (lf 1597587) (lf 900805697581842456) (lf 1597587) (lf 1597587)) (node (lf 33539064504349) (lf 999902477677985843) (lf 33539064504349) (lf 33539064504349)) (node (lf 59930430971941) (lf 1071946878649974820) (lf 59930430971941) (lf 59930430971941)) (lf 70926889525313)) (node (node (lf 10404368998033204142098) (lf 1035937876733116456) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 178126521409602) (lf 122052099031048) (lf 178126521409602) (lf 178126521409602)) (node (lf 136904835670185) (lf 127550328799274) (lf 136904835670185) (lf 136904835670185)) (lf 3309867)) (node (node (lf 125906229469349) (lf 125357748256868) (lf 125906229469349) (lf 125906229469349)) (node (lf 184725470322766) (lf 1062971565098647560) (lf 184725470322766) (lf 184725470322766)) (node (lf 2023669) (lf 8707863109667572662340) (lf 2023669) (lf 2023669)) (lf 3285391)) (node (node (lf 1482931) (lf 135805658841102) (lf 1482931) (lf 1482931)) (node (lf 68725718556701) (lf 999920069864292366) (lf 68725718556701) (lf 68725718556701)) (lf 17114816699) (lf 1144021519816441908))) (node (node (node (lf 1269899) (lf 6862945485923151052828) (lf 1269899) (lf 1269899)) (node (lf 139101174472885) (lf 1044942872669356083) (lf 139101174472885) (lf 139101174472885)) (node (lf 134706081079493) (lf 9445615761434799013924) (lf 134706081079493) (lf 134706081079493)) (lf 141304224751809)) (node (node (lf 499741) (lf 9297996781644673400884) (lf 499741) (lf 499741)) (node (lf 127008023044231) (lf 990882084149297160) (lf 127008023044231) (lf 127008023044231)) (node (lf 68727060930661) (lf 1153051255569743914) (lf 68727060930661) (lf 68727060930661)) (lf 3350935)) (node (node (lf 15503581351) (lf 1144037459111051360) (lf 15503581351) (lf 15503581351)) (node (lf 696389) (lf 90162772344846) (lf 696389) (lf 696389)) (node (lf 8121131093) (lf 8781641079862801956934) (lf 8121131093) (lf 8121131093)) (lf 3391869)) (node (node (lf 1564857) (lf 846775147242684452) (lf 1564857) (lf 1564857)) (node (lf 9298167940976811344028) (lf 738675006653104154) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 139105067180253) (lf 107215269527616))) (node (node (node (lf 5704458259) (lf 9297996768450533867548) (lf 5704458259) (lf 5704458259)) (node (lf 12953575611) (lf 1062958370958917683) (lf 12953575611) (lf 12953575611)) (node (lf 128108608643271) (lf 8707863092075386617892) (lf 128108608643271) (lf 128108608643271)) (lf 3211529)) (node (node (lf 14966841503) (lf 1035937877941076026) (lf 14966841503) (lf 14966841503)) (node (lf 1695949) (lf 891816085010481160) (lf 1695949) (lf 1695949)) (node (lf 69826572574767) (lf 1071960072789819452) (lf 69826572574767) (lf 69826572574767)) (lf 3293511)) (node (node (lf 1044936279962468516) (lf 103358119960584) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 122609976533143) (lf 127550328487950) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443416757) (lf 1062977062656868432) (lf 16443416757) (lf 16443416757)) (lf 1116999920173121560)) (node (node (lf 4362543129) (lf 1112519960850972708) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862815) (lf 9445579727140221845530) (lf 140202833862815) (lf 140202833862815)) (lf 9445872513899808129212) (lf 139651400097918)))) (node (node (node (node (lf 1138821) (lf 1117019164512288870) (lf 1138821) (lf 1138821)) (node (lf 138001528610971) (lf 140746078707754) (lf 138001528610971) (lf 138001528610971)) (node (lf 17248821471) (lf 9445777885523826507802) (lf 17248821471) (lf 17248821471)) (lf 70927023841393)) (node (node (lf 7895918115861830975622) (lf 1116978477548830748) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1581241) (lf 1062977063395098728) (lf 1581241) (lf 1581241)) (node (lf 66527500738601) (lf 1062957271447273514) (lf 66527500738601) (lf 66527500738601)) (lf 3162395)) (node (node (lf 15235063971) (lf 116561655234644) (lf 15235063971) (lf 15235063971)) (node (lf 7449747535) (lf 120952453726216) (lf 7449747535) (lf 7449747535)) (node (lf 62129856913489) (lf 990899676335702084) (lf 62129856913489) (lf 62129856913489)) (lf 3342685)) (node (node (lf 16040452263) (lf 103358119960590) (lf 16040452263) (lf 16040452263)) (node (lf 14967087323) (lf 1153029265336860686) (lf 14967087323) (lf 14967087323)) (node (lf 1153058410315186360) (lf 8781713156148537688168) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 107213658914856))) (node (node (node (lf 1105927) (lf 963880281621315608) (lf 1105927) (lf 1105927)) (node (lf 4362575925) (lf 1062952874139287612) (lf 4362575925) (lf 4362575925)) (node (lf 130307766132963) (lf 846766895268331556) (lf 130307766132963) (lf 130307766132963)) (lf 70926620958785)) (node (node (lf 102814874558611) (lf 8486529186987256873000) (lf 102814874558611) (lf 102814874558611)) (node (lf 7822338331541218279556) (lf 140746078404616) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9150634525732254580904) (lf 999920069864292394) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3457327)) (node (node (lf 1026919682362613922) (lf 136352864600176) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 5839167571) (lf 1071986461069115400) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 8781695121958818873412) (lf 2007219) (lf 2007219)) (lf 3482023)) (node (node (lf 1482805) (lf 98416625795098) (lf 1482805) (lf 1482805)) (node (lf 12839492374438441811996) (lf 1153042459476590606) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 2072701) (lf 107214866874426))) (node (node (node (lf 1216014782356905990) (lf 8486258964412544385052) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 9298023808194401697948) (lf 1062957276212330564) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9003074085041039229124) (lf 8781541981979301953572) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 1157564759124410560)) (node (node (lf 14832345243) (lf 954873084245606452) (lf 14832345243) (lf 14832345243)) (node (lf 8486466154191170060422) (lf 1071946878649925640) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429788193594314408036) (lf 8117450201319434911804) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3522881)) (node (node (lf 31338833158153) (lf 9150621013826612281444) (lf 31338833158153) (lf 31338833158153)) (node (lf 1098999269653364932) (lf 90165322481678) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389566517) (lf 9445732873716808532038) (lf 8389566517) (lf 8389566517)) (lf 3383707)) (node (node (lf 1564851) (lf 90167940087844) (lf 1564851) (lf 1564851)) (node (lf 53332690034775) (lf 84667764391962) (lf 53332690034775) (lf 53332690034775)) (lf 141304224719069) (lf 1144021520621748288))) (node (node (node (lf 5704687641) (lf 9150449837458353291292) (lf 5704687641) (lf 5704687641)) (node (lf 12819325087) (lf 135805256138832) (lf 12819325087) (lf 12819325087)) (node (lf 131407143526599) (lf 9445795905419894161444) (lf 131407143526599) (lf 131407143526599)) (lf 3326217)) (node (node (lf 1581215) (lf 954873085050912832) (lf 1581215) (lf 1581215)) (node (lf 1679499) (lf 1044938474622779400) (lf 1679499) (lf 1679499)) (node (lf 110621361578709332567834702) (lf 8781641074365243818044) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3244363)) (node (node (lf 7181000739) (lf 120952453488648) (lf 7181000739) (lf 7181000739)) (node (lf 1108007568553853078) (lf 882808885621522446) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 974935) (lf 1153052355081388112) (lf 974935) (lf 974935)) (lf 954870333855924252)) (node (node (lf 8120639513) (lf 103362079457322) (lf 8120639513) (lf 8120639513)) (node (lf 9371954918371161129118) (lf 8560172040397571784730) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70927023726687) (lf 1117009268907638868)))) (node (node (node (node (lf 1138823) (lf 136347495825475) (lf 1138823) (lf 1138823)) (node (lf 1126003273486450842) (lf 882808889044140092) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6778806307) (lf 846766893926006820) (lf 6778806307) (lf 6778806307)) (lf 70927023808577)) (node (node (lf 3825410057) (lf 9372062967922403770396) (lf 3825410057) (lf 3825410057)) (node (lf 565315) (lf 1071986461069115443) (lf 565315) (lf 565315)) (node (lf 13282196226605860028456) (lf 990900775847247914) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3359007)) (node (node (lf 6778298403) (lf 1117010368754810966) (lf 6778298403) (lf 6778298403)) (node (lf 5302181903) (lf 130849266335752) (lf 5302181903) (lf 5302181903)) (node (lf 70926084186193) (lf 1071964470836330564) (lf 70926084186193) (lf 70926084186193)) (lf 3375461)) (node (node (lf 1433769) (lf 16576544782) (lf 1433769) (lf 1433769)) (node (lf 14967070931) (lf 1071965570347876366) (lf 14967070931) (lf 14967070931)) (lf 8389615675) (lf 107214061568046))) (node (node (node (lf 4764852231) (lf 1117002668952191000) (lf 4764852231) (lf 4764852231)) (node (lf 68723839311901) (lf 1153024870713393212) (lf 68723839311901) (lf 68723839311901)) (node (lf 130307497681061) (lf 8781496945983028166692) (lf 130307497681061) (lf 130307497681061)) (lf 116061638510494949099438144)) (node (node (lf 8043618172539944263818) (lf 9150620980841263448104) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1630279) (lf 990876586591076360) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 1153042459476590634) (lf 7449976939) (lf 7449976939)) (lf 3473717)) (node (node (lf 1026919682362613892) (lf 8265105231896812109908) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14295916691) (lf 84665214124046) (lf 14295916691) (lf 14295916691)) (node (lf 2056419) (lf 9445804930211334963268) (lf 2056419) (lf 2056419)) (lf 3375481)) (node (node (lf 134702859460773) (lf 882803943590625306) (lf 134702859460773) (lf 134702859460773)) (node (lf 123709890928845) (lf 1153043558988234766) (lf 123709890928845) (lf 123709890928845)) (lf 70926889361469) (lf 109964250579008))) (node (node (node (lf 188435) (lf 7084360458003596869660) (lf 188435) (lf 188435)) (node (lf 1564735) (lf 1112519962998456388) (lf 1564735) (lf 1564735)) (node (lf 9003074083391570215076) (lf 1062939679261327396) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162371)) (node (node (lf 1302559) (lf 1008905280094470196) (lf 1302559) (lf 1302559)) (node (lf 13490503876) (lf 5369053192) (lf 13490503876) (lf 13490503876)) (node (lf 138554371817700) (lf 8781532987974186729532) (lf 138554371817700) (lf 138554371817700)) (lf 3227973)) (node (node (lf 10920940896786378440740) (lf 1144050653250650224) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1098999269653364932) (lf 1062939679260966926) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712114405) (lf 9445795924111591833670) (lf 16712114405) (lf 16712114405)) (lf 3309953)) (node (node (lf 1564823) (lf 999889283538378788) (lf 1564823) (lf 1564823)) (node (lf 69825364451415) (lf 1153006175592464410) (lf 69825364451415) (lf 69825364451415)) (lf 141304224522429) (lf 125357748936804))) (node (node (node (lf 1243039680132481042) (lf 109961632677916) (lf 1243039680132481042) (lf 1243039680132481042)) (node (lf 17114325151) (lf 130853897093200) (lf 17114325151) (lf 17114325151)) (node (lf 9076843046387410583718) (lf 103359462211626) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3260685)) (node (node (lf 15100780697) (lf 8412724209487914467392) (lf 15100780697) (lf 15100780697)) (node (lf 1695883) (lf 891820483057057800) (lf 1695883) (lf 1695883)) (node (lf 140203773452495) (lf 8707908141265799938108) (lf 140203773452495) (lf 140203773452495)) (lf 3211601)) (node (node (lf 892971) (lf 129754385448968) (lf 892971) (lf 892971)) (node (lf 8120967255) (lf 999902477677985806) (lf 8120967255) (lf 8120967255)) (node (lf 2023639) (lf 9445732885811436437596) (lf 2023639) (lf 2023639)) (lf 1116999920441557020)) (node (node (lf 12416622745) (lf 108856349188138) (lf 12416622745) (lf 12416622745)) (node (lf 6510338141) (lf 990876586591518746) (lf 6510338141) (lf 6510338141)) (lf 141304358887615) (lf 117660831318102)))) (node (node (node (node (lf 1204363) (lf 1135043458626453624) (lf 1204363) (lf 1204363)) (node (lf 4362575931) (lf 103366106153020) (lf 4362575931) (lf 4362575931)) (node (lf 15504007331) (lf 990882084149346340) (lf 15504007331) (lf 15504007331)) (lf 70926889590897)) (node (node (lf 1269787) (lf 900825489865179176) (lf 1269787) (lf 1269787)) (node (lf 1728707) (lf 103358119657480) (lf 1728707) (lf 1728707)) (node (lf 136904835915945) (lf 1071965570347876394) (lf 136904835915945) (lf 136904835915945)) (lf 3375401)) (node (node (lf 6778429477) (lf 1117015866312949856) (lf 6778429477) (lf 6778429477)) (node (lf 14966972615) (lf 1062970465587003400) (lf 14966972615) (lf 14966972615)) (node (lf 13577380161132323209296) (lf 8707854102468317904964) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3539303)) (node (node (lf 434227) (lf 127550328561678) (lf 434227) (lf 434227)) (node (lf 16846119067) (lf 127550328799246) (lf 16846119067) (lf 16846119067)) (lf 16980599003) (lf 109964250480692))) (node (node (node (lf 1188972293469052934) (lf 8265105198911463276568) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 106115557187765) (lf 990899676335603763) (lf 106115557187765) (lf 106115557187765)) (node (lf 130307766132901) (lf 8191237164420267802660) (lf 130307766132901) (lf 130307766132901)) (lf 141304358969569)) (node (node (lf 237595) (lf 1117002670428586030) (lf 237595) (lf 237595)) (node (lf 98531217821735768159698950) (lf 846766893925957640) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846266603) (lf 1062977062656868394) (lf 16846266603) (lf 16846266603)) (lf 3473719)) (node (node (lf 3154436131) (lf 9150593984532266614870) (lf 3154436131) (lf 3154436131)) (node (lf 1744981) (lf 990876586591076366) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 1153030364848586822) (lf 1859763) (lf 1859763)) (lf 3473785)) (node (node (lf 1098981675319574692) (lf 1062947928685772826) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 139103322218653) (lf 1071986461069115406) (lf 139103322218653) (lf 139103322218653)) (lf 114852675792886373586534460) (lf 1008913531800387648))) (node (node (node (lf 14161207443) (lf 9297969746852769595420) (lf 14161207443) (lf 14161207443)) (node (lf 8523358271) (lf 135802974240838) (lf 8523358271) (lf 8523358271)) (node (lf 61029942616135) (lf 8707854084876131860516) (lf 61029942616135) (lf 61029942616135)) (lf 3326211)) (node (node (lf 10671579287) (lf 1135006070466281524) (lf 10671579287) (lf 10671579287)) (node (lf 745551) (lf 129749620178952) (lf 745551) (lf 745551)) (node (lf 138554371768524) (lf 8707755018878469062716) (lf 138554371768524) (lf 138554371768524)) (lf 3162439)) (node (node (lf 12416524453) (lf 98417296834568) (lf 12416524453) (lf 12416524453)) (node (lf 5839052823) (lf 108856349114382) (lf 5839052823) (lf 5839052823)) (node (lf 16980549845) (lf 1071977664975962192) (lf 16980549845) (lf 16980549845)) (lf 954870333587488792)) (node (node (lf 4362543157) (lf 1062947929356861476) (lf 4362543157) (lf 4362543157)) (node (lf 123710025195735) (lf 8191201130125690634266) (lf 123710025195735) (lf 123710025195735)) (lf 139104127525053) (lf 13423370352))) (node (node (node (lf 5838675991) (lf 1008892085954936860) (lf 5838675991) (lf 5838675991)) (node (lf 1441222253865320508) (lf 1062970465587003443) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 62129454243941) (lf 1062952873400696874) (lf 62129454243941) (lf 62129454243941)) (lf 3211535)) (node (node (lf 1581209) (lf 9371954901322555981888) (lf 1581209) (lf 1581209)) (node (lf 1925259) (lf 1044942872669356040) (lf 1925259) (lf 1925259)) (node (lf 1144045712696983726) (lf 9445795918614033694780) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3342673)) (node (node (lf 1351139265865924644) (lf 140754065293320) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 6510256153) (lf 1153024867290284046) (lf 6510256153) (lf 6510256153)) (node (lf 113643749955258445950943288) (lf 8781713149551467921500) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 954870333990141982)) (node (node (lf 16711622825) (lf 120952453488682) (lf 16711622825) (lf 16711622825)) (node (lf 8657838175) (lf 8560280126788628873242) (lf 8657838175) (lf 8657838175)) (lf 140203773386943) (lf 1117015865977405536))))) (node (node (node (node (node (lf 548883) (lf 1117018065000661092) (lf 548883) (lf 548883)) (node (lf 94905178124558541550665770) (lf 129754385449002) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8657838161) (lf 8707863086577828479002) (lf 8657838161) (lf 8657838161)) (lf 9408965512754617893054)) (node (node (lf 14429642899) (lf 9150611967044938924060) (lf 14429642899) (lf 14429642899)) (node (lf 1581245) (lf 1062971569863491678) (lf 1581245) (lf 1581245)) (node (lf 66527500754985) (lf 990899676335603754) (lf 66527500754985) (lf 66527500754985)) (lf 3195157)) (node (node (lf 1335331) (lf 9372062987713613070400) (lf 1335331) (lf 1335331)) (node (lf 1695823) (lf 990900775847247880) (lf 1695823) (lf 1695823)) (node (lf 70926084202605) (lf 8560181070686570725444) (lf 70926084202605) (lf 70926084202605)) (lf 3195229)) (node (node (lf 61026049777679) (lf 3422896142) (lf 61026049777679) (lf 61026049777679)) (node (lf 6376104027) (lf 1044942872669356046) (lf 6376104027) (lf 6376104027)) (node (lf 9445854497302812360888) (lf 8781713150650979549278) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 1008913530189774888))) (node (node (node (lf 1597603) (lf 900818891721572376) (lf 1597603) (lf 1597603)) (node (lf 4094124061) (lf 999902479355985980) (lf 4094124061) (lf 4094124061)) (node (lf 57731139018789) (lf 1153011673150603300) (lf 57731139018789) (lf 57731139018789)) (lf 70926889394241)) (node (node (lf 10404369013426501156891) (lf 109962437984296) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 178127595151426) (lf 127550328258568) (lf 178127595151426) (lf 178127595151426)) (node (lf 1117020816129425608) (lf 129749620490282) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3391789)) (node (node (lf 125905424130181) (lf 1117018065336205412) (lf 125905424130181) (lf 125905424130181)) (node (lf 1513271053890756686) (lf 1071978764487606280) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2056437) (lf 8781650085962545086532) (lf 2056437) (lf 2056437)) (lf 3309935)) (node (node (lf 1532083) (lf 140749501890574) (lf 1532083) (lf 1532083)) (node (lf 12839492374438441861204) (lf 1044956066809085966) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 16846250171) (lf 109963646165050))) (node (node (node (lf 2195484) (lf 7084306414808068325404) (lf 2195484) (lf 2195484)) (node (lf 139100905971869) (lf 1044942873676283972) (lf 139100905971869) (lf 139100905971869)) (node (lf 134706081079461) (lf 8117459195324550135844) (lf 134706081079461) (lf 134706081079461)) (lf 141304224555201)) (node (node (lf 761885) (lf 8265006135112823734324) (lf 761885) (lf 761885)) (node (lf 8486466157489772093634) (lf 999889283538255880) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584194661) (lf 1153052355081388074) (lf 7584194661) (lf 7584194661)) (lf 3375425)) (node (node (lf 8486285992611741450374) (lf 9298276029010826690656) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6241820741) (lf 846766893925957646) (lf 6241820741) (lf 6241820741)) (node (lf 8121131061) (lf 9445723866517553774662) (lf 8121131061) (lf 8121131061)) (lf 3416479)) (node (node (lf 1515687) (lf 846766897885577252) (lf 1515687) (lf 1515687)) (node (lf 9298167940976811278492) (lf 8781388854094412939290) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 139105067180221) (lf 1116998270033264704))) (node (node (node (lf 5704491027) (lf 900825489059872796) (lf 5704491027) (lf 5704491027)) (node (lf 12953575599) (lf 1062958371697426502) (lf 12953575599) (lf 12953575599)) (node (lf 131407277777095) (lf 8781650068370359042084) (lf 131407277777095) (lf 131407277777095)) (lf 3227913)) (node (node (lf 999903581552459926) (lf 109963645943866) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1679555) (lf 103359462211592) (lf 1679555) (lf 1679555)) (node (lf 61030076833839) (lf 8191345264005464424508) (lf 61030076833839) (lf 61030076833839)) (lf 3342663)) (node (node (lf 3154468899) (lf 103366105989128) (lf 3154468899) (lf 3154468899)) (node (lf 1108007568553951430) (lf 129749620178958) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 991351) (lf 1071984262045827152) (lf 991351) (lf 991351)) (lf 1135014318682636312)) (node (node (lf 8120705081) (lf 1153019921904435236) (lf 8120705081) (lf 8120705081)) (node (lf 9371954918371161194702) (lf 7305793443383040573466) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9335178535360133824700) (lf 963886881576763476)))) (node (node (node (node (lf 1204357) (lf 1135033563021803622) (lf 1204357) (lf 1204357)) (node (lf 855787295844221082) (lf 140749501890602) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 17248821469) (lf 8781713113267584204826) (lf 17248821469) (lf 17248821469)) (lf 70927023841345)) (node (node (lf 1253401) (lf 1134992876326748188) (lf 1253401) (lf 1253401)) (node (lf 17248559289) (lf 1112518865902731368) (lf 17248559289) (lf 17248559289)) (node (lf 66528037642281) (lf 1071964470836232234) (lf 66528037642281) (lf 66528037642281)) (lf 3195163)) (node (node (lf 1351717) (lf 1117009269243183188) (lf 1351717) (lf 1351717)) (node (lf 5436465167) (lf 122052099571720) (lf 5436465167) (lf 5436465167)) (node (lf 70926084202577) (lf 999906875724660804) (lf 70926084202577) (lf 70926084202577)) (lf 3277151)) (node (node (lf 16040583343) (lf 103366105989134) (lf 16040583343) (lf 16040583343)) (node (lf 14832853203) (lf 990900775847247886) (lf 14832853203) (lf 14832853203)) (node (lf 2056315) (lf 9445795942803289505896) (lf 2056315) (lf 2056315)) (lf 1116999921246863400))) (node (node (node (lf 1006706695) (lf 1008916277895102488) (lf 1006706695) (lf 1006706695)) (node (lf 68723839311925) (lf 1071960072789655603) (lf 68723839311925) (lf 68723839311925)) (node (lf 128108474425541) (lf 8117414159328276348964) (lf 128108474425541) (lf 128108474425541)) (lf 70926084087873)) (node (node (lf 102815008776339) (lf 1026913081534218280) (lf 102815008776339) (lf 102815008776339)) (node (lf 8412634141899923931268) (lf 84665214124040) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1117020816129196200) (lf 1044956066809085994) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3506479)) (node (node (lf 1026913085091496068) (lf 138551887888496) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 102157552558725185994768402) (lf 1153051255569743880) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2056439) (lf 9445777908613570691140) (lf 2056439) (lf 2056439)) (lf 3359091)) (node (node (lf 4094074917) (lf 846761396367941658) (lf 4094074917) (lf 4094074917)) (node (lf 123709890978005) (lf 1044957166320730126) (lf 123709890978005) (lf 123709890978005)) (lf 70926889607277) (lf 1116999922454822970))) (node (node (node (lf 1216014783430647814) (lf 756690506821730332) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1135012671898730652) (lf 1062957272185798724) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 9003074085041039229092) (lf 990882084149657636) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 1157564759124213952)) (node (node (lf 121508719730843) (lf 1008916279774150708) (lf 121508719730843) (lf 121508719730843)) (node (lf 8486466157489704943750) (lf 103358119886856) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104127639781) (lf 8191237177614407335996) (lf 139104127639781) (lf 139104127639781)) (lf 3547567)) (node (node (lf 57728185999397) (lf 1117018059967430756) (lf 57728185999397) (lf 57728185999397)) (node (lf 120960574963908) (lf 990882084149297166) (lf 120960574963908) (lf 120960574963908)) (node (lf 7852564565) (lf 8781695123058330501190) (lf 7852564565) (lf 7852564565)) (lf 3408255)) (node (node (lf 1466535) (lf 990882084149420068) (lf 1466535) (lf 1466535)) (node (lf 53332690034719) (lf 990876586591207450) (lf 53332690034719) (lf 53332690034719)) (lf 141304224719037) (lf 116561655914580))) (node (node (node (lf 5704687645) (lf 954873082634993692) (lf 5704687645) (lf 5704687645)) (node (lf 17114325179) (lf 129754385449040) (lf 17114325179) (lf 17114325179)) (node (lf 131407143297191) (lf 9445804912619148918820) (lf 131407143297191) (lf 131407143297191)) (lf 3178765)) (node (node (lf 1843359) (lf 1008916280579457088) (lf 1843359) (lf 1843359)) (node (lf 1695939) (lf 1062952873400696840) (lf 1695939) (lf 1695939)) (node (lf 110620845065368920025317422) (lf 9445723861019995635772) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3260747)) (node (node (lf 10994736881380318601250) (lf 135804450734088) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 6510272597) (lf 891816085010481166) (lf 6510272597) (lf 6510272597)) (node (lf 2040055) (lf 8560289170271767347292) (lf 2040055) (lf 2040055)) (lf 963877533110681628)) (node (node (lf 94300641436780481642561560) (lf 135802302988330) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 9371954918370892693662) (lf 8707745992987516633114) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 115457138711704186634747966) (lf 1135023667417153620)))) (node (node (node (node (lf 1204359) (lf 136352529055856) (lf 1204359) (lf 1204359)) (node (lf 1126004372998078618) (lf 891816085010481203) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7181492323) (lf 882795691481841700) (lf 7181492323) (lf 7181492323)) (lf 70927023743073)) (node (node (lf 204809) (lf 9372080982320913285148) (lf 204809) (lf 204809)) (node (lf 581699) (lf 1153057310131617900) (lf 581699) (lf 581699)) (node (lf 136904835916005) (lf 999907975236206634) (lf 136904835916005) (lf 136904835916005)) (lf 3440927)) (node (node (lf 3557105701) (lf 1026943873765376096) (lf 3557105701) (lf 3557105701)) (node (lf 7449862223) (lf 140746078945288) (lf 7449862223) (lf 7449862223)) (node (lf 70926084153425) (lf 1153029265336959044) (lf 70926084153425) (lf 70926084153425)) (lf 3391845)) (node (node (lf 1581231) (lf 120952453488654) (lf 1581231) (lf 1581231)) (node (lf 16846151899) (lf 1153030364848504846) (lf 16846151899) (lf 16846151899)) (lf 8523833403) (lf 1116999921649516590))) (node (node (node (lf 13355901063) (lf 7896161310237346398232) (lf 13355901063) (lf 13355901063)) (node (lf 4094074909) (lf 1153057306910392380) (lf 4094074909) (lf 4094074909)) (node (lf 125909316706469) (lf 9445579732637779984420) (lf 125909316706469) (lf 125909316706469)) (lf 141304359002361)) (node (node (lf 8043618171440365453450) (lf 1116985074618597416) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12027736550504854511682) (lf 1062934181702746120) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449960491) (lf 1044957166320730154) (lf 7449960491) (lf 7449960491)) (lf 3359031)) (node (node (lf 2751782947) (lf 9150548947436481200212) (lf 2751782947) (lf 2751782947)) (node (lf 14698602707) (lf 846761396367736846) (lf 14698602707) (lf 14698602707)) (node (lf 2056403) (lf 990900775847329862) (lf 2056403) (lf 2056403)) (lf 3408249)) (node (node (lf 9002857885867424759972) (lf 1112496870435356698) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 139103322218709) (lf 1062977062656868366) (lf 139103322218709) (lf 139103322218709)) (lf 114852675792889672658419804) (lf 954870336271843392))) (node (node (node (lf 221203) (lf 900818891990007836) (lf 221203) (lf 221203)) (node (lf 4362592315) (lf 1153029268759904324) (lf 4362592315) (lf 4362592315)) (node (lf 9003074085041038983332) (lf 1071946878650286116) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3195139)) (node (node (lf 52228882915343) (lf 9150593965840568942644) (lf 52228882915343) (lf 52228882915343)) (node (lf 127556839325892) (lf 120952453414920) (lf 127556839325892) (lf 127556839325892)) (node (lf 130307833233612) (lf 9445615774628938547260) (lf 130307833233612) (lf 130307833233612)) (lf 3260741)) (node (node (lf 11342766245) (lf 1144052852273938544) (lf 11342766245) (lf 11342766245)) (node (lf 134155184283844) (lf 1071946878649925646) (lf 134155184283844) (lf 134155184283844)) (node (lf 16712114389) (lf 999920069864292432) (lf 16712114389) (lf 16712114389)) (lf 878287699444989976)) (node (node (lf 2023615) (lf 999889285216452644) (lf 2023615) (lf 2023615)) (node (lf 52232909938719) (lf 7231970438291049119770) (lf 52232909938719) (lf 52232909938719)) (lf 139104664527069) (lf 126457260105830))) (node (node (node (lf 1243039680132513810) (lf 1117002669220626460) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 1581121) (lf 135805658841168) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 990895278289027114) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293453)) (node (node (lf 1581213) (lf 1008911877164236864) (lf 1581213) (lf 1581213)) (node (lf 1794243) (lf 107757508788232) (lf 1794243) (lf 1794243)) (node (lf 140203773452463) (lf 8781695117560772362300) (lf 140203773452463) (lf 140203773452463)) (lf 3244369)) (node (node (lf 499749) (lf 135805524606984) (lf 499749) (lf 499749)) (node (lf 6510272537) (lf 1044938474622779406) (lf 6510272537) (lf 6510272537)) (node (lf 2039929) (lf 8707908158857985982556) (lf 2039929) (lf 2039929)) (lf 1135014318951071772)) (node (node (lf 16711622837) (lf 5369126954) (lf 16711622837) (lf 16711622837)) (node (lf 53332690051153) (lf 999883785980477466) (lf 53332690051153) (lf 53332690051153)) (lf 141304358756543) (lf 123154631360608)))) (node (node (node (node (lf 1335435) (lf 1144050654123114616) (lf 1335435) (lf 1335435)) (node (lf 35738222026781) (lf 135802303152188) (lf 35738222026781) (lf 35738222026781)) (node (lf 8634112179769926238370) (lf 999889283538305060) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70926889590881)) (node (node (lf 17044376608787) (lf 954873083440300072) (lf 17044376608787) (lf 17044376608787)) (node (lf 1859779) (lf 107756703039496) (lf 1859779) (lf 1859779)) (node (lf 128108608430249) (lf 1153030364848504874) (lf 128108608430249) (lf 128108608430249)) (lf 3408169)) (node (node (lf 125905424130211) (lf 1135030264822464608) (lf 125905424130211) (lf 125905424130211)) (node (lf 16040714439) (lf 1071977664975962120) (lf 16040714439) (lf 16040714439)) (node (lf 1007733) (lf 8781641078763290329156) (lf 1007733) (lf 1007733)) (lf 3309929)) (node (node (lf 483379) (lf 129754385448974) (lf 483379) (lf 483379)) (node (lf 1810525) (lf 129749620490254) (lf 1810525) (lf 1810525)) (lf 16980598971) (lf 107214464221236))) (node (node (node (lf 145137145552902) (lf 9150548914451132366872) (lf 145137145552902) (lf 145137145552902)) (node (lf 139101174472891) (lf 990899682174271556) (lf 139101174472891) (lf 139101174472891)) (node (lf 134705812644037) (lf 8560172045895129923620) (lf 134705812644037) (lf 134705812644037)) (lf 141304358969537)) (node (node (lf 6241361947) (lf 1008901981559586862) (lf 6241361947) (lf 6241361947)) (node (lf 127007486189767) (lf 882795691481792520) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943843) (lf 1071984262045827114) (lf 16040943843) (lf 16040943843)) (lf 3522871)) (node (node (lf 6912598055) (lf 9150612004428334268512) (lf 6912598055) (lf 6912598055)) (node (lf 6241820755) (lf 1044919782924828686) (lf 6241820755) (lf 6241820755)) (node (lf 9224480056518695862450) (lf 8191345269503022563398) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3539321)) (node (node (lf 516153) (lf 90163376373796) (lf 516153) (lf 516153)) (node (lf 139103053717661) (lf 1153051255569743886) (lf 139103053717661) (lf 139103053717661)) (lf 141304224768237) (lf 1026927930309902400))) (node (node (node (lf 14161240211) (lf 7084387479601361141788) (lf 14161240211) (lf 14161240211)) (node (lf 4228341807) (lf 1112510067527876678) (lf 4228341807) (lf 4228341807)) (node (lf 57731273252903) (lf 8781641061171104284708) (lf 57731273252903) (lf 57731273252903)) (lf 3547567)) (node (node (lf 12819095707) (lf 1144013269855240244) (lf 12819095707) (lf 12819095707)) (node (lf 876623) (lf 130849266024456) (lf 876623) (lf 876623)) (node (lf 1957999) (lf 9445624781828193304636) (lf 1957999) (lf 1957999)) (lf 3211591)) (node (node (lf 15637749925) (lf 3422896136) (lf 15637749925) (lf 15637749925)) (node (lf 52232641470535) (lf 5369053198) (lf 52232641470535) (lf 52232641470535)) (node (lf 16980549813) (lf 1153042459476590672) (lf 16980549813) (lf 16980549813)) (lf 963877532842246168)) (node (node (lf 3825639465) (lf 1062939679999754276) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862875) (lf 8560136011600552755226) (lf 140202833862875) (lf 140202833862875)) (lf 9445872513900345131228) (lf 136352864755832))) (node (node (node (lf 5838725143) (lf 9150593952646429409308) (lf 5838725143) (lf 5838725143)) (node (lf 1441222253865304120) (lf 1062970470351863900) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 66527500755045) (lf 1071960072789655594) (lf 66527500755045) (lf 66527500755045)) (lf 3244303)) (node (node (lf 1843353) (lf 1116998268758130752) (lf 1843353) (lf 1843353)) (node (lf 8634058124478226382986) (lf 1062957271447273480) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1076488969238724782) (lf 9445804925813288452156) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3342675)) (node (node (lf 1433647) (lf 98416625664014) (lf 1433647) (lf 1433647)) (node (lf 8120868889) (lf 891820483057057806) (lf 8120868889) (lf 8120868889)) (node (lf 141303956283625) (lf 9445795936206219739228) (lf 141303956283625) (lf 141303956283625)) (lf 107212987826206)) (node (node (lf 16711622809) (lf 120958292295722) (lf 16711622809) (lf 16711622809)) (node (lf 70925010329681) (lf 8707854079378573721626) (lf 70925010329681) (lf 70925010329681)) (lf 9445881521099734106334) (lf 1135030264486920288))))))
set_option maxRecDepth 524288 in
private def p24378 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2de02280b68173011405c42cf85360b3a163c29b058d17fe2b885fe842f069c10b4215834e0852303c5710c0d18062b8860081670114059433b853a0cea2c5c56f0b15161e2b785868b0b15bc2c242ad85320ab2302c5710c0901860d58060837306940dc44758ae611d22a8c57312a111e62b9847888e315cc238411d8aa2047224fc573093d11ce2b9847288ef15cc23b42cd85360b32164c29b0591107e14f841e85570a6415542b385320aca157c299055d058e2ba816286cf15d41b343698aea0da21b6c57506d914f614c8e828a6714cc29e4dd189463742392c33d07851c3e392870e99c739bc6714e87852a025c1a2803f054a3a1636986649d0700ac180834b08960aca393c31f05fd1b3e1c886ce887f1c44393442f885e10fc29f4e8186020a6416c82ae89e317b4278407d806a0a5c332867d0dbe00fc020804d009e0ae403e82611cff04e473b4e7d8cc639a273dc17518e139e625a84f09cef010401f8da783d2369a73ac45d092139ce19083e89ce30c841c6840b07d139be0ba8c749cdb025c37e803f0cdb1b143364679808e19e436286fd064939ae2038ae68ce319c43a186651cd3025c01f413582f205d460a412d82c2076a008c135002204b2367c38f0a7d1afe0e086cf0d7d399e2bf86529ccb1994731c7430ce1398614e82fe9cbf0a6401582ae9cbb33342d88cd68427069c109470b8e161c9436b4e5b8b46180a398c3310a7d148e39885228e27006409746998e261a6272cc7070de9395e19e83c89cab075404d46878e861a1a729c3411c1539461a583491c9538262ba8e089c9f01dc344c7330d1108460d382109c430e347104e4d9c960bfa703c5751c0d392e26084bf0a7d0a0e14181db0b06194a724c02505fd170e20685c29c8f17f41f64e458be61402721c59f0421390614f853e9c7f0fe41d54e3d8d8a19e2383c7430e0d0dae2ba836a9c770e342f9840907d938e6203832a9c6f15d42b883f09c6b15d42b883e68a7b073c29e84728b03160429f469382ea32522e7c7250d25170e2f983ec8523170c2e7853e85070a0c14881da9c6706ac0d480289c63119c16882ca9c5f101c6904e2d8dfa1c3419182dd075138ae7158e2d07f610046ba4e2d9c56357c1fa8d629c570ff420384031aad1c8e09d8d9287df1c4439142b180560ac21f5c3ef05e20faa714c2f305f60fa2713c08706d137be2b8826f1bdd180e2b886029c4b16442b4860d09ca17ba0fac1a503ea06e2711c03f0cf719ec3a0866281cf07240e280e69c43102c1e34e1f8ce21d0c332803e8de31bc41714e1d852a0c8c1528e1b8da61bd270cc3231c2f19e436286fc8b1315bc2c443578ade0d5a333c7330ccd1c863a18720903f186440f4dab8ade36aa40fc62b103d38560ff8daa8e971d343a54e138ade07f42c340a58716035c0524e1180ae0292707c67d0da71d0c3694e0d8d1a19ba705c2951c0b38140234357894a0d5a704c0891c0f0cc41b54e05854a380e33c86c50db51d2637087330cfd1b3636686cf0e9137b60a0847484f31b2413c48138ade07f46f647f78ade128c2c347c78ade37b23e1c27309fd1eee3dd87f7102618b43e147bb8f8e380c31487ba9c0718ac31687f69b4f05540e08da70d39372606d81c11b921a5a700c5710b3217fa0f8c1a5048a07c42af81b89bff123c3ed4dfd8d961ce639d87389bf7156c2f141bd834a06f26fcc1a503e206e26fbc6b30e6d37d62af85e28cbf197c366472f8ade15640fb85868cc3198439785229be7106423a4df18d921ace3a386b29bdf169430146b78cc21adc0e046a18e761a8238dc74d0e3537b62a985868e571cb43954deb8a72076a6f4c5990a7d379e36382789bcb15c413986030c0a14e40c681da8f8f1f1c31787fa9b37069c6cd4de3834e15c42d2853e9bc305d464141b7834a06da0ddc1a50375081e12f81690b2a067c1034d9b8b4a366a6efc5990c0137760b88adc9bb707ec6eb4dd98102026a6ebc0850135051e08581468d171c943454dd586620d4a2f4c393016517962f485270bc9374e0d3859f042937462b785551075083e0d3820e9b9b15bc6e6483d8ade20f26e7c5730286107423944578a4e14dc1a8445188a214a422b4dcd83fa155c2c54dcb91fa2514315894892a707140e981648e3f23fc4a9860f12a9196e32d871e8dab1ccc36a458d83f21632380c3850da61d0c3804dc98e761aea165c29b059514ae2b7835783fa16321a7c34f0a560d5a6e3c5270a6e0d326e2c7530d5b1cb4356483f828211da41dc1fd0b1520e641c883b107e0dbc4204dc383fe163241ec1ff0b1520e641b883d06e220e241bc37506f620da6e0c145083211ca6dfc5550b0936f614a8423054d36ee33a8db98e4a1c2a6dbc29508520a9a6dac15100811a9632d86a49b670e5429f4db18972135a6d7c39905fd36b601980409b57154c2c446dd8e821b726d4c1c10d62369e3a686b69b4b00d40274d9f84ea16646cf4da38cde36863a0867a8d1b1d04346468f8d1e1d0c33e4d9f8ae20f9431c86029b3b0c842814d9b84de085a109c26f0b4a084a6ccc57109ee25460a28478916f138c09f818a916b22dc4a8848b116922de23e8481116d365e23e892c893f050423941638282127c1608474823b07740ce811d045a06c20adc16302b6076a6cac1dd043609ea6c9c41308c1) (q (ReplayFast.packedGroup 6 0x3a445ee8be5009a2f8c06a86c49eb300cc37986f71b421b743338d95009a0ae40b88181030601fc73b4f5380663d4a7a8ce631ea21bd41914f57897a12ec1a58f55869214fa7a8c0331ea13d4e0238e6d06463d4633786730dba199c01f837705711d5601980971da600fc63b86650cc6199c73186dd0dee011c15c8323017602f41ac835b07e6101c5e48c7919020e4c0708e210b8202d43aa83ea9e9f1a1437e4f4d9d1212d435e4f4b8cda1bf267dccfb19fa33c467585f306420e341f34f3b9e760aea79fc3091e7e19e2029c05300113d262e883c09e8f11240084e8188923a027a2c70301713cf61878f3c9e871b0437b4f419c2e011a79fc033008e19bc33986dd0cce0aec2428dac9e7b0c245b74f3b890236b279cc17518fd3cde20483c69e570a6c7954f3589721402707ce0f054d3cce75982a69e63106429f4f2f872e0e5478f4f2d806a0c5402646bd8d821af2795c31f1c993c0e05b8f0301653ca60f0857c9e4f06146d24f258cba1b6c1534f2386620d42790c39d07363c7e21984450a7d3c766dc82e29e370dbc15c4f19888604c278bc55b089d3c5618b86b89e270ce41b54ead9d5a3bc2788c4db07660bfa787c12100513c061818f009d130c4c7444f0d803204c26d7ce4b1b5d380e14d8e029e1700e40ed4f0984da08426d1c04d1b46011a783c2971d8d3c1625c8daf808a36ba781c26d0e053c062248db09dff05446d64efd88463bce77980468e8f0c7c3a34e0389721c9a197ce03065d3bee345867495cf15645734ef586b63bd2489c45d12253be618c80d700a13bde20783c69deb0c4c22e82b69de7380c1534ef1897a3bbe25d853e9ddb038405940a580ae02f40524eeb825604bc22381b89dd306b403a4ee7857605fc22c84fe9dcb0d6c15c4ee3860a10ec155834906961b3c29f84bd19c1338e21082a699c30a6418182fe9997370c27f4a1f8632365250ec1490081124e2498a1d143e33846718edd19963b3e14a8ece9dc3398c76fc0c7008d3b761818ed69db712e471d4cd9863233625b8c10d08ca107a573c1f70b11287650f8ae70926338c1828b71005e3b5c50e4ed9804604ba76bc4491cbd33960fb81b8943b3a1c665474385761d246d24493892628741688ccb052a1d0c7678ce08e872dc42498a1d05a2332c671830515ce287c671843d1b62339418d87431b2a19f4742c6d31cdd287650e82da985b05447588e85008128765b88a1d143f287c6164ecd873614fa50ecae719c60c0c2248a1d005e0c6c766449389262dc276ac30509a639862eb85c50d9e398429f4e11817a3842769c0c71da3025c70fce1f008d399673280468927124c16a4ecf818e0d1c7024ecd8e86365404b8e228927287c2494cd981ae0132249cce3060630b42248493143b36c4672449399c6336418a8a1d19c21d0c0638492943b00ac2248e81143a3aaa765c5cb0a7d3b2618285d109a53b1e1a28e049d8b00ac22482b29d8709bc2d286069d8310642394ebf8c6e178a75ec31b030a365275dc2e505e6135a75cc33106d102361b2808c9d330e1c74c41138226195275bc6db1d6b38f40234eb38dba1b42758c427054d1d0621e84d689272b9c3a080468923124c08c84909d5f1b7c731804698eb15742f14a1f82e231d250ec303143a287c25e84bb18ea05c4616802b0a7a112429f8ead86920aca755c3030876135a754c5f307cd3a9e6d0804c9d4b173c340804c9d47037c05b82110e0614dc2938ea186a60f2274fc56106a93a7623382c69d371b441c486b89d330fd41d44daf864236ba74bc2fb0b853a5674282a69b2f04346cb4e9389160102748c0350dba368402784e305750af622c835905793a3e1a082a49d1b042c01440a78712029a225c46d083d0d7e21b844b0a7d0cfe1cc85c2865f0d1c1514059867e0d7c02c832e9d1717cc3274e8988ba0aea741c02f007d39be1a282a49c8f0d6c3a24e4381c6076a71dc31f08ce13fa718c02f0099389e18f82c89b2f10c4231c463083d3656017804e9b2700bc73448378b4a1d5613782108e9b0d14705474788ce0b2a3a2c03505711d0e0c28c748e8300bc3378da1009d19e618486788e770c2419245c38642170a399c3211c8d1c8e2b587228e5b15941a94719870220da2f7c56b1b2511862b58460854b0a5415242a3852a0a8a153c295054d15f62b3857c8ad315a42f742bd852e0af215bc297056d0aee14b82ba8e2f11fc6cb41b1833a06c215cc29705711c4612b8d948e07069c72146ff863e38c2362c3211c751a6e39d869a8cbb1b1432e46858d8a1a1235dc7430d7500263a180088ddf1cb438c45238e8e148a376c7470e891bae3a387168d4f1d1c35341098e9a0422354c74d0d511a563a6869483df1c440f746e98e221d5232cc7330cb11b8639987028d831ccc37046b98e821ae232ac7410ca90cbe37f832e85c71bbc17146bd8dda0b8a35dc6eb05c51ae637482e283df1b040f741c18d7a070234dc6bb0381195e35c81c082131a6c08440098cae002232ec65d0011196632c80088cab19540044da5862a369270ac56f1c2938961318e249bdb15cc6f64df38672389a6efc5711bbd1fde0fe87f685630a641584dc38ae637ca2f4c0450bd137062b78dc29b7f15bc6df458d8ade163241dc56f107525462b98dc0907f15cc41f40b5808a02d2058c0450161) (ReplayFast.packedGroup 6 0x154c2c2502d808a40b2827c2730c0941361358500a0972b9c2958130a0931d2c2b45047887e1bec193504588160412821c5d5078d41060178e65008140fe0f98563024a06ea81ec17f033540ee17e82ed003e003409787411fd940e62108ef28b1715640fb858a9dcf0c54773503785fa0bb426c50358c0613ea819c69b0d56062a818c5d309b140be3508154a05b09ac107502b8bba13627f0c29b053a3f82814c6371b55409e2fb80e507d911ae0ac846b028d40962ed853e9fa30c647e85023806a3a2272cce590755408620083431215407e2ac81f49d4f3a9c01f501d805e0c9437a86f30dee398c6d08667008e013401f80bb203703540478104a03332340b98cd2a02f018c004471380161c4a80ac0191b9e0b2a809c5ed1291404620c8470a01f17b42bc8932a01b0c3c01783251e960102805c73b1e9636b2804c05b01ba02ca7f4c4b71fd1401e22384350a7d40167c98ede9f570fdc7d55003830a3eda800c30d0616349a7b0c2e91ec13cee37a86f30dee1b4c36e86671e760a9a724c045073a082c7244745862a1d127ffc30d06493ff67d38dbc9dcf00d46d086dd1dce013a7fdc12f002204340da853e9f37101c19147458dba368401a8745009a0d647cd4ff9805e30b215dc03305753b8e2328ee29fef10cc22286cf07811c9605d87249feb10f426a470d8e1a0eaa7f9c05f06753fc62ae83509fdf1c2436a82a29fdb112416d4285850a066a7f5c5d309a93d261c684091e91397e1688e5e9e1700dc7854fe98bda13b2194c40706511be637c83229c3338647e74fe7817a3d027f2c0c51d8d1c9e14d87269fc70a94035803e9d3b0c7c74e4fe1810a0daa7eacfd50de93f7e023830f1c31392672480b69fbb00bc1878f3d9e7a00fa786c00b1e193f6e18082b29fb30aec7a183249e1302dc78480b29faf0c543a24fd59cc63f3a7e9c30f06453f4606b8e309f9f03140234fcd86020aaa7e5c5dd0bb611327e4c3e504ea18122b3c56703da01ec34d4fc786d21c627e2c35f1f8700ac1594fbd846208dc11388c09f4705ec7de48a59f4622a424188a49f8300bc753804099eb33d465e817b18f533d60ba817319e93ec618583fb0645399e0d381a51f6117362e68e669f7f03441274fbd82e605dc61140839d2a00fa040c083010200a27ddce1b06453ee6187804e9f6f0c3c711c02f1c46013a7dac983005e25727d9c0d10baa0f127d8c0d10516175412649158de60c92216c42d0d9d20d601a8f74905f021c014404b805e012a416c82d122a20bc1ba8834922b0de41bb891c905b2444416838112293ebe18780509f5b0fec7d5c30b06513ea618783249f4f386c1924fa5817a382a794c5471e51222624388889f47123c242892a9f430bec178893d8ae615c427d493987f62ec249bc02f008124d601b82ca907300bc7ba471990721c6449a837706e624e249ac93706fa24f238cc37f0e320de449a48a391463e84492848d12593e86245848f124d228e45388a90912228a7cfc3431b7531a625a830d0d7130fe6348c3f0606137275ace19008d1c3675a870c9f3703541f44c6998a63e7c6348f9a9b77031c76f8dbb07513e7e1878b529f3b0e1c18586ba9f373e2462d4c69860a137626e8c68879700d415d43c5878a0ba41e54f9988020c8a0fdc1fb02c93e5e06685e89f2b0e6407083e89d330d0c74c470b854a1c2c1d44f939c2e0c9a751cea3016539fe0178d95009a010401f826100f639fa7c8c6f306453e3e1fd8e1c9f1b0c8c7c5cee10de90ae601982b89f1310041a08e1c9f0f386c1524f858186011a26ec1751841135626a82eb09b93e0e0a284729f03076423a4f7f873202d27bec59b0b3a0bfa131c2630ad13dee005801902653de614c830105fd20ee328864f0aa620ea7bbc5910ad13dd618783251e9e013a71fc4b909b11a9e2cc86028d3f0e1c71f417d82aa05f4353869e9ee70e347b8c32105fd3a060158e809edf0c3428683249e9b0a5c7a64d9d8be636727b6c0331ed73a242868f669ed3196c3724f679e861cea34ac69505420b527b2c2750c0d3d8e1798e2907ce09d430046eb82aa1bac2154f6185f6135a7afc0cd07260f0a7aec17f1b491bae375869e9eb70bec1e14f5988123aa27a9cf4f064538b671e8e2c9e7b3d2c1914f1b872602da777c0331cd13aa61908ea89d4f3a9c3314eed8ade12a26ecc4dd09ae166c7774ae587323bb234ac4931e7a0b6434a8ae51bb22b8a756c1f1002139ae32c86729bb3124c5678a9d006a3ab419183f31cd610041fd8af315d22bac149838d14322ac406680e11c4204142f480b51bb207143814a19817a015c023866f0ce61b743448a189d5b1bcc6d0804f02ea06145778af1143710ec6d84a1985723c6c1bb80728d2b0b6434a8c731436286466480971ea6011c063817502e2336c66e8c2b08763aac015853d1d593d4e3398667007e00bc5b7469585b2124c79e86949e3b3a641c38f1c9d23174420789b3878e1d5617d84d28d2b124c3aa89b3092605c40ba80331ea61cec19183f307f6101c73e809d006611ec36e82b906b20d7434a8b4716ea2de43a080e11c511a566d080331d223654026851b03061ca434a80da9ea700cc73649b393661d5270fc097017a387a4d9c03308f63d4c05e89b3135e2cdc04b80c71eb200fc5ed873b0646198c1fd84071b42))) (q (ReplayFast.packedGroup 6 0x143c1944c1398120ffc6094e6b9cd630d40b98c249ae70c341858d729ddb14342878d7a9d9b0fdc2028b289d230a1c1498af29cd705dc0b88c7e93c7278c0b88a0a931b0c142ee898d0155395e2b982ce9c9f0c1426982fb07810b8e17282e29c9b0c24723c0331e75387656d817315d9386e574817315ad38560b88ca49c0f0e1c25b8f14945f00cc744499d82ba28ba4cbc1ab034e02da4c8c39d1d99263617d83c6930f0a944c0ce1b06551d561748754809301244c0898c870b15e41c24981809226044ce8991130e13542108a510cb212e470349878092265a4c0c049130e260426a89978bba265a703c0ab132f393c4cb4981809210f40b889809be73dec6cbc55f03712a567c980469467004c013812a945f06cc0084a2185ca0bcc26d4a178ac606da506c24b13fb032c10b49f78a4e14d422949f58aea02240ed49e98ae63bb2278c3050bba03447104317862e13c24f0c55b08a526364c68173130d173e2e7873a937f0a9c70d8cd686270c4c7a644f99c0213e24d7c54920d526ae18b8fe893470c147484059852e01622a3c1e10a8d25b6206902692cb187482f495f862a391a09ac17b0269023601b808c8213068408445ef88fa17ba1e5c31507951fde2078fb2867f038419f472389021c8a37ec6431c2902160428e068d1b12fc6cb46818aea37ca33bc5550fed196639289a285c70bcc26c40498092393c0cf81a10d1a108437e82e30bba1a0471f84b305f61c9433b8659005e28bc4af42e3852a068c0d082e28dfb0a540d181a1060a0b8e171896c8d47177426a468d8092393c14a81a3034213542ee896d005e19544f086630da23f8a33bc6a30d4a1b5433b82a3008e02ec72b46818156012232cc2950346068432a89e10da202ec72b82a285c700bc79242e18b9e0c92055c305205502a60dc801080930b8c05482e10cb202a40b980a901560c140248295034606844af89ab13ea00bc02283930caa380c37987251ede27da32cc1731401173e70d82a685c702a4171817313ed0b8e055830502ee0b8c21e8db109aa1c942e8817312be283428786fc8157393c05542e382e626fa170c0a9052a068c0d080350caa19bc7e740ab82e627f2054c9e91c9e288402489af0726011418282950346067c0d080a9142e380c39284b7030a05bc3518659005e2592054c305052a068c0d080350cb21a8c0558421015102ae0cf81a109ae36c42598a2f0e4902a614a81a3034200d47924049852a068c0cf8049018202a4512831901ae0e2c05585cf0d020b8c77c816b13d102a672780490182288418280bb071a102c71083c30ba20cf4519849301470c3c2038e1c80930a540d1819f03422784023802f0cee19bc352868d014602a402482e102de257a544c393019a0f1a541c3451f1d29ce2ee8e4c94a30a9c70d8f6e945f06140b749e18346068473580468f871f0c27d47258e4a29ca4bcc4190932127a392c7250dee199c6c989788e4b27845418a2f14a20c3c180832307e60fec544838d12f2068c0ce802f012e39a43328e630d0e011c3928074945f2784541830f20f219bc36886f31f9e011c15282a706460c9451780bb067a0fcc54a5079852a068c0d08655005e25e254ac4c7078a177454a5075871a102c1e149e193c229447fec30f1f11393e0d1819d1dbe0d1c727432f865e3b7a504c5131ff927860d1819d1412278476f80c70ce61a2403b833d1d8a41d2504c171141141d654a817514110ac622182b0a077144c1924e4f818e393c3394f11854a1c9402346fd861e0a540d181a1005e0c9432e86fc9dc70e4478f4ed7806600fa742c309057539361c980cf079139060708399019602ca348ce11068a1a4436a82a495e70ecc57941ff83fe1622716c30f1f3133fe18e82fe99fb05fc6ca4b7d87620bfa1d9c3b3005e2df266bc30b07ee0c8a1d9c3b31d0e335a67cc29d1c8133ce74286f499df01bc4134cdf8aae16121d7c29906920ebc7264c81861a142419243b3876633f40ba8c80986f0a5c1c383110d712f9627f84fd04ea13041f2860287672f941d98cdf0cc6368461b8cff16fa3c9c6404c378766337c24983090cce1bdc61b8f9919dd30de1d98cdf0066198c5be86dd186e3b946794c37871a102c190874497cb0ecc7778cde946f00cc77246f987520c2c6dc86f887670ecc6778493146b100476f80c7068638b21d9c09709260ecc18f8b7d19fe400c64043b3a0ea41e41818a37146a0ecc67c82d108760abc005800d1dc60b2a1d9ca37146a0d2c778830305320ecc0a48151186e112476b903b1e210ece51b8a3506963bc4181829917ca0bfc1c88f1f07652f96022907b017a2f921d9c3b309a541ee8208b7ca0f30d2483acec520ea30da762c3031d8941de0a8900ca0eb05c4640507386320132838c02f1d0d3d3601a8f4ca0df0e1c78a4df78a261cea281c31d064211c227ec50305e613f22a3c5471bee3ca2746c29b00723a32772c3111dc941b606380c515d1113e2298303089d13e63028def04d2093a279c4f309f20bfa2cac5490b2a13142dc45ef827e138c2f7506b8466132c2dc50698a8612340f5857ca0cf05c40bc8cc4a0cb1cac28d506382e231aa830c21704d6066a82fc541091e15f22a3c5470361417632281f91b55416e0ba8b44a0b3011482bc0bd168141560bc81751835414e0689042a0a3) (q (ReplayFast.packedGroup 6 0x256025829502fa3bcc702806515de05cc56e4065808e19cc333866f0a9e00bc8208e8300ca046404a417d809605f40628aee82fb0c3c0258295005e03145158a2d02220a9403580671d06388c63e816f8cca059c0044111805e0a5436d86d30cda36f474189370222018c32e413782de1d3204ac095026d05be025817d02dd080e01786d10db61b546d0866d0dee42720bec30f050e012c150907115060d1405e8b2501462adc720840b165e017c3fb85cd06a505be8388b128007012c001803196f205cc5b3400380962aa45cf8cf31d9e2ea48878421054e1b6436b86db0d4a1a2c33680d1050e08641a280971d0e010c00180010062052403a819b035a077c08b817f04923c940be82030baa05bc16f8bbea21f012c554910d9cde0d1404b8e870dae1b6c000868b0cda01d402181ad0292045c0088b54a21707140c851098206066a766cecd16320ffc590510789aa17646ec51058b6a1a7a881c0b3016e037c1088703097a134a7a8c3091ea1440617d83c8a1ff0c345d94137826e105437542df85be3e6a87ec17702e63082759ceb312bd43ee5b4832916d543e623c84a8a07302ec81c4c33986605c463e50f782e22d824c6c6a308420a9c36a86f71fa60fcc4c64bc3978605c45e450f5996205c462e4c4b993605c4625498193020a9a879cddd159543c60bf80f703352af655e8171159d271e2108049061e0c144d18db115e639ac2878329201a1bcc37b81191b42199c4e38e7ea1df2d1c876c17116b14276741830f1fa6013404783f3213943ae0b88cbca1d3177418284daa1cf05c456a50e599fa066a871cc4f02e23282870c17115ad437e20286751b720eaa86ec6f31f35436e0b88b66a1b309a428050d786de3f5a86ac18d21a912be2b9856f095d43560c781da9d3705ec74d50d39b4a138c1e550d180be14fa2c4cdab0b12155c1e450cf8cda3a0a866c0cf1db217a2835d06b0e75432e3218ae6a19305d40bc8c18a18f056c0cd50c582ea2da2861c0c901822fd2726ce4d0e7543060bc817518491ace679832884f31acc13c50bf88ce3a7449a84fb0f860da429b8602a17b1b5c3458078a177158c0fa4e9b82ea2b3a747ce9b1d1d42e67858365059d42de2898fa8a16b03146744ea7818a2bca4c3c02f1d4d0e9e1c383a6898f02f459d43ef880a0eaa025c3ef098e05d4025898716d50fbe26383eea1671bcc37b8fa79b42199c73f44c78096131a77ec241016d36f6332867d1cfd131e77e8fa7050e131c0ba8dbd0a2a2b827d3c17b15e614546de4efd82ea41c456a4051861e3ea47a780509cef05d40bd8b589c1f1a9c2804dbd99e63ea2504ceb30795108e36a86f706510e8e2b785710ca10a0e18d802f0cde19cc6d08667009a013c73b803e80970a0c1d18a091b7a108c15386db0cda1b446d0829302ea012c2068ad5005e01040a4819b02fe013c18c8ca280972b5421182a70db619b43688da1005e00fc77e8041011e02ec0a481050096066a6dec175194928261d183ef82ea2d7a1d1c3a305060c3c504829302ea131c56d43a385060e8c1f783a3081e0a0c149817502f62d945ac8a090baa0c2c32785f316c50fbe0ba817b1f4e36f41528b77067a1fda1d1c2831c1e1b6436d86d507de38f437b804702ea2d945b084230a26282419582df074613327d3cfa716d1383e6de8e8f174d1d1e18f84670e8e24d484f815a85070a0c70790b182f242ae0ba8abaa14f264405c42839c1e429c855817502f60a0c5678ad515be1fdc1878509067a3e1e7c3832485070a4c0af819b081e1734346818d031e258c4b08acf0d9e03442ea864f049e0a0c2f89009042d42be33f86c112bd42b638188370c9d42ae8538e0f02ea2b5c7fe8ad4a153071c0c850a79c1e42960ba8a9aa14705e482d4e0f9c1e0a4c8518175098e3b3c65050a39c1e05d47678b60a1430d0465044418882157c0084e0fa0e24282263c02f1c1e05fc0cd8149201a01042638e949c1f00bc1878f751b2a131c70750a182f605d40bc90a1168a103c14985cd0d1a057c5ac898b1312066c06885d51f7e1b3c0c6818f0c9e169410b9009050542860bd817516be2da464086f50da60a9419e87f716b11d1e18f84670e8e12bc49a80390b06076c84fc18f0bea13f2025c0d502fe012a84ec0d5020939de03d8261030e39da788ce630da63c4284dc1c7013542661c980cf078d0d1e1a38b1ea12f02f402350958a2a38e27d3c509061a3e9a38ac0cd1f1d0996132823f0e050196032803e8213042438a842aa1271234442420183660802847c30d211d02fe04b80bf00e51cce205838d0e65160629f84410b01424627b84a8a11f12d42774ee59e863b92846c5750ae20faa4c3c515080e261a2c0c1db025a1604254508b87264022844c6f71f59421e6798fb0a10b08240ed508386b61f42840c2690c0941fe2f68930a0fb00cc743507b8b4e085283cc46f059d41ae37a86d3054a1bdc33386f30dba0c2415c83731dad417e1848f88a0570ddc15c4f37871a3cda813c5f90b55019603286549fd317cc20486509fc706940d481309f6733cc1924987868a261a0acc023025504b60ac812c9f27016c05c4f8f872602d2787c1291e1d3b660078ed8943b00b450e87129e9b05cc0bb8c1a87570e2406183aa9e772b7c0b98af09e4b0a1c1294f1585d20bec26c4329861a) (ReplayFast.packedGroup 6 0x594894403b807638cc17e8eaa93330c3c0d381a5225a27040b989c5050e0944124898913a202ec4f384051d69258689689609313069c0d2912e93070c0c4c4497f92ba267c4bf912d1305262621d82d1055d0fbe0d381a507dd2576015895d130625fe0b8898887df0a1c128824b049226642d685d30196269c1f7897e92bb25744f189dd140d283e143824893bb25744f1802b13b9278e01583031f6a05fc507818502ca10ec6d889e282cb073c0e18164941f05fc18781cf0386283c0b2c165200b0a1c0cd4a0f88760c0c7f28feb1b6227fc5078a0b080a143c8024fb5861e00ac0d381a5050e092405d80470cde36846ca896092bb257401591291f6a27140628ed092bb00ac4ae817712cd09460d381a50bba0344128470b860610ec26942dd85ba1c2a899c22f0442230a898c175131144be2e9824aa25b06a40d2844902653c660d481a51e3125864ae817112c1404e18182d1202544ae1828e02a25305c40bb89ea932f0e4c4cb512782be10f47fa8247002144961828dd90bae1352891c5dd1fe931a60a88042800b0014634512185a210e2266c4210999447e75c83c8a23b106c2395113890e0e0a2b1c5630a7d10e62219112885b10e4216511b82ea2b4241fc83f2022373c097511993d23bc2679ccf31edd445e2b582baa17b42f4152511585b2444e0158301055d44468088928a21f1bd437b8e630da6199c023910d854a01ac76b510b8dee1cea881c5090a1a2caa87dc2b521930b6476e509d9fd62c824d5c3051355045608a86549dc70e3c77150899cd23d2c640502588763faa809c43b05553f9621d86a29f4705dc24946bd852e0e1c35e8a369e9b3bc48744efd82e232726decdbd0ce93bd62bc90129d8f1bd47b74eb38a1a3bd436090889c3705e40ba8c169bd737ac0bb8e0582e6305a6f5cc2902e231c26decdb91d31278614f82e705f213644f084d699fb136426a84bb08a5308605e8bda8e0315e4380413d818e04f2032c065184205cc61849dd82e22772546c6d3151931be286851718dd20ce486883306fe24b24ecca0302e2276263dc0b90166032c10849ab8bba4262439c50b135521c6438887706ea21ca625c5c9204930ce8648c4a826b14bc6f540a3826a028a453c8a5125a24a424388a6975f031405e8ab0950719f433f8da10da6199c37982a71d260c9253dc16f1db10e16203838481473e8c61940758092028c03a474d80223b6477e46d78a2e2cba051c74d009641c405e8ab71626012c1878e6f068a2a0c36a80a3164a1bdc5978f6f067e2cb22e6c31b130d01d63a6804b1d9e2ea402480bb018a2de45cf8aa900ea44320b7c15d02ae076a03ac421054e1b5c3458a51177a2aa423d8e87005a00040198b93063e2aa415082db068a025c1658075083206b47e58f248223037c104871480cf03544c34049975e17340b78003009101960b8817718f501260248ecf1ab10126767804b061e2c6c7678a7b00920a54017806502220a94033806b1d06388c332800902ce32ba5d7c5cd00063b3c5d34a8b99ee143c57945cd800605bc54585cd20e22c422e6c295068a381406285cd20e22bb2546c2a708421352545c003173a000c14a8a8b1fca2dda545c00302de0c142ee80d11c42421c5d7416f8006012c5db804b1aca012c595830f151a2a2c14a802f00ca0444152806700d632f4741816f1f6d31f67a6849296f7174409b4abd861e3e6a54dc309064528ae7598e6e93db025c1a2882a938f08240ad498d9d9e2a8a352d0ef02e605dc5a240838ba2103c72740038006263402580830d4a124c0b980c500ca2b52352c083000626343528ecf00962c3403280bb017a2fd40be90e28107000c4c68a9b0105105655e817302ee2aea041cecf0006020c70d8ecf0096105403280c518ee05c4617842382be10f47568ff480cb0a54032408380060c140418423008e3bcc73184210dea13546d885d11e760ca4579817315c1108e18280bb017a03145588abd072628aa041c04b052a0194001802f061e012414a80bb018a108c21082a701061b4408880631b4219544f681671b29108e001830509aa36c42eb842302be00440f8865d0371108e4d183b3060a36c44e38e6b08460a9a54dc003131a17347678295050e105456b8171158a057c21e8ff500223b647b08247048202dc55a80bd1d8d10567678295005e105405d8203054e0a9403580671d063edc332817f0012066c08a816702be30724c6cecf131a2e643528a2d892605cc5af498d931a3b3c5168b7302e62d82516ca2d153a05cc54d4a2d860a28b40238ef31cc6108437a84d51b6217445bd817321f52dee5bd8329076528b618280bb017a031459b839321de28ae0af843d1db2440a4c6cecf052a1a9476380bb017a2cf45b0817102fa2d3a352c287060a177435180d11fea38fc21c8f25207e06ec32ec19b038f071c88545cd8d4640e44c6417d82be05f220ac30f05bf410402381490cde066c6d08cfc82fb10f47fa80111db23d8477e4137860a135478a9039078d042649b809582fe052488440038006012c04a813702123b3c6ad410980960a54032804b02120a1c767813d818a33aa09bcecf1639042605d830f052a00bc10182a7054a153c03580671d06388c3328009082a04540b3813d021102560258295026e02545898493018a019677980651c09)))) (q (q (ReplayFast.packedGroup 6 0xc3c36886d51b421b7437b8be19e5a3f5c1e8832292970c241908a271dce2bcc37985170e75150e2a184890af916862d085fe85bb0d0416e8f8891670c141c685d113320f1c19e8be091630a5470346bd86be3f1429f8565026510a61758f5a884b10a42128d1a875b0d047f783ac86230c4435e48af890a22c2456c8ad129622bc23f88b292971234243894a915b123c24184891159127624e8dec8a3b138428e4ccf8d0200a4162808b06d914762b4851d18f31cac3a94c0d95e630341028cc098c7046c26e4c5b81ae3f02618c17315e52f8605d8e0a95933abc1e54a8789720c84670468f9e863ea2052c0a50d1e3f42462c0331591219672583e290bb1d14412c2fb1dcd1b362ae8dd48b7b16f40358cee8b7b209403688568b770c3c0238e0b1d6a2a1c3374595846208ec11b88ca8a3f1894110827b0d9a165213fc5bb0a3e16f213ec6371c0106fe13f81bf04f9214e4298223047208dc432485390ba214c11d88c490bb08a4113885c918308e411488c097bb0874119822d1189255e47e871f920a1c7c4ab8902920b17ac48249e3860a278a4f0c29913c120e6289883880b30e1c02c4a25886a2892399c0e50e6525960f5896494df021c78943b5805a29ba03ec31500f90ebe1da83ae96f33f8c7fd4aef8cce1b5474982a692db25b42494abd812e3f724b6cbdd15de2de403a8cd3157a30c4048840b071a025c18e8301061e3a0c4c386650cce035473186f7212e011c7cd8be101762bcc38a83c712da1c0a618cb7907f60c2c19186f70cce364c5774bdd946a33aa55ecabd19ba2bbc5bacf51008d2af655e8aee95d720dc1f54abd81762af409e8cdd00660c241cf83932012025c7348a131592198c333809107e6101c6d086dd0dee26f41928f1319f6434c5bc4abd817a2f82543c6dd21ad289e01a85f306421d0e28084fb02fe11643a149e7861e279a501c31100660fec50149818a12423a213c427130102460488b74944b043404ec46d131102462498aeb013a024216fc5d11e2a278a04ec30f017603dc16f409195d6124c187809117ba425c05e866f1cc641046d086f5029236540bf819b05262af4579409195d6124c1878a25144e02740488fd3150e339c0638edf080a41043378af30292368414990e4950f2a1c6788c3107262af44f18af2812300bc37986f71b42199c6ca804d008200fc13081e9027202446e44c538d2e036a55ecabd092530fe1928f4b1d051d1e16887469863124c18783050606339c7c48cce96a71bfc005898295930c2479e4a8b8a7614a41a84a2f806a3b4a507ca0f145d2a1e0ba8c78950b0b1c53fc9351d7129e61308dc894631d247eb4a2992ae1c7c4acc95712b12416482871f12ae28a2482c6110c32183448249598c4a25624abc62b0c2a255a514c6110c1624024abc62112ad0a8e75b82a294473b7c0638dbc89bb13746294a13806628dc507c6e70cda39a2505c38707f63e7a503c0bd1d69280e772832293ff3844706909693d71bdc3338d9289bb2b2426e8c6307f6025c7ee8b5293cf0fec1918f4312bd278e2e88ef6938b3c541e344dd938a13724eec331059127164e286730cce2b246c98b5293b30e64022829b19fd27464fb84d2938b3b7c62d8047017630fc0628e210bba30c24e0c67d0dbe1bd48698fa8937b03847cb49b1881a3a2a4d6c395072e0bec19085f31c7e135c27d85cb1e61269e72883e2933f174c71f4999860a3d2220ec143083a11d24cbc5571e45217e448888d0c2621f242acfbd10be214c10e885490bf08b4111885e91fb23f44cb88f90c3225224cbc6170c5e241a47ec62b0c52184447e49898976107a0ecc1d9213525fe5798517151522661c68ea91c121b121f1c29906023dca1efc3e307be0bfa29cc3050ba238fa1e9c91b11320f4c49840618672021c03043ef805e41ca128c4b9191d05967b38e8481630594058802d07de05ec4f540b1805a130c29c852d034e069414380b101a2177c125416582ca00b4128913087df05d40164251805a012c128817513e22704015815f1e31094601682510dea0fbc733817b02ea27aa1f7ce63005a05d476f89fe84a300b485b8175140505960bc802c80ef01dc1be8070805b0fbc0b2802d034e06944f881731426094414380b1147e092c4c480bb019616b452b804721be26d24b3c30f1b290fbe767800302ca259c1f7897f1452288c182895d1b6226c4518898f9fce3dba4bfc16512ce265c0b98047140627fc73183050dea36c47b78a0a87df000c05880bb008e398c37a86751b720a1c12889891d9e2a1453c85171f520fba4b3d03902ca02c4210897f0526259c21e8ef32252265c4e2496788420a9c77986d50dee265c4c78966932f05cc06080c9135a25744ff498f94520ecc28b8fa9131d25fe0588421034e06941538ef31f7a259c101898e800711ec0014975864239124b0c15f087a00424aec0cd132d06a625c83051ee505960168075149902c60d381a5141d00ee04b8fb6805b25fc01d8975005e00b470f89bc805b02c401d895d008a25d414c81a9035600a401680bb1da102c601d895d008a0a640d481ab005200b44bf830f034e02c44cb80d501c229fc0268a871b420fdc7c8403b92ba05944c18299039e074401d416592ba25fc4cc810f13b225744bf8999021e2584017830f1b6a198c6d0804f02fe) (q (ReplayFast.packedGroup 6 0x34c610887710aa215c424854689e7043c453819b09e60e6c069821318422f4e43b88550a8e215a5e7c5990c023834454c27303352286006800b063e0b2419b8e028c031a9c009800d0ae218042d18f7088ef15d42ce8f4886f722a444f837b1141106e23a8477083617f41908500946f074c2fa8472935f28dc86786e68e7b0b4474e46f1852a1bc239bc5990aa618dc2f04521877e31d21d0c6230741132e08c84cb0a921234834873d0e6e1bbc376842b0a4226ba2a1c1e70a8637f45e146b783ba04746f88bc28bcf167c2f3425b80f6096c35b43a1874209fa5e4c62504f52f16794873f0cbe1c425e1c25904f5045e24781170a8d2d0e33b84d496833c2c1674b3f89f605142804b3d8606112426b492f91e224bc11088e6828f107423a829f0051050e0ed816f028e050c0954b37897213ea212cd1d084a30ea1d9c9411286188447b4001800202f45d784c701762cdc2ee828704a60ecc7df4b39881e410a59bcab702ea2aba216c42d13c526e608183c6936336fc66f8fda93470a2c4d8442d885a268a263c0c7000202f455a40018406000405e80c51372131a04dc09b10592cd62ba8573058d1d5677187549373124c0178e8717d226ec4dc8bcd166a05d478c8bf8966b05c45e24a1b8bba38fa263c001098d0e0e2bc83fd0705107e025896c840702f40638bf5000302f406380bb0002308420f8b3514362fac101804894370c0c59b8c010972286c8188bfd0a2e300a59bc50d0a1e2ff48128c02966b025c61f8b3c84070a1c28b8c031fd62cf42108203054d107e05e8001018e2ffc0ba8bce80330c041c78391085e0aac1a582f105f61b3c232841f00320b2a359d01b00990ece05586a3097a40fc8304001817a031405d8b3700022f8c1d98bf1210e012c60484f1181d0ece1d98c0f02ea2f4a1d9c301012e13c416f8c131fba2d0a000c0c5017a02ec59a800117ae1acc843804b15e60244459896c800300044b6817517910006180809705be0ecc19486f50dee1a1c3338e69008600040a48bd517852cd659c8b351fca17742788f251d42025c59f8f6f0a1a1bd437b8c3f0d0e199c7348c6900022f545994b3f980a2cfc1fd8fdc966b2ce404b8b3516823f7461f83f3080e0fec2868c0718152cd60ba8f3116692ce66088bef00ea2ce25f7cf3100ea2fba608c5dd1e4a3a846084ee9a07a00ea750d03f0d45304618285dd050e3efc83085370a4e16a47504c0786023f946088aef180d2f567628449067a3ba40084bd18d9e0d247258f78966f025c05e80c517a22f5425c80ab166d2f5659a817516812f461878fdd130e101c1fd80d51fa22f543628c0702ea2f425eacbd502ea30427e8c4b90a7202ac1d94fc5899e134417f4e118bba3842543cf2f150d3ef617c82e709b13ed672884d89f3f15741a64f918b7e172c67c4f6786ae1ed2728c5c70bb233e2577c38d20a520960198041090a3a1237cc3f7070e1be2341c3210da220947b344ef9d7a1a0c21f867f005e12dc0c2831b1ca22bbc2774f899eae3b227c2cf2d1e9e37da7b3c6d10daa1d1437b83f315353d6e746911c9e970d841674f49866e401a7a1cf43112a186c43f4f438c2a18b44414f3d951a1bd2459c40911653a5674a89369c330ffc70c4f31805e422278cc4491d8a3d5c8744f13897202aa1d7c34b075d3bee25c8eaa9def121439d4a7b80b629ea6d4c19d04b636a40d84b7d87762df2772c2730b321a9c6ef85e303521782768c6370d4d07e60fc85868a9b09a472d41b18a9a08bc0d84dc18aae07fa672c2471be920be2ac8ce48117022c417483d9b8220f42a9864e9d73168470084d89d6f0a4c4d84993876e0d324b4c04b005a25a483889929d5f057c0084e93805e06147ba4e8b870e0fdc3864e899f0a19cc34480bf80ae02fa722c4830fad29ae72280b112d229ac4c98e65805e3b4a722c95d016225a44c989b9012e02f47328e82945300bc7224909920a28a44844e7b82ea27c2728cebd0cfa19fc36986671ca20a9a53ac0b114e9394624089369c8b36847dc4e33812e30fa449c6ff00160b4474e82eb09820ab41578331085d212643b8849091e21d2447c29d05320b9c1e383549117223c43f888b10f9223e44788930c462232447c629111d33f667e84509c3f05e48754e11929a02aa227c453089e0ab2706c2690c05168e2d18db28a6314c41a84bff817a2ffa704c31d05ad30fe1878c3e98f3031c76f8efb00f1248e2628c790a351c5e38b89229bab043429f4dbd818a2dca67fc2e505d20fb267dcaf301220ffc2494cf180720c7c83c4897912e18743058890911f187c447488b8c3a222a677c049171933ae085812e984303140638c2097db101c7ee494f809233424a6c2eb220124ae11d822711d1249e5f680c119a1192e2b785710c9522d621e84b08b6716cc72e896c8b6716d42d98d1c912f223c4498611112d222e4498629110122260b9817b191921364458889109a120c4274889891e2222445c851111a121444547178e2e24ac2448928915f108445a88ae924b05ec73d4923924e248c2418924916b1234244878c915f1e3c40b848b100d22b645688b5129e22bc4a64ce78a1235e205fc343017d33860638f3e98b71cec7a18fd69433054462d4a079432281a347c0351d1214343474743806a0c543a14cdd8b0a36fc2a984d299a7) (ReplayFast.packedGroup 6 0xa6414d86010bee012423d82d705f20a7c17787851bda06543ec87dd09fe11f474a8b308c0f11ec0138013029228cc097872f08421f841538487141115368208ac909023bca281c5030bee3c1c76780010a9a357a281c29b1a7a140c2fb46018bee0b9c14c829b009629ac5568ba319de2e5c4d48b6b177e3db45e081731c7e394457945f7853217dc622860102f234ca300c29914b2295c2f1817715e517de14c8d170536342c5818a5914ae0be417385f71a661d046978f6d1a6a38fc72885fb986232422fbc29902ea32422f1c2f905ce3ed22a6c29b1a7a00944de8ba31456358a281c02505360d1451a90871c16351c6a689bd000113d614d829905a5133e3e9836f06fa0f7e3e88fe10eb50f7654b8c4a875b0a641a74395808a0e4c895437b869e0cea13ec0cb01c23dfa101c1ab1e1107662fd8f34835706ac02f900681bb03747c941cf86d227641b5410189ea049c009800d001610d421e84cf09a207641018101081a09f40e181cf0f8e229c2818dc305fe0f74164427d824e07641018101081a10f426784d106f617da080c127040614840ec8101001e112413e85d30b7e190c1ef9007060e03e44244307817630841cd8f0284fb0eb40ec83f3020211242d6827d1a1a1534687427d875a080c080827d024e10f426784d108420a9c4b486d90da210fc36e85e30bee1164300839508ee0c1c58682bb1a6d180622c83ad040604046508d571abe21cc6ae45f799ba229a2f1c421065d11de59f8dc309f50eb60ec81010822049c0ec8203098600b43238643114e066c21a843d1f0605141ca8dc2840707641f98101089210f42d68421075a080c23b8d1b1ade0a9c1858fba84070eb4080800f089210f42108202875b0764224843d0b5a10842f183f31a22031c1d645e3820210f46ac454d870e031c38641d98202112421e842103b215342decd59065e34422a6c1d90202003c224843d08421534101c533146a346c77980bb15ca080a2a6c5ad08ee346c6b7830b054e3bcc36a80c50dee33a419185d307fe35ea23bc32f08ee348a299cb1b065e2bf2290c5730ade229a1cac00d099e13443938fa1072911de0638e8a872b003426784d111421c9c2ce9006858719140fc41d9820209f40948449087a133c268834f03b2337482e883d0ba60b0c2498477072a0d0c686439586820e5223bc8cd08eb08b4476439593da2c32161c4d1099e04a413e84490202076482e843d19ba20f42e982c3068a0404224834f0252233441580691c150b0e161834f20410b0e57c8ccd012e209c116882883b31124080834f0252049c26188a7058600b40ec834506860dec68c83fb0616233c0378eb486f715cc009800d086a10f426784d10a060bfc7be8395200d0b0e1a7837b058507660ec889e86f70dec1a281d885870d3c686837b06860766486848f121d040609384f508ee0b0c4538573086a156c22484d1087a0f7c367800d099e004c17f85030a9a049c27a84770586229c2b98101001a10d4224843d099e13442ad83df0d9e076439385f683b3076423a42c388ee040427a85c50ba21774009800d089210f426784d108420b0c1c68f7305fe0c7429983df200e151c2de8521066221c402480c519a116f61e180bb1de634bc6968d070a1e19e2161c5bd0ae6004c00684350892133c268855b05860bfc1ef86ce8587178c2de8477020213d421e82c3063e17de76081d983b220b22f1c5bd0ba2177413e8435089210f4267847520222cfc18380490bc516f6224843d0b7a01246918afd1426341a2f1cd231a22334470c8d2e8b7b040427a85c50016112421e810f09a2108416582cd063e0bc42ba83df200e0cc41e180bb1de62e1c5228afd148e34b414180468a8f2e7458890711a2104062e8843d099e134466e843d086a049c2e884f5002600342678b7d0202151c1db83b10b8a229c2b9800f086a112421e854d06760f7c803454d85863e041b645478a0636fc453410188160edc1de84f50bba04a421e85471ba6153442a8101000216f4437454d81222f7c5bb80a515d9151e00783bd07621774781453392e629245368a931522298c887832889eb10f47f644f380922e1a23bc5d1087a133c2688cdc84fb112413e83df898613ca13ec27d0b3215c409481270026003421a8449087a133c268855b0842401c2a384f50a6611dc1cd833307be396c2a686cf1bde07142f187c7049203e42d1c0f10e310f7e2e985d10c76034c109885501220f7c5eb8ae3014a2db2299c72705ad13d62cc8571001e13d47008f650c0e3b0c2e985d10c76429c51b80d318422154426853319a1151e2b885a31c120bfa299c5d10ba616642b8800f1eca3b0c85383df98423bca13ec449098613cc26883df0b3215c40948127086a10f4267855b04fa401a1efc599086a112426784d10ab6130c1ef85fd0be61804279c02d12d228ea1efc4cf09a2049c21a843d0ab613cc27a88a707be377c13488a889eb18dc3e381c51bbd13ce2b88013001a14cc28185a305fd0f7e2fb863b0ba2174c26784d1002600341ef8599089210f421084f3215a04a4007885501a60e640708c7a89e733441978ce884fb16642b8800f021e13cc13e8e011eca181c76186090ba6174431d90a7146e034c61088a717a513ce009800d021e2f3c30485d30ba217d431d863709e613d438182ff0736))) (q (ReplayFast.packedGroup 6 0x1ac3b240bd8abe069414f8299053a07d462580bd136d182e2af859f0482178222ac299053a3e7c07d85e5036a02ec17c82e705de1154252ce49098d11563f680fb036a177c2af842580de1e820dac8710a061d5c21281b508aa1e241de84a50b63182c3fe44a58a0621c43ab8425036a11543c483bd0c5a18ac3fc445588aa06d4212875701f6140c25283bd0e6e16c43178619100112962528769036a21c407d8503053e0a64013801315ce04c43b885550c4a1e02252c503036a0524252876e88ab1de40da850308aa1da43b8862510e203ec14f8299004e004c09785550f0320442264779836a140c22a876f8ed21dc4312882089d7009c00984eb0265182e317862d102d12963ab8425077a06d428187b1094916c640d861b0ff112963c6862f0f0d11562b78425053e0a74228cc4b038636aa0dac87101f6140c14f8299036a129422a84510ab6209a252c8710f7e06d4212875710e203ec28182990f8a12943e58789098a31043c088711ecd129614f8299053a0ef43de86170c521f343e485710e6e312c73d8a4c836b1d5c0138013036a12942d882470265129625285b190e206d428187890b622b9c45445b1804e004c82544a5884a1d5c43880fb0a060ef43de87c50c2e18a43e687370f9106d6212875710e203ec28181b5094a0ef42ad85e10f7a16643e686170f89129643880fb0a060a7c14c87890aaa182a0dac757084a033c43880fb0a060a7c14c84a50b6206d4305c827089916c63e58503004e004c125812b0cee1f243058d9b0f99129614f82991f96091c47644258eae21c407d8503004e004c3b784250f9617941238769025604cc2ad86770bbe21cc3e2442590e203ec28182990f1e129422887bf084a16c469587c508fa122c3d744a58532140c07d878f10ae21c43bc876d0f7e12943c0c1190f01129625287b48f1f140c2d688710f1216b45738871004e004c454878f026522a628180270026209c3da84a50261215e62085b1187520861ab87dc8f2f0a7414d87968ef3140c2d687748eef05d4643476f8eae21c407d8503004e004c3b787770bca091c3b481330ab6215c2ef47778ede140c3bac8710f11141e38d85070e451dce2ab834c8edb0a7c14c876c8ee303ec14f82990ee21554410844c8ee3009c0098ae702620d5c3f1476f804e004c3b4876f026604bc0af872e8edf009c009867715ce04aa3b6c55508a91da607d8299113d1d5e43880fb0a061dac3b6876f0eea1d5c313861b0eee1de42a985990bbd1d5e3b787750eae2b9c3b447578ee21dbc3ba876d05320a743b9875713261ddc2a983551151264e0d6876f0eea1db4438876b01f6140c14f8299053a16b430785b30ef209346f1855711511dce3b7877510e21dac28186fd0eee18943b9476f90e21dac3b785028edb21c43b585030eda1dd43b7c62b0ee51db6438876b0a061db43b8862f0ee51db6438876b12e61bf43ab83b70eda0bdc173829d053616240e4836b06e61dba4b9c50305ee0b9c14c829d0eee0f243108775121f155c1a94871820621c2486c3730fe9223e40b881b0c162062438c0f7050e03ec17b82e705320a7443885e5107a0f0a438c50310e2223c07e890d0ff21fac1be8762921b009417b80ed01662434281488f85ee155c447490d85ee0b9c1e384c70eee188c3b8489f9c36227a476c15f1465233613390d8915f065c28048a980da1db2450c76300d21e7a1f2c3e51bdd222680c8175111231c244fcc8d02e231022fbc8af0bed20f62ae8352905302845eb48278f6a12843c4482189421f8a408c8290f11200e2ae89928f8309d46ef47b183fa36aa3d7c29f05361f046f687808f2f0f841b34719901a12244014607820621c2243c607090e205a2f1c47d09021e320eec5710b3233e20d8c1dd036103ee53582f905ce135c17c82e70a061c6445084d913c21e5c2f1829d200e227c07d479785360a7c23882991472292441e8a5481f71c644f080fb0f1f009c009872f09d719dc09540fb85f20b9c2818719114213642cf829b053e11c42f182991152209c40884eb10421ec431484831002334411380fb0ef113ae14c86110f1e1ebc0c984eb0f2d2046406861110211e3e14c861109c21e3c2428d2c9153140c38c88a105f20b9c26c859f13c20a6c14f84710532205c405881b0f5a18543e284eb0f2a064c0f88a3289d705a42758c8e890f121c3c648a185361c642f18a6b05de0be449e8fbd1142227c23b48a185ce0be426b489f85f20b9c14f802105de39842cc8dfa8bc71c6428182f905320bbc2f18a49113e24f452a489f85320a6c51c8573107b1174285880a8bc729ac2f1471985f20b9c14c87410e3220f42f189c902e227c2439c599104d1e263c48819102e18843e2487190e21ff43ff861d0ff121c643888190c522072438c6230c3e205a42bc599104e206c30a8816907b0a644e5817113e5209e41386190c56208238cc2f905ce1d0438c4823907a18643128822907b206c3078818905312843ee48278f9a18443e447898f121f2c30e87c88f1318ac312881c8e330a646f546d99b421b748694645809234ba303c483090a1e3a300c14108f117de4028789091e201a1bcc3790f71140e2fb829b14d601d42818a69193e05cc2f18af28a07140c14c829b0c0217dc024847b05ae01d401a8f6b0c8a11ec30389e08c8b) (q (ReplayFast.packedGroup 6 0x1b43f181170fc201bc32482330f6901b608b87e10dfa1d6c05e90cb00da1e7208bc7850fba15dc08b84b10faa07ac3f181470a0618ac08187b484af1e740988c62828f1f74304863920d21f941dc8735028e1f620f5c7d50fba123c17c82e70b5a01bc30e84c509a607ac32084cb0f6907ae3ee87e50772006c3ec84e11b19045e08b87dd0a0601bc30887e30fca156c4b481dc822f1f743c281170f6a191c32087e30fca259439a874b1c4a065c3c941178c121e140f587dd091e0a7c14e8969022e1f8c2ad86390fca0974117873f0cbe09ec12b8f910a7e170410c855b0bce08743d442578fba0be41778573127a12bc54884e10fb108be2be854508561f3a08bc2770c1215dc3ee85ad12ca0df4326873f0cbe095c3d485a5074a1e74117811686f30dc41bf83de804311ec14f829b0a5a156c1bc80208387154c0ee81c3205111462cc85531d7d0bde044845505ed10c610d8711092625b43638509209110ae14c829d10051096111809087cb05cc60e4021853e0a7401085f70ae60ee42ad8de887730a7c14d801b08e1051e38d84e10e45009636e82ba8043121c3c5880b091e203200dc2f90026008400d82ef004a0a6c59f814709f50de66f68378874b0a7c14e81a50ac50df62b785710c990dce1b9881706f30dcc405847f10090dce38c847d0906201a1b7c4a306f10dae14f829b0c010bde17b875f06de1d7217bc2f706de0ddc3f442f78fe60df43f3408985ee0a74177829b06ce0dac04483ec86df0dcc1b7876086f30be4173829f0532155426c844c84af078c12b822117910d3623d806f0c120a7c14d8551092e137c3ea89230ad10bee12b822104f5074617d8f62836b07440da432d81a22ce216fc40915dd0b0e11988c084b718644ac424d88622dc2114c4431cbd081e1148206807300e4235421f8aa60b0a037c5ad00dd084e18a8a2683ff0c7c85f41c985d226b20dac1c92171046e18282de81f7102444c40f5853e0a6c24e40a185320a6c16a406f80de046c28180a10f7a188c3e240a1823601bc07a80a101f61f343cb87b901fe1edc1b9875883630a6414e87728237046c07a8ae709d5067e14380a282370a1c17c82e709b2028a07ac5030c0e140c08d861f00de1ef4077806f0236140c30f87bd01ea1d640d880fb00de1f346f783e106f103d6281811b0c3e01bc3de80fb0f9a03ac07a83e51b36067a0d8c0f9033f009417b80b900de00043b5411b80de1f24303850281f703ec28185eb111e1844306881c81f7140c05080fb0fde18343f540fb868a01a205ec0a10f9d01be13b85030f1201bc05e87e3094213d205ec06f0a06202440c80a10fde153c3f184f506ae11ec24d879115ce203c0f1813b0f46104c08d81550dd6141c34e40a185320a74487406f8a06182c07d806f014202f40cf85030c4a0a7c14d88230fd620143cb8d990a961f743fa880b06ae15b419685e308261e34573879f033a046c0d886b10d6a198437785af0855067e28186250aaa07fc41187eb0ec61e5c48640fb8142140c07d819f1046140c3128fc90fba0bbc27a849b17c9067e305850281f7140c07d860a817b0a6414e8557017a25cc1a640fb8142140c312829f053a208c3ca877f0f2e09643fa856d00fe03ec40286770aaa1e340ff8de303c604e43b187ad033e088412d8de681f7140c31287dd06ae1e3457381e302721e7c08d8da8817b0a6414e83b90ee5028628182770f1101be0378ae70a06188403480a1017a0d143f640bd85320a742b28354814302ec17b82e705320a7405e406f8176140c13b806f0e5a1e22037c5030c4a0eb43f5806f0f3d01a614c81b50176028410985db01f61cb4034834f084901a628180fb043e06d42ed860f0f4609340348766849b028407d85db0f4606d46e08736843f06d405085db10e21e6c034806f0eb237043db40fb843e02842b7829f053a11440508553036a02ec07d82f7004a17842cf85b0843f02842a981b5017603ec17c82e705de179425285de8427176c43883a504261e6c3e580a1036a02ec07d8503053e0a6414e872d0b6609346f18557043d0e9605081b5017603ec17b82e70aa616640ee85df03861622109c0a1036a02ec07d850305ee0b9c14c86271b820f243ab8625042634741d287ea8eaf06d42ed80a10c4e37043d1873780de1fba313c5db036a189c0da85db0a061894450472d85ee0b9c14c829d121e0f22109c1b5046a0a641098e5c8c4f1d9c03487a28c17182c40c862f0ffd182e31286270ff1176e57380a18a0602843ba43e585ee009405b83e5016502f639683c8814302f40508025036a02ec17b80fb0c1616c605b800088ab157414c829d0699028643880a10f36115414c834f0f6e0dfc1b887591fc21ee222ac50310e206d453584550f9a184c3de83b7043d11562cc857119f2157410fc06f0f6d02862818299053a1854315883d036a03ec05085e5084a084e0da80bb05ee009426380b71c8237ba050c1b501760bdc17383c3014202ec17b8299004a10946cf80b30426115410f879900de1eaa10fc21f105111563bd806f0ef9028617b82e701760f0c14f8299053a00942ed84250ae2367c6f18c4b016626d43bf80a10f5910963f8806f0f4902f60da88710a061f242d88455076e1fb42128503036a21c43e485b1076e1fb405d80fb05ee009430580b7017a) (ReplayFast.packedGroup 6 0x1546e4442b87263a8a20bcbb114262aa2204c9e716490f7e4de840b01c23dfc5378aea85bb26f416e840b01c229bc71443d1870e0fdc72c8faa87732bec2788ae28143120405043ad9b621a0c67143a5a10e2e921d0d08719590e762e8864b085908861908220872f0ba417285fd01ca0fc21bcc321072e130414e42b78ad615b415b4373963e3c9c56b436f864224f46d9829c86d70aa47c443539f1638b20d1c3011d8a11241a48f5709b617140d1434d8b8e38fa17fc5730ade12b2009c0131f89022e009808a85f7004c77240818026020217cc013199d0bde0098f048353004c0d442ef80263c3a173c0131ef90b760098f72853f004c6d7429d80260bfa014c01300510a6e2ee8137951a1bd454d83f3026d0a6602e9006852310f47fa8ed904ff3d84781427b89720c2439d82e10de6108475d8ee684f312e410940a79d4a029a131c5c11e060d240118e4b0a7e10bc231425f80660e34362840904be3aa209fc033052e1bcc0d086f3027e1b742b58e8484bf03541ac804d0e920ae212ec51720ed09661e882b8829b0c2414b86f50de6368436e86d91b4a3cb474282b92016061c273818900fe053435d906f04b104fe0198309052e1bd437986f71b421b743338da51e5a3a1415c8041027e098403f814d0d361afc34b871d08c2105c35d8f9d0712036a12cc69b0712314a12bc6f30dee1b743338824814320e47c2826102ca117c0198f6b0e761bdc33386fb0cb615ac050818b02a61aac0218567092908d61fb8f8c845f061401d42218be611da103c17312d907ce18482e11f0e1cec72681652016104c2a786f70276199c37581e91dad07b61c783491fe507ae1c68f5883cf00cc736873a8307143483b4181805e0c3c37986f71b42199c027804d126e3a0c0c1818100f6369a0f1c5131c65077618080cd0791068e0978011021a159429f41a18342068c32a41c38432085442a4141828212646e141b187e6130c01685d10866111432583050d9e069e1e08f5709b105a606b83190186368a0aac045073a3caa0a3cf1b0482426208ec1f3024a285a08cc62b0a85045e4538951114503f61848fd881eb228c6e188a6817b3bdc1e540a18a263e1462d883500fe098481940898a1a34aa034c19509fd004e050801280430c243a28914802700843e7808900421f3c26787dd002601a430486490c7a190c3da87e50fc6097405e8dd10f0a03d43ec84e1090a3ddc3a984c920c903d624b83b8817b004c03486430fc618f43f285910c921ed412e87dd05f20b9c14c82ef09a61f5426280bd1a5603d41a687930a02139469840f58fca1f7400982f905320bbc3ec84fb09c234c205ec7dd08f611f41dc87d881130de43f04021853a0a641a985610aae0eb40098299004203d40448a49017903d601083ad094e15cc05ec01300d21f543ee84c50fc615742e08a6b19f100861d6801300d20be47648299053a0a6c68487e10faa1f742448d2b004203ec1b390831a49022614f829b06e637b42fb40138006004a037c4070806313a036c6e90c65004e27a8012804f064c280402189620dac253401b84f20472009c01b0fa601b43da87dd0c5e140c009864f0ca2154c3f2825d07460a7c14e89691f220a4429f858f0b3e17043d484310f3a407c17b401380da006c3e987b50fba18bc28182f905ce0a7c14e80210fc6194c00984c309a60dbc2aa87851bc6078c3d4822105f61b2437683a104fe1f3c1cf81b0802701b400d87d30f6a1f7431785030042194c3f1829f05320a74009836f0aaa11343b687851bc611ec24b810f03c61ea43ec82fb027640bc3654013804201b400d87d30f6a1f7431785030ca61f8c14f802700260a7414d87d5098a1524037878503c6122c04487d91b321e4c12c851f0f52378c2ac857f04ad02263ea87dd0f0a122c209813b02321baa037c0210fc61f74262806d00361f4c3da862f0a06194c07a87d908fa06543c985ef09c61c6c394851a804325a403687b500361f4c3ee862f0a0618dc3f083a3053e0a740ee82910abe00843ce8bc5011101b6036801b0fa6065c0cc89690fba1e4c3c2813904ca1ea40b4825f00de1f9430b84e50b2e098c6e2818a80df18ec0ee85030aa618a43f0406d8fc601bc036863f0fba1f840cb8199017a1e14361873912c902f63c9806f0512081c044c8370f5101b600d87d301121f441bb80fc8037006c03687e1022e02f40f381ed0f6a03f607e875a817b02f43f087dd0fca18442818147053e0a7413b864d045e1cfc32f8155043208743d481a70b3e08b43ce855f0a7e075c381415584ba184413d41178fba006c03687e1028e045c30486390c821f8c3da854103ce15f439f865f032a1e4c1198bc2828f0a7c14d847b090637b43ec41178a0618ac05ec1990f6901b603687e50c7a01bc0e187e280db006c0fe806d0fc6190c6d5406d803603d43ee87d909c20fcc2d6806f0c1a16441b786490faa1ed4262854908fa09747bb874f0ea61bb439585b90b6e146411a82dc80371f741f9829b0f0a045c3f0806d0fc601bc30486490c7a1ed43f281e30b22097405e83b900361f642708485027614747bb8d4f15361d443a986f50d421cac36981551b6e146a05ec1170fc201b43f1806f0c921ed431e87e504ba16443c287dd03c6182405e8bc90d8e1d2c71285690f2613841a687d8817b))))) (q (q (q (ReplayFast.packedGroup 6 0x12ec23c84a915ce3fac417407f8a2e38e203bca311e59008609f807f013e008479f80c300660c2414b8a0308023e6446286f304ae02640498da10342402c0b288351e5a052c2b58a788043027c03f803300ee008450180db097204541908ee71cf9045625c8c590156307c0b9809081b701fc09f80771eda00845018c5f18ce02862788e6a8043027c09f807f00ee036c50181150042273c62e851302ea402c050816480430c8404f807f00ee04fc184825f071a102c01085130a2e31b208ac1e318c9036e15a813f00fe3cfc7b6803300ee317c63584e3140605d418084c918cd027e09f807f19c201fc09f8f6d00ee2d5c04f84b9169e02ac5a381731689027e03b8b4502ea2d5203fca3500ee0c2404f811501b6053c25c807f18b20c8413c8ee721ba318203fc0db029e12e404f807f027e02ac0df8173129506fe08a8077158d053e04f811501b604fc347803500ee0c2462f8a07027e1a3c03b8c67056a2f1c27880fd819a0f7a06dc07f00ee05d4565407f822a027c03f80db097201dc1848c1f064209e477390dd184d036e03b814f027d01fe03b8c23013e04fc34780350a263e147ba80fd04c2117c0c586af0d3204fc04f851318b600d47ba8f8504c201fc08a8309140e036a0a7c68f184904564f3809e82270c2433e86df0dea2f8204fc077169e027c08a8b5102ea2b2c0898acd097202ac0b98b46822b027c03b813f1d662b340ba817315960c1450d8b46822701dc09f8f6f0dea398c02384f1018a2d1a04fcb4500ef04fc18480771dfe199c37b8f99027e01dc0a8900b06123bfc33186dd0576120c22f856b0cce1bdc19182b90a2e00cc14b81a11b4219ac79f817702e2280c1ae8377022a3f046d28261116e1aac35786a90d361a6436380db037e027c08981ee822b01dc09f817902a205c4805851716ce04541d08b60822b05e41848f6d02a200cc0b88eff2016145c33386f70646280c616802d191e053c6594077946a438403b83a5027e045424884b90156279c0bb894b0121124608a84b90156121a08ac179005a11ec08a850d0a2e12444f38177034e25fc2788d8a834f0c0c2e8840f1e2a192c0d34491822a145c286817715e2126c068811a829f26945e084a31765045614b873b0dea1bec379817702e2398c32d8da10dba011c05d8491006a1a3c392883518b63cb41e589e704c215b403f845f03161aac357869b0d32053c2bd80db092a027c08a449182361cec37d865b093615e4248845d1555126e57984f1176a3acc5e043a582f237721d0c177099d01de09f8309098a126c286851700ee02ec00080c509ca2c7c57c8eb10da21b5437b832302e20fcc1d2847f07410e965d6833f074913961c989e315e60a6c25641af881e26aa03bc13f0936145c28684c5008e19cc36a8eb11602011c33986d51d622be425c80470ce61b5475880ab09ca139c02b8ae3008e19cc34483091d6a06bc03b44e782ee2f5a272c0cd0726278c581449b827e1cec37a86d31d62126a271cc43009631aa270cfeb19a6338a267c4b90a7202ac57944cb82e232ca262c17900ea2bfa256c30515c6286c58044998eaa0f2223fc32110b9104e33186670db2442a1f2c62d11910ace1c98f03076e003c15943c3881e1262131c40f060203341c98f5f078e0cb413142599b421b7412c8f2c847f03241f2413b861219bc33986dd0cce1b5415d8dad1dae0a94153813b03d2104c2a786ea827f012409f84dd061229ac23f83c313ce12b47a8823f098a011c05d8edf0076000406289d3185e05fc07083991efe402414389c70335131662c89d713aa3e640c08c1e847f3d4402389e70602132c2628f51008e02ec710838d006a0ad401d8e69012e0004062817f0cc630fc02282dd01c23dfc80486d913ca30d4104823f218d132e1808f51008e279c01a82b502ea307c264d0890002011416e8c24895b11ac26e90ab09422b2a230c035052e19bc73186dd03420aec2b5807c878711fc535813f09ba11842568a991ea2011c05d905b078513166328fe5018a02421e1c301130a2d445aa838d08163aac7ab83c2895b280c54c447f827e11fc51a8c3a88ff04fc70d8c4108fe125c61e447f827e279c5a4413f88fe04fc0b884ad06a632ba256c17116c904fe23f84ad027e28d40bb817115ae131421d8efb18ee32cc7f58287196a143c25744c582f243d209fc4ad08fe0c2424e849b027e3e62257c309064a402c379814d829236847ae819a827f00d418482970de604fc36e81a1222e0532256c47f094f28d487b449d82e2321a23fc47f093a05c456d8a03196e13c403244a59776143c5dc44a383623e244cc449d9c3e11fe53582b508fe0c1424e8fe5087605dc0b88eab13de1a547ab8fcc89433f9420a449d88fe0c1415a817105aa37ac50d80d1015613c408d82510b423224648850f20fd126e0b88ad088ff11fc44f817902e205dc4b6830115ba279c24d80971fba101c833449b85be32e2240c393065911fe240847e893310ec535829301063b241d18f56892f13c46f5448189023f94243c17721d9120654f8a0302ee2e142788b6c80130024031803e88ff05e486d447180022a52235ca351589118e1848f991545118651a8b4e88ab17c47aa42bd864200d46d086dd009e3cb40bf80d509fe0af4738444d81924412218c4b912e910b674b897480ab) (q (ReplayFast.packedGroup 6 0x76a09bc13702db02f4010802508860c0c76e803f056a3d440238001017603147fa8f610d2a03f60af874c817b02f401280fd027e04dc18080b1018a00044b68393065a05b46c6850f1b1d05b601f8f6d02cf145c6c840fd804a43ec01040bd805a28d4012802102ce110c05e80fd008e02ec062800112da0a1c4ce815f033627a486a908b1751002601f8033004200940158309052e402c33c832502921bd437b812f0cce041c0044167807e009401082b51e02059c82c8001026e0c0416e841682cf3cfc5db413f83ce00fa09bca351751044e2ea83dc81fb3d4401f40bd9df60092058cb75007d014e0ba8ada807f044c01280bd0602014c01f803506120ad4058873b1902145459889e7140e2c9c55c82df01f902c60898025017a00fc05881370041044e15a8021004a02f40208053007e00d41848b2d0d1e2cac0af844313ce281c5928ab71db226f205ec0bd0226014c01f8c81027d044e029803f004a008405e873b022619bc36c813f9c5a2c7a089cedf008e2c7458f906d08920ca484e40bd80a600fc37a86f31cc6368476f837280a702c4012802100a602f429e813f0e7637dc28a8167061204fc19183f300a61cec28a8df7004a008405e853d007e02c4015866f1cc6368436e847f022636941e5897116522c8c0bf845908861a3427e84551fb5059e0ba909712c62b6c5708263155d04fe0128021017a014c01f80b1026f1bd43798e631b423cb406a909702ea3a6c55789631f2e04440a7805b02dd02f60298137061202f419183f3007e19bc731847f022638b458c40bd817a014a09bcedf00f5014e01280211e0204dc58e853d12ee00fc05880530cfa19fc73186c1212e3f5c55b8359027e1022029c30902ce0c8c1f98021004a3c0409b8b1d15ba00fc01a8da51e5a035402986df02263f5c5928359071a39ca0b3c021004a3c0409b8b1d15ba00fc01a86f50de636846d28f2d01aa014e7318297212e059c55b80531f2d04de1a9803fa14a00fa05ecf8b00f705d456b403f856a0084012803f1552010629e8a6b08923a0404c815f22323aaa01fc03f0dea118a01fce631dbe2a8a012c137004a130c44480bd026e00940b6807b00c642dc0ba8021050e00fc3318da11b4a322c0bf815f033500fe05e816d00f6018c18483230066010401f8149033605fc6d2867f0d8240aa0b6cf51017901ee09b802502ea2d6a012c137017a00840df813900f60094695888902d7057c1438ee8804b04dc05e81bf027201ec1848063064a011c1918033004a0a5c7b685171a6234cc12f8c8d1a4a01de089807704b21aec331816d001104e60198021021e0c2414b866f0ce6398c36e81a10cce1bd415b82bb00820c94242807c80f700940df802d026e02f40108309008e02ec0318325023605ac03d81390316057c05d82910001062e69783291a5904e605d8305097236c471f8741088e10d42e28a49124e1b3c101407b826e145c2fd4063808e00cc010810f06120a5c37986f71b421b740d086671b4a3cb415b8041007e04e403d82611cfe07a40e08f6d0d5a062c0b380630ca906fe05e8f51008e06fc09b80c516d906fe09b8b8902d7011c05d802506120c142ee816b0cce1bdc19183f3138905ae77780bc826f41f405ec0bd027604dc05e8025004205ac571817315a105ae10c9123095a1a3c57e413ba2362bfa09bca9f017b01d405e85bb004a0a6c09b83050ba20124347813b018a2bc209dc0491b6209ec1d684210a2e06fc59440bd80ea009402480bd05363cec286829b0cf2031454e40bd826e17441828021097236c43a084210b9e2ab428b8aa6804b04ec0b58213004a02f413cc7771a3902f6109813b02d600945208a3d0042043c18480bd1a3e1a3c2098d1b1cfe3fd46d08c870de605cc1948ccd0ba6348205ec021042604ec0b58025021e0c2464380bd1a3611840af8ff5087a011c0b98f61017633343a684c6817b04ec0b58213004a008464384b9148628fc79f80bb02e6333414384af0a2e34848188feb0ba60ba42638f25201206cc09290d503350096184906b0092391c05e8dad1d2a198c23e8024817b02f42458f3284270ddc0b5c13b006a05ac57c807500923dac58f84b915ae09ec28b8b2102e6084c57484e1163105ae82f816b15fe417c88d416b8276417c0b58b011dc227020b5d05f061212e40b5832319ae101457d8279160505ae82f8ad10de636847738da5064205ac61b8afa83e71b741e584591b423cb406a8da502fe12e477384fd05e23aec17185710b3206ac059413b82762e0c0f98377818e2dd20f9c13b146a2be209dc07500960ddc09d80bb0042043c0f9905f14d60c244cd80491eda145c7238bab175a2a6c1f98b6102e62dcc7f585d30512094c327824f1e2a06cc09285f50be2066c10b900921a90dde82f8aa28277011c010810f1e7e04ea12bc02d00422a3c5db8001018a279c4b682571b050ae615c868f06bb031c6bb42b9818e2ea214fcd1b0192334212bc0e1029d07be06390b4837f334c1534165860a29ca0a7c393060200ac06790cd0bd202d421b802300be082c35e413f871a0c04022829f134e3fca08ac73305260e8c0f586c51fd2038c2c190d513ea11a46ce407780ee3f4c3798da10dba3cb41eb8fd680ef0f3c1e6807681b70fdc1d3409f8196082c05a409986923b12049c74119d6) (ReplayFast.packedGroup 6 0x7ec02c8c4716a613741818c59097231841ff829083f712e4181828480d731645a7802f061e0c7c25c804908f62a0c4b383ef02fe035479a84ff08de07ec63083ff0a2e3f747c3806b152907ee2fa8293033605248208e95017610840fd807709a901be0a58a35169e12e41318c3b06062af40378c61050b40c460e8173185d098e0a58a35169e00bc1878059188e0c7c0248a8312ce05fc2188f3518c217ac28b8fa9201a0b8437d8149091a1ba40cd8277080e18d20a5ca3521c228d4131831f0972052c185828508f605442539077126e41047e085170cc6199c05d80d502e2368437b89671fa605fc1f984ff08de07ec1498cb4850b052c51a8263050a0fec14d4285946a0a14131414b946a098c18f84b9094e0c3c017814b08f605447fc90771b6a41047e085170cc6199c05d80d502ee368437b89671fa605fc1f984ff08de0a5c2188af3050e07ea14bcd191aea0244181903082970a5c024831f0536052c5a98467166e17cc717414b880e35ec0a58caf02e633a214dcfd30de61bdc0bb8da10cce259c49b817f02923b6c0cd828719d10a5e6b78b5300923462142c04917062d4c5d341fd83fa0a120fdc10503f6066a148c5170af23374208894084c7016425c8a35160e2e3c1318d411df609ee0248d0284c73fe413183031a05098e83b851702ee351c8188cda84c300bc6da425f9e2631f212cd0f7169d095e0b88b5a842705dc5b6420580b205c464941dd83ba30ac0b98c18811b038c04641f3863e12e449e81b501c60d9423684f7011a0fc400e82e91e2a176407e41e99b8613f20eec17102ee31ca089c6cf019a044c0ee41e786160c3c5c8418b8356062a0e8c2871fd6174c09282e309723fac2e9847704a6092c2f889fc81b71bd438380da8383283479241bf8642063c20d87c283170c14066842a8297174c4d1413f89aa3d847a240d98c2a224202cc13f001212e406c80ab00b2052c09f84b901b202ac02c815f1fea2584122819b087a3aec7f58ae721221d0a0a5cf010279036606c80091459036609f80d9097200242498f0103160164182814b1b621b440b98421054e321206cc13f0012124c780818b00b20c146d88e3f0842171406c8393019a080c0b989fa81b3002406c82a71de61b4406086dd12be2fda0c5cf01056a12e421e87411fea057c75d830505aa1d0c22884b0820f041c05c416d806a00240018be902d2343a09fc13f097202ac02c8efb08f600240b684b90156016477d8009031606860b88c84831712e4055800300b105b60248c3882a70124686413d88f604f20a6c393055e0aac00783bf1e05052e18a82bc827f002463e413d80922e0209cc62910d9044e2e290d11e0503660048d0f17d200d406c40fd86f20dba02cc00900b2438c0048059173235645868f011a1a153405d800103e6198c368910c81b342bc66c40598226002478080591c2a137202cc0fd02263c0476f866f06060364190805881b312e477340599dbe19d46dc86730cce031c004813900b23bfc7d184b9206238fc58b85ad0d3d016676f8e3d00b219bc61b8315006a031c6d180d9070e36846d282610ce6199c14b81a100122b0c4e68dad159209640a9814b08b61c346dd86570a96164c291413980122c3c77f8c50826f05cc64240a7840a035c05341138012151c15a82d701fa0024089849301923b3c57b8edf159241043378149090a368443a90f11b49044e00482871d9e2bdc0638edf208205343374107906e3cd207ec0fd0012041c2498f01001205dc5a6410781fa0c0c25c8009206238fc5d185ad0606031c76f86751b721a7c5cd82f71676100c1d540fd80123b3c5c040fb917622f431688b88163267c77540778c721a9a031c0451e420a7201fc84f10961224428402583a6370c3e140218a26339a004c025007e01dc0108309056a02c418080fd088610e40048139008e018c0bd80bb06460fcc0af8eaf0d2a3b640a380008013009401080fd088601dc004850901f6041c5b440fb80ee008401280fd0886002428a802b01623f6c01f82b5020e2dac07d8a0316c5041e0ba807681fb02c401f807701fa04e4023806302ea320485b8001197e0ad401f8025008a01dc09c8063216e05d418082dd13ce32da07ec077027e144c05ec17516c902c601f807700420c2405e80b10272018c0bd83250a2a057c7488ee8817b00fc03b8a35016204e40318175216e32ba058ca3500ee01f60ba8b6080ef0c2401f80b10272011c031832307e602ec0128021017a01dc180807d08860314000896d072603f484c407d80ee02f401f80b10272011c05d802d004a008403e8a8f19ea00040888393201205bc12b407d804a01dc18080bd007e0c24058813900c60c8c1f98325008e00b4010802b056a145c16c82af055a10dc1a480c5000225b4089909880ef02f401f80b10272011c51a803300420094015810f052e2a0453e813d050e01dc23d844302be01f40cd812f02fe041c80b8fb680ef00fc0588139008e28d405e8bff0612018c192832300660a5c1ae82b90a2e35f46bf833f196201dc6b840bd856a0094010804100420094762803f016204e4224830900c613542ae8b3d097a12e419183f3008e0d441988335060e3fac0e88e2a816300b40108025005602f4221816d026e057c4f480b101760314000896d02220e4c4ce900919d6))) (q (ReplayFast.packedGroup 6 0x3adc0e48ea90b7e0d84803406b806e30840318f0100ba111c210806b1bf207d40dc80e7020a0fcc08341e188420b72083c2db03de218410e886680d701742108063006e3c0418f8c21020e063c1408f35106e21540358090820f00dc02e8c2100c6111c18f84b9127a29ac780820f056e041c14681f91e160b9c08f812702de064c79a86a7206e0782173cf0105f604ae26881011bf60b9c00f812a85f7214c579894f1116145c4269109111a13dc44b4107884221540838090856f00dc107829310aa024402e842100c600dc780810683c3022c0564107984201ae15781ef07ee2ba40528bda80bb00dc069805d006e018c26a8dd31b620bb47b084b91e0207842af8c21105e37e46cb815d007e066c15b864505f60bdc08380ef00d50ade2f9840d0ca1078602e803700c613546e9831f097224f45358f011ef600440ae8c2103c21f1c15b8281062b05bc184c36501590ade42a8af305b60bda0f0c1950861017601b806309aa374c780831f01a6308415b805d04aa063c1408f3510aa17d42288af303c2145c4a741e1911a216c442886b03c2006a15bcc2101a620bc2af8df91b2e057401f819b02fe012415b8afc85ef21d4433862b10ed017601b806309aa374c7b0831f097224f45358a25002201740b742c38a7e0d8c056405d9842034c18f84b9127a06540cc8f3510aa166435380910b9614fc02e836306760cf437c8ae917b602945b9423391fa372c4a0861511ed00fe119803e857721fc308888280d701ac11986451e8623f443542338466123c8494233911a122c4434107863e13ec16083f0815b0b6c1644037863e12e449e8a6b00c6289401b82f707320cfc07080af088e134405c81d9035620bc6fc85f9027e13ec2d583f115e602b416080c5046502e60708399063e24f405990a7106e03e467f40af897224f426a82b9026a041c1068ed880b72f7416188cb0446238a01bc045063e12e449e8a6b00c63c0451280b9105e04d401b800f0046016c0b7812f1dd61084223828d1322066c009817f015e02ec07c86530576096c1d9851705bb14cc15bc04709e628a4337425b9de634a45058d2083df3f7c15740af80c60c7c05c813514d612e449e803700b605bc00780231dd60a340cd817f008a289409784471322004c0d590bb084220bc780825b0ca6041406a80af056e16ac27b82bd111624ac28b81ee857b1914062884c84b7018c53580b9063e04d401b800f004612e449e805b02de04bc0228a25088e26440098eeb051a20bc07780b5106e1934208423390f208cc433413f920a242438f825b0c3a241a09ac1c5052e365c09284d4806f20bc022831f097224f47808a25020e111c85d82ef132200dc09f80e901f231ec29b8134827f0c7c01b84b9127a3c0410180b30a6e03bc09ace9f1f8d041e13f80e9027d02e618f84b9127a29ac0318a2503b20ae42238991020e12e40318a2514d60c7c49e82b9088e26440ec8135057a018c18f8a6b0572011451284b9127a111c4c880130842076409a80bb1e0203a407c80f7017242b416e42398472236411688fa85bb0c2415dc2dd05763bcc68c430985b60c2211cc2390466231a184c8cf0472247a15ec091061602ec07480f901ee02e48568af307fe3ad215cc1d9097224f426a8f6100220834083c18f01be041a106c16f0e0603720ecc4b9127a003c011805b00be04ac099900702ba05bc86a81d8826b018c022831f097224f45358f01144a09fc21084471322004c1019009016e02cc41b820d01aa2cfc280813502fe0a3407790ad056e165415c82bd05bb0ffc1fb8ef31a410af615d817319590aee202832f1a510ae6440823910b10ade0488af306160ffc1578f531f5d0abe5b9832f16d90a6e26a827f1b2e057476c427f84fe135214bc18f1e6a09a40cd42919e16389a142c89d045a226a027c02f063224dc33d804e84c716a410840db81b6335a12fc837209a0842102c0e50bfa0faa0fdc2db1c4d01ae427803f108a211c428862b1819018e035825f00c601ac6278ac31cca2d32031c06b00c608120b4c609082102764c88e0280c7018c789806b1f45018e03590e700d6027418f84b9127a29ac0bb81710926018c64283031b620d345438f2f1e3e007400a83611c4e0aa419d4063897224f45358c85060636c40318bcd19422d7c651802f02d1027604e806b21cd0276035804900df3fe40b88b5e80d70164131806b013a01bc5a9847b1e2601247028c28813b01ac148806f00d60c7c18284c3005a12e4789893d050a14e471f8db10bae17146f5809d08663c7c0fd86cf06920074006844f06760b043e19034850b3c4c1ca831f060a12e41508e3f1b62175c2108453054e3bcc20c86d109fe36840bf8967166603045a3426384c601aa0fdc31f060a12e47018ed5088a1b3a04ecf13097206a41c6809d03f6007400a8445086640b4142406f80d601bc148cf1308290a160a585c5204d01be037806b00b2098e78981dc80df01ac789806f04c62d4c6f542639e2601941d0825d090d07ee04e81a9002a00741c6831f097224f41828f3509fe17e4236814b0bae11142b082db07820f84713409d8352007c00a801d063e12e449e830509a6175c2e2809d02970e3429f83611c4e0cec1a482da80df012475886d507421bdc03f406b829611ac0a58a3500de0164623806b1876) (q (ReplayFast.packedGroup 6 0x10446df8dc71c560d9c485891d06e2244204ec05b125e0494452819b028a03d2030c0491a0d009e2498cdb012226fc664401380c6004c0138a6b063e119c59b859909721f0c49e843d144a01840da85f3025a12a457385531e1a3d2c29f4061863e12e423387c3166e24f421e8edb144a1a9c03b8ed10c7642440578161025a0d8c5a0402780263fd4031401d81ee26e2009c31f0026009c0d48015039200741828063144a36c471f8a6b088e17140a54027804e004c014c3051b61009e01480130a72009c031844900260c1418f84b905020a3471f8a6b1e16171435382db200e2cfc713836303b5009e0138063088e11240098395144a0c7c03081d503ae0734367912b002a0b6c71383690a6e0854031844905b60c1429c8447038a161c14b8e3f024a02741de88550926133c4a785170fb5027616d87bb099e1e9c10e87b280c3018c2248013072a009c01482db0a7236fc1828a25063e12e471f8a6b03ea171473086a7200e0054713836302de1f6c3d387df0f661e0c40f848f181900a618f84b91279009e789801280371cbc29580108027006c0098063144a0c7c25c8f0114d624f4013834d1b62401c223836101fa0054056402780c6006c535831f097224f47808013144a009c26a899d0bb2171c29f8361072e0b6c14840278036009c00984d114d6018c18f80291e6a4424092826e80530a1c18f84b9127a063c07c80ff04a607cc0d990d4804f004c00d831f097224f453580631e022894013834d1b62401c223836101fa00540fd402780c6004c00d8a6b05d20c7c25c893d144a009c26a899d0bb2171c29f836119e20fa41028e42804f0c7c25c893d144a111c268802704fa390410581aa804f0a1c174831f127a009c143831f0bfa17e410b853f049e0d8407483e8804f0ba4176831f19fe0f9c27d80e900c20b14014401b804e004c00d899f063e12e41a68e0d115d00a61778252804f004c00d899f0822018c512831f097224f4535801b1b62111c04e800100c6006c6d884210026267c78080e7004e00a407d81628053018c535831f097224f400d8db100260d3480380270f76380c19983370b45009e031801b1b62111c009899f0b09006e0318013063e12e401485c709a2174c00d82451c1a009c008401b802600a42e98411002600a42e98e2b003503ee07d888d0c5a21aa07dc62f0271021e69082351a5100de68683f91a1d006e18f8063002600a42e980870d4e09cc25c803704aa37bc2ec84d102420c0c17480fb003602d4000887f10fa21ec24486448037086405d824701e2039c00d8645091223dc46a86b7117d03ee18f8063002600a42e980870d4e09cc2ec84b9144a00dc3e18def09a2048418182e901f6091c05a84c702c721fc43e862b10d103ee0cd82191ef603ec05641198c56122447a401b908224fc47c88d703ca006a07dc16301f6247448d88ef0232245a090c72f1c260042043c4b900520c7c2808b3f127a004c26885c70bb20c0c0318a25133a063c5358f0b0586076a014c30305d20bb40318013063e12e449e84d5047206940d981210252096c11e88cd1e1600a414c831f127a233478582891c1a14dc056808706d10a6625c893d167e16ac14c81da8537162c326425b80c6004c26a82390252048409281b3034a0c7c25c893d06060bb412d819a84eb131c0734271928a250c30788f68473018c11c815d0026135408f812714d60c7c25c893d06060bb4137850104b70b6c12d426f850e092c13785a50381096e18f818f21aa3c2c04582c883830a1c0e0423980260c7c14b830309aa10841438f25049602ec06580f9042e16943278e2b1b7e0764073422d825623c210dc85311162bca073c25b01cd05660078158813b011404e41f5906e413410741ef9af628d46b441d9876607644a3862b11f5078646d83e511a9076631286230c3a23e20e4c5751cad04de1e988d3084a239a09ac22311c104ae116821d118502e689988dd043623a2057c6530be23b2a02ed0c3092500de13a82710a01004e02e8063006e0c7c25c893d14d63c04512882f0172034c02280af0842111c0928df9132203e40cd80130b7a194c073895709ee041e16d88a6815f3d8405740b9806e124c062805d105e018c78080b90842049408385bc81cf357c1978d16817320bc24984d50536365c610815d01cd017601b8493063e12e449e8a6b00c6289402e818f05023cd413a883710aa034c0ec82b9088e429a02ec063006e0c7c25c893d14d63c0451281350842111c02e80d3008a07644c88e03002602e406980bb092603dc07480f9214e08e48568ef31a1a343c1fc8d1680bb018c210849314d63c0418f813703921c0c02e870302560a4c42a41c99e2a214c10781d9016504de24980ed10aa1c0c2ca813702e64284151413580c600dc249831f097224f45358f0109aa3d840578f7b00221c0c069816f10aa0a4c0c98f3506121a9a073c03f02e63292035c991016501760cc8854806f00dc0698063063e01740c78281026a3cd441b80e680bb00dc61080631e020174223806b024a20bc6fc819b02fe0784083c2db109101ae01b8063041e01ac610805d088e0c7c25c893d14d63c040738293051a07e4785831505cd039e03580371842018c02e8f0110aa253c0318f0108420c7c25c893d14d60abc7a081ef061e0fcc192851715e6) (ReplayFast.packedGroup 6 0x16e04d830509b2135422480131d723c54171808b003604fc57982db00b6066c031864480b725e408e82c7126a016c88f80cd20f502be0ca80628137004c04d80af09aa1124223901103f2066416b88a700c200242a340af85c6135422480af09aa112417180130116026c2c69037051a0a0478582db05960b2480a82f90d0204a414084d5088e10d4076810301ee01ac610820f0435034e131820f008a0a72067c6050bfe071429385868163337c76240a79d4e039a04dc4d5088e112404580130136384c08e80a7027e3b0c02d8cfb08220762053c4d508422bcc2ca80e68137135422384350892004c0cd904f1f06026c0e28587027e041c322409b8026135421a819b1f06413c22384490842022c058813f15e60af405d80e68117022c009809b060a02ac068894d1d72337c14384d508920b4c009901104a604fc09288a71aa236146b489e71775026e04584d500264044223844908420a1c16b80a70c0a033c7098125027e026c12940cf8c0a0a1c067813f114e1912067c287033602c685485868117135422482e3011602be16d8b3481171354223808b015603444a68ef1066a034405582fd129a135422482e300263c9416d81291eb62a12045c0af097a13542238ef105fa10d422482e300260a1c053808b0382066c09481b31f06064478582cf06723a32057c4d905da1354223843508920b8c0098287014e1814045819b0b0a0b6c7c1813f114e07ba053c28709aa10840e28587014e066c81f826f049604fc1048274814f07140ea828704d63794127813f0137032c13a408b823e057424f816f024e022c5a0408182ee08fa031c47b022d01660678146803736fc00d4029863a06d2012c2951d1d006616880188027004c03184230049004e04d8012804f2b9c6d581610021004e0318025087a11ec2618059002604e425c87411fea25840af8ebb1ec20c140cd89e9052e063416a88b515ce07dc2e981db0e06037401380e30b85009e13d8029009234040f3802680ef012468540298192052a013cc8316fe2f9c6648af51a0a00bc053402580c6009401485cb0ba6009c31d828f00ee3aec79a8193015101de01380290026009431d810b09a2018c080828f032e13f420e80b0804f00a403180271e02016400980250ba601dc21882d700c2065407d4077805212e403180271d7624f42618059002604e401285d30b7e097c6d882ed1ec23c042e882d700c203ec07e8717083a065428085f500ee05bc10680af0102022c41640af8246034c42a80ae81fb00940148637032a3cd207dc011105e228a013c029002612e4110802680d30324386402780c6130c02c80130272009408084211e0200a42e985d105ae03f408f81250282427c381811900d20bd4096802702de2154040808b01f501a600980fd028212e403441198052004c07e8141004a18dc0d540fd80b2004c0318f0100c20b5c21080250052174c2e8819b031e063401381630e06370c2c581a88053018c7808028815b007c0984029815a130c02c801302720094014821f00c60b5c03080fd0332228a07ec4b9086a111c26880fd0fbe1f6c6ff84830f0605043eb40f58a6a37d2056c06300520164009802509720b5c03080ad1d76073446681931c1d02b60148013004a02b435380f5021705040c984fc81eb004c02c80250052018c080806105ae087c07a8287051a042c77540298052026e78080628053026c014801300b204646858ecf1a8d0466009806301360b5c02c8061039a130c09c802510261c5c6f685290a760d540d28321097224f40ab81bf02de3d8408c80f905ee4024263411982ba0c8407183e91bae0464419862f0c5223ca08cc91b023224720e6c0110e5e228a0e1cd3d1a9a0f446a341a580c6069400990c8834b026c0148013034a0b5c04d8059004a204c03084111c56246c48e8489122d069604d80631e02004439781628137130c02c80130272009403184b9086a112422384d1013603f40d2881302820b5c3ef80611c8a1f6a0b1c01300b2066c0c682d702c5026e03184490026016401281a5024a073404d84110b8a0ef41d881d103ae080c0e18bd901222dbc664838b01ae1a4204dc063034a004c0ae80251026112416b81d103aa0db404d41d18026050435381aa839b004c0d2814100b2009440980630892018416b8f13082238ac48e89190906246a0d5c19509f9069602c801300c6112416b81a483530a14116848511ca088c4684139805a296a012c0130972009419081a90271052e5ec80c319b504e671f84d500c6004c0128321029606ac09c85f90ae20c1417482d91dba163402c8061050e03dc1018c21109106ae25c819302ae332c26a414b804a0c8400984b9029606a62f9847709a906960cd818d1b7e058e07a80608297004c16c84d5004a0c8425c814b00260504034414b89aa36fc0318edd00260164030819b031a03d2057ccdb1d9e3322056c1d304d2099c0f4402580c6004c05684d51c7e04e4012883700b212e459e806105260b5c2108539015e009c2c5809c804b016400984b900c602b459e8e3f00c20a4c16b82e309aa04e401281d104de066c0c6858b01e90516480886b0456238209cc4b905ca11da096ca3914ba297c4df8a6081f703e441640af8496016c01340ad80c60b8c00984b909aa11dc01286030a6e38fc1828f0105ae)))) (q (q (ReplayFast.packedGroup 6 0x11ec0248077802600dc037860914d600446f5406d802618245358011006e01b4182807700de026c043809102ee2b1c6338b5109ba13bc60f4087802639ac2f682db126101de2d085ff1c022742036c06d01362bec5c28d2320ee30f2037c6090bba02ac06882871e4a1684573813e80db026c03780770bda01b40bb8ae316da41dc668406d86160ffc6148325152a1bec11d823100d901de5808b8b188641dc696406f860a18242ee80ab0d460a1c2d08cfd0aaa04fa01bc06f000600da037c06f0c1229ac00880ae80df00dc23d80490c1229ac0088deb00261824535801101b2400403783270de6368405a8a95017605c427c80d90c12323c64485ed08222512037c0130c1229ac008850f188605c464740378c1229ac008801300ee01bc13b80370c12004c04d80a7010e037419586f50df6398c36986e9008e0a9c21084d50b5a18cc05c80c918b217b462f40b9812217b461a40878c12029c80080cf152901be535860900ee00440098087006f124c87e803700de05cc56a40379a1a00dc68780698b6a0e1c034408b98ae2b0c06084dc810f021c3048a6b0022029c009809b00ee02e43028ec30bfe38040e981c512a6149c29a89f703b211cc0db80f9115a022c4a740b9810e18245358011014e004c04d8077007e03e405c80cf01b60376213804881b7137420a8e6b010230542778b46819f18240539001064e1bd437b87070cce033c0bb80db15c624dc5b640db853e05dc0a88ae2819f30a461e844d1875021e0098609019e29ac00880a70136021c3049050810f1824043406f80de315c060cb4d09de306a057c1a1187101de03b80af050e004c70080dc816b305c6218b491d7a2afa057c28700ee004c07340a79d9a03641ff8405174a31647fc8d6e80ef004c03b809d86060a1c26a8eb909b2111409f84bd0b0e1cbc0e281c080ef004403b4087882209c203bc013050e13544fb85ff1b7e04fa031cec5167a166c63a404f809e08dc11388c2809f218c111885a807f23f4119803f0c5a186c4aa403f846623f4481861311fd007606580b480230074009801112c200fc0f8843d0bba057c2208086807f004421e815f003a004c01f802b06063b141148ceb004e2a2c87c403f803a00440af8961002607c40cd81c71b2e0074008843d12c207c4027815f1db227a42208f6108f6171c893874d007e01dc01384a9116a1194160837b0a7d00fe004803e809f004421e8013003a380401380dc807f11ec09e816d02a5004600e803f0bba02a4027806300220c1426b84bb0bae048405485dd00261914043849f015d018e00e8101007e02a402785dd0026018c10f864505b6066414688a71b9e3baa031c01d007e029c2ee80a9009e2bcc0098e0101ce02743228063023a21541de80e905b62bcc09b850d016f05cc66340638152004c0cd82db00c502a62ee84491d8a0d2475d91251d0201760e58df30391013e00e803f0bba013c008801d009e087c01f85d70bba17140098e01015206642a382db092610d4009805d0a42040c07b850b02161b3c10180c117f502a610f801301360b6c02ec92d1262040c309891a809f007401f830500263804073804f09ae12ec02e80a9093e151c057c2db0e2d02a6083854680bb004c02e40878336071c054404f8026039c2ee8e01014e021c24980af0336047442a83bd11fa013a057c01301ce0b6c057854680bb026c02e40a78bba17146e98703019a0e4c0eb8202810f004c04d80e71c02017616d88f1125a1854498404f83c204ac09a403f80260074700803f08923b140588b3d0b3612ec63a828701ba01746558d6d1ad22e8c6b18b17020e06140a4804e80bb004c00e8e01007e3b14058841108922cf42cd84bb18ea0a1c06e899d067a3aec7b085ad001201740a48157093e021c05380b71dda143406d8d84816f31d4004855d0b5a02dc67280e3161640345cb40e381c638ac000887c816f09247bd80bb03863c8c16740a7933a0a1c015824304823dec0998023014e02cc0828e55042d029e0ab826d13ea085c167900914d205ba043cd8b01b6360202ec013020e07ba01fc03f00ba007404380a700230a340cc80110abe02a2053c01301ce027432280ed010e029c00880f5020d029e0a48ea7016e3d047ff40878842029a01fc05d050e007400980e7013a191404380ed007e052405b8fff0de61bdc07d8667126e2ed45058bac816f2f048068b30807f3d842e380111db2090467280b7000200fa076c50d1b16282c6c0409d995635b46b48ba3013a345a043c4210c8a03b41868a51010d03ee5908b03165222c457040ed9b1636044df8d3480bb007407e805d03323ab202ec01d01fa087c1438265002638042108dfb0b3a03ec08180ed01ee02d402e885f02170aec3148617112903ee1328411050e03b407b80b5013603ec610887c820f066c7c188ac81fb00740098e0101ce037207dc4051ae60b8406c40e7902619743e340e3a012038c12080b7016a005c06f81c903b5038e7bd82490392421206ece2b082208ca06cc40507fe346205cc88d01b221aa04dc5170a1e0124696401d9fea007202dc44909a9007602d809b060a3c5400e409d89de2c5a045c0b90289016e04d83050116004c26a8eb909b21124223805b05ae0374579858501c6027432240e3897a1124108907b03ae062a06ec01b027d) (q (ReplayFast.packedGroup 6 0x25b467a81730a1a330a040c12d0a1a0fec6c3405d977a14345db405b8dee199c3798da112ce24dc0bf81490526066a011c02305a200b6809843b06920202011c05b0182008c016405b889201a402d8ebb00b900b6016817701050256252850d0a2e2f02011c5d100460c0426a82e309b23c5402783c901763ad2041cc6f09b9020675d8b352249013e09f8f56801f003c027896c801f0c0c06080810452003c1fd8c5902e232b2007c983001e10ec26a8eb5060e00fa040c131012a0fcc7158293074604f402380811d8a016c59e85cb01063bc209ec66f0ce636843338967126e05fc0a4819a826b32bc0c28d7882632eac2868ba6825319cc333866f1b4200bc3598e82812b030419186f50dee398c333804701023b14224805b167a004450e8ebb0b9612ec25e81c90a7e020e19a8306802f005c041812901a20a1c0a2811101d2181409880c1012a2ef45d88bbf0bda025c4a280ff108504a66be8ba9196205c40778c5d020a35da041c0830bba0c0c060828701a23c947df813507e62a5419386f70cce04f404c853d08922874094413d8232000209ac303028226ca08cc16504160d2c1a481bb03963c7c7a64083820e030419286f50de6398c6d080470176030414380a9023a38ac2088083027202c45d58ba5174e3bd45d640a99d8613e42e9824e81070a1c08e813c802f005c4b680c1064a1bdc0b986671b262d9a027c1731961005e08c8303002e0b44809843b04520f0c0a5802d069617141df814d037a085402740178182005c238802319f63f541924023852606c40418ec91eae17441be4017860603341c989e3201204d41f98cfb1ebe2a241a583490b8a3c0c1b4800f002e008c054814d028e072c0bb8173037204cc4e14135819a0e4c4f180c1152a004409a80c521dd046608c81448253136c51081c91de10466060811907e638ac149812905a2260c809843b0016054c2e58f231d760b220a9ca210ca6265c1644129864a1bd4731804701760204762844900b609fc02f8ff08233030454a8129017604620a5c43b20260b443858a21166a3d5a0a3c34906960e4c0228f570a7e3de415f898881533c7c15480a8828b030419286f51cc604da04ac3270de636840178fb902720254806414186060f1c1e282f10eaa04fe1548b34827b03042088139169e2eac5d28ba7175a05442bc85ed129224841ab88aa827300bc3598fdc826f00040234135861e2a547358065018a3a4c0c18c14825335cc54a832701761bcc6d080811d8a029c5458dbd1d8a1124017900d009a052406a8f471db215940354081810204a2098c3fb1c662ec2096c3fb1b0504ae1fd8d7082532dcc6768c2f030633a2093c35f16f102ce3408369073602ca092c17f01aa10b2091c185062d04860ba8ad2823f40c47f584451de104762e9829b04a504664c1843b001e09fa069c2110b4e034a08bc17101de1372089c0970709042e65e81831845041e16883032026260c21d80a700163aec4ee9106820b08a4175824d0886057c16882ff05620b94757871308ae0b242b28730820305ec79c402d95e600b4048409d82020c7c1688b350139040619082d10e7a119c59a836506c2224c27d87c30bf2056c21784aa81fb03841cc8e411c6e027e04f805f06be03ee1cc801d14f6390204ec2d10e8e027207cc183191503b63378e631b421bd47b780ed191503de5ad8175171103d6893817c81df3af47a78f6e81db3af47b78b8681d30c0424040e781aa4232071d09701bf385c7d440c18616030206ec3fb1a4d036e67886811d190366077894080c7018c1b5891a819f004462240c1861e43fa05cc40f16f502d67a08f6e815f031c0628ccc815315cc16640a78a4a14c204ec89303fd022e733806d8516103c1d1806c803b037c104801c810f0c04733832d05160e8c00c406f85a2119c18f8a7f0e7901b62ea853d00560c04145832d0fee103c1c8838f0d9e194c1af810d0b163734098406994d614f4181844901323762031c3031fee393a01fcff1202500b603783ff006e0c0c3048013005a17b4287803f087601a44a2806302d2175c1de83b711220acc76290130556374c0de869511d6089446f4063806e10ec26a403f805a17b41ff850f0c12004c036803f1c0203fc42181690bae0edc2c2893b06fe255201fc0130a1e01b401b83030c12018c0438eb9007d021e66f8cdd01f22532031c01302d201b201fc103027d00b6016847b007d00b601b806f098600b4009808700c602a47354063802600dc0378609010e018c735408789aa112473540698b423804385403f801200dc037803f02d201a421d84d5076e3b140434069802633dc0b98cbe807f00dc181860900263ae403784c3005a01a40458eab0876135404e803f01ee066421489e91ead02762eb84bb0012130c016856f1eae044c8098bf3071627fc06b8b948117182400984c3005a33dc0bb801109b901a6004860900d23aac21d84bd09aa31d40318087a0260772034c3ff19ee01a46bc406f87fe022c009806f006e0c0c3048eb9082210ec04384d4811700dc009806f0606182475c83ff013a1044043c2870c1208cc6d581c703f901b6304806d128a09dc700904f03b22d0c0cd4077a08e0c5a036c945210223da01bc077000600dc0368087002601bc7d140878c1229ac008807700da004c045406d80da) (ReplayFast.packedGroup 6 0x2edc04b8fdd080e33d416f8d8e806329ac04e8017006e00fc0f181750a26428c29e830116c6262c1858fb107f61bdc54a817b0dc22d6404b8001008a0e4c0748f2b00622daa01fca6b013a05e405e8175061e280450290b31f6232da01bc09d063e0e342058e35006e00fc01580271362078c0ba840b16d615e420380970ff621041f189a701e210a201fc51302f2004c82d803b861e067c80e4037813a00dc01380bd02ea023c66040178026005c5d4803b02562af201dc0131aee38cc28b8d7f067e00ec33e8e6317fe011a01dc30f12ce0494718403782f2137200bc0370a26005a01bc175195d00c61a48ff306b20e0a013c53d00560e34205831f1c6a027475b829303d617cc2e08fe906c220ec1af858b015a2192002ca35000a009c0188037171600ec27880dd157900ee66a8173191d00de01d8d30806300c451a8005004e0b6c01b803f09e63dbc37a8e63008e02ec08d8b8d080e15e412b8b49003624742058103170a23cc2f68231126613e45b6403f94d600dc01f804300ba03b402380118176046c008405d811a1372021c037060a00242058043063a03b402380bb000241d471086cd1f29010e64180ef00c100fe0b880f8806f03dc01b8fff0de63684806814912ce05fc8028888806f1424044403194d628d40028027006219645c5830f14a611ec535803b1a620c1401b810f0e823fd412885d103023e6c69a4037806e34d4207839d01a239aa01dc175191d00c60138031007600fc5a4912316da05cc5ad403f821e00dc5c6840f073a03441094037892e00da01dc03b007e00dc06785d1081e0e747fa80d11bd500fe2788deb02be25847fa81f10cba365a01dc10f02e2125c01b8c91060a17442078a8917960294644403181ee00c401d83f3157900ee23d803b012e400c646403b861a1424043830d190205ec37986f7142a28447d3403182e205e464640279706347c0138d1b01de321a013cd1f04f211ec51e8a411706127461d8283008e131c07a80ae80470c042ee80d1093100862e8840f00c50036015815d0345001651a8005001a0084011800900b9008e0418021801200840218009004601041178c9a8047002401181171932060c60c4023801208bc64d8fe503b900860048f3102ea3272006c0091a8a2e3c64a817102ea03bc6238d431a8200ac224815f060605cc7fa874119d6336c2e98027097643e2002c005146a29ac03e8021004600344d28bbd16d205c40348b56801b003418e8031011613c43524031976e00c45b38f6f0dea05c47318b55008e03f482b400d871a0c741689121166a00345b3817116a9008e5d58ba9061a2d840118131174e0c9437b825902e61b84762844916e60cf47f581131759008e181822904b1008651a800500fa0c74535803b071a0084032803f0116008a047c09717d9022e1c6840b1c6a01a2011cd8d1986025c61f81730046022c4b6403f814200fa032c2d122422cd4006803fa0c6330a010c38d063a008401f838d081638d4034822f011a32f201fc117021613c404b8c3f0a1a0192010c2d1166a003411791211846025c7ee840701460084833403b80fa29ac01f803b1afa112465980971fba101c0b98d811fd633b201dc105007602362868e32807704d401d403f807e132c62f403f80fa00fc08b8caf0306307201fc31d05a243d44c1843b00160b241b0803f09a901f6535807d2146431464086f51cc6011c18e8e7701fa000203eca6b00fa02ac890830f081602340bd8175197e31fc2898086811b0e3418e840b1c6a14f40158509005e0c3c80e900d1eea30fc1438281051a37e40a4817f011e3c2c0a18159011902ae79890c0810f0a1c80e407d9e6205d4659400d8602260c809800d1eae0a72007c0e10e29001651a8005001e01f4041c009010305d45ae407d801200647988d4a80330fec55e400f8012003c00c805d972601045a5817116b900660078019001235240208c4902e2325a00cc009001e0fec00c80439aa6010477e8c4c8033003c00c850f00fa0104286800900ba3f94021407d801204a46aa405d80120772021c1171931006606089eb064d003e0048d3f00122e3c6a28fb10de6368475e8c94800b28d4535800f14d6006402e800502ea2d8a002d0c519021bd473180470dee1b8433386fb087e1bcc0ba81791cee0a1c0608b452112025c0008005008603a4890814907f6142425a819b02fe39e418b898107aa444c5dd405d94d6006402e8f3102ea32ea02ec0c11e62040414380d100b70fec02d4021881e021a00cc01700421424082817918bd005e719807c801f005c00780190105008e28681668033013c06080190046017420383fb1b11017614380d100b70c8c37986f71b42199c4b381090271006602783010baa0a241be805b00320cb202dc0c100ba020402d404f81561a8c179804f01a23842041c0831afa143c09e8d7e80b7016c191413d9ae22ea4094c05b1f61020e0838131018204a4191805b0022020a094c3f31c560a1c2e986530c9e162c1374083826200bc37b805b0cce3bb40418db51af1008e5de850f177d003e00b800f06020304011896d027a11ec114813f07e63f3c3378da1127200bc0948137009a0a4c7af80cd151203541a585e10b3e3e3a094cfcf07e600bc09480cd026f19c409b413f864605dc37986f716aa277c4ed8fa6827b))) (q (q (ReplayFast.packedGroup 6 0x1460d4033800a313a018c00518ad00a60028ba0804f00145cd4021800a2d3200fc0051731006e0028aa0802f00145cf4015800a2e8a007c033141d00363e083e6800b003c00a80050036005c03a800d0bba06bc278801e801b01244c6830f1ffa003458f401b800a0054007801b002e01d406885dd09e2046c00fc0c100923cf47b78323164e0ffc598401b800a005c00a800500363b3c58f401b803e263c024400f802a0014010800f004e006c8438028803703341c9801313c6030400d8091159e2a745788af319f612dc0c2850f00ed006e00980c5003500a60258b24804f003c00a8005004e2ac4048841f06160e2c0098af1159e12dc3788685153a061477c4027802a0014062802700e9003e010838d081600c401480cd01c2003c4de900900be20dc67f83ed07d60bcc0e740318042102c1c68015000a107c009830515e201247888ec6805300540028075175e009e009801b82e6006c56f4021804201d40024021800a0054009906d1c16006c1a3401f9572000400dc0b50091005600a8005003601d400980c1009211ec05c9071012a0c9437a8e63151a17748438fcf0121006e00a800500ea012400d88b3060a004c1c6840b1e221bd47b7807f1781006e024830f08f601d4459830500260e34150840b09e23c4437a8f6f064a026c05b897e80330d1404b90bc802b001400a8017802601d200ac005002a3b3c8388baa802b00146798048801b14347d9400b86021bfc39e82d1001600542ba82ad134e01ba004c0d120e900160048005146a2be4006801302750036006813b153e2c0457e850d061a2b4425b818502e62b8c1dc80d102362c0c1ff8076801b04ec5688171157e05cc8918ae2801328d4002800d002e006c00c804100122b4c0b88ac080370024090401980122c2200bc009160d00360028a3514d6003400b80130035005e00b830f013a004c1808021005614f400c801f12ee2c9456e83fb1d6a05cc05d800112da01141c9900902220a1c03680db1e5605bc0ed89b1004d007e04e8021005614f400c801f060242dc37a81751d36398c4b1828701a201b402389b1000201141c990090222036c795816f03b6009e1a4814f040203ac7af401f80262b6c0ba8b2a80330274010831f00260c043998027003e034c0078baf0052006406f804680532cac0bd8aec8043004c85890f28033144c36b400d94d628d400280170032006c180895b004200ac29e8449013200347788f4d0372136c09985c51ba9008600d8029154e2aac286895b153200c455283fb1f5a008437d8aad0dd215e42f681770c6a18c454e82770b5a034401180a91e4a093c66f8119005b000444a4029a242128200dd0a5155100665358005146a005c00d801912f62cb456f817102e62b3478c8af0803300a4180802d003200dc286804f1c3900de01b853d089202640d38fa90dea1bec731843f008e031401c803b21d23d342598963024625f201dcacf15e612dc091403992e23d340484037861e00dc1fd8a950176000420a82870bba093c08c8f24806f2b640b88ac68033440c5928add00323eb425b818507261bec0b9843f12da0c5c1968b2e805b00a418e802d011600c62788414805b440c8798add1f521bd40b98e6312da425c07e8ab680530b44890802d21e5006e5358005146a005c535802900a6144c187817502f2258c55d903b0dea398c74d909701a22abc1c9900901d2044400d8ae102de101c2bc80d9029d00a689090b080332cb455b8b2515ba440c06b818500a1005e00b801300f62c7200bcaa300f62c7458f896f15ae12dc0c2817302e22ba4562810708922c6c7f5850d1f522c8400b86fb01f610fc18b8b18802f038c55a4005800a005c0048013003237846844019800a005c00980f7146a001400b8031002629ac0148037007200646924039802634ac187840b11120a1c80e85171a66175475b4037800a004c00b8a4f149629ac23d8c8d006e34cc20781150252349201bc30f007500a6014817503c6322a014c30f005224940ba828701a2016c64440298816045470d80291b421bcc0ba9095192100a63468467071a102c18f8e350e6600a418789671c6205fc06a8e3b007239c426083610b0100c6643801302ea347200bca35000a005c0048013006200dc01f800900260c3c02180971fba261c1fd840701aa35243628d54808705d400481e3193100de51a8005002e00240098037007f02045c94037800a28d400b80310012004c01b803f0032352201fc0130012299c532830f08f629ac20581151aaa00fc01dcf9b02e2060201bc00902f605d401b816b18e500de0048013186500c600480130d26350a00bca6b013a004c00b8301006200dc01d804313422ec47d886f50dee398c370804721b62d5429e8b6702e625b40369059177e025c0008383070a0e4c1ac833d1fe63caa021c013013a00dc01d8043002601740b9896d00da00646c485171c6501760098cb9025200fa021c013008605c400c8c648087004c65c8129198a0974611403b976e04b455e403786020274009803700762d9c0b88b55003e081a01dc301002600ec013801f12da05cc01f401f8a7a0e3418f840b1c6a0c0406890751c420d244d385c91896392c1af801f089500fe0478cc480770c3c20580130076145c01f817101460b7c636403f998a025c03386c4806f) (ReplayFast.packedGroup 6 0xe001800900020014047808d012e29d405e8069006205dc0608fe50046035c345866904c1000e000800901b200240014005800a0026009800b001201e40514009801603140048321003a102c0078011016d002e031802f026e00241cc832101c238dc005801d02f200cc02b802581c229ac025400b80c60074004802f06420e342058e35001e04da004c037001602ac012800900160ed404e801c801300dc00580ab0012009650980ae801300dc005801d001239940514009863e02e40558319076a0314180802b016a054401d8fc1008a0e4c0668025001203541d79009079212fc059803d18963c5c01c402b863200ac0528080805714f4180831f076a03140228393019a00240158f2b097e00d404b833900ce01aa01bc00b016d00d629e81ed0a7d003e4ae80248017003c0058e650135003e511800b80b2007401a806314d6002c007807100a5003e535800b1426003a01ac01d00c600bc09b803514d600dc038800e806f00dc0ba8088806f0c7c01280cd07260114180831f0e4e0ebc259894d0b5a01340178e6902ea199406d80610e423f0c28884cc806b00bc09b80e900ad009618080451ebe002425f8034803b01d400e4011805e04da004c04507260a72002c00120e20232001c00102ea0172000c0090636000c002809b00020a541a0807b018e12dc78e400180020262004d07100110016004800520e2010a002c009000a00940018a6b068a0044705402580ea000400ec09502ea00da001c00900060004004801d05b600fc1a0839f06360d3c7328025018e032c437402580fe01ec25b8024807f0004004801d06820a9436d8e3d0182032402340098002002201cc3bb007100ae29b802a807b0e6c7f94039877a0aca01ac34b17a100ae2978154803b002403a907100f6010c006c4f10039002604c831b007206140364001800a00ac0008009001a260c0288041005e3b4c027400d801a00d4017831b0686031c04b8a231dbe368c63c866f0ce606746d086670d123af46ca803d017e01cc02d81870312077c02a403580c602da006c00d02ea02bc89080a2801b01bc8908076801329ac0028009001a3994762839f014e0cf4224831b00fa01ec25b80c7006a3fac058803f0af2142c201806500fe03ec065841110fd01961c483a90e0a205435c403580f600760b980c0801b003418d80971c46061403b808900d100360698069008500260008a6b000a002403c8e6500c5002618d8035001201640bd80c100c605d404b80d10112019405285cd010e03541c9801d201205bc0a74009801e016426f805708160e3418e8e35060200ac143832d01a2002471083490b92003409383651bb605bc0729044801f05d4037400194d6001401584df056a003c221815f00020c0c0498960800300040428a2f016d0216517806280030c6c0008035816e02b40c28038800300d4000806300e3025c4d7817500c9018e0ba807a8003000402cc17500ed0006221802b06023f6c1a4840b02be0c6c02b80d11d5e04bc76c8e2100b204340008c4b01ce368a02bc17b0181003e15a80052192001400780b9009b05d4031400f856a0b64015831b20461b8c373870f0d0a015c0078071016e02ac50f835b06220e1c1fa84e907b5003e026800f016d013681186e70d0a1b9421f845d006a0c6c25a8505062613b404280a107b20132042c50508ba0ad416c84df2222445202bc2b505b200ac02b807100f3399405b407188ba0ad426f8505107e24a202bd0230dce19b401a807100ae141473480b680e339a4021405788ba0ad416c802b09be0c0488a840b055a108480880dd1232037c1ba80851225001e74c87050e12001c703404b8732027c72040078d12001c0394039812e388a016c303023d0016002803300723994016403982e201da019c0331cca00e201dc0b9015628640404005800a00ec025802f02e23a1c036404b807600b60b8807a800b00b40258fe50009012e07580db016900de056804b00d900b601b80ed01de00dc535802d005e3fe40b88db5012e19943438177018201b4011c0d1050e177412981ad049e0464000807900e20cf402b80cf004500b626f802d05b605dc06080d10bba0a1c27880a909f2094c04d803f15ce403a016c0d309be038c06885dd050e008c27880a909f2094c1278cdf013600fc08c85ed0af200b2077c0eb006d03b60b8806281d705c40bc80ac806f0c6c01c8097006e388a071c1770181037e22e80dd12320e044184037830a00da01dc03b20e200e2054c5dd060a0a2479b80a90239037673a8f692045003600683e8800b001463e40db800a415206cc0051ad5035e0028d6681a700144b540cf800a26ea062c00514e103060028492817b001453b40bb800a265205cc0051ac902de0028b12816b001462a40af800a34ea056c005194d02ae0028d60814700146ad40a1800a355a04dc005161d02660028af6812b00146894091800a2e02047c0051a2902360028b14811700146ae4089800a27ea043c0051799020e0028b3a810300145fc407f800a2aca03ec005162101ee0028ad480ef0014650406f800a324a036c005190901960028ca280c700146524061800a32aa02fc00516bd01760028ca880b700144fc4053800a34e2028c0051609013e0028d3680870014586403f800a2c5a01dc005187100e60028ac2806f)) (q (ReplayFast.packedGroup 3 0xc07f8f5e8013002400c4007800e0042002c00d0003002c1cf800100260012006c017000e0044006800a800b05d4008400180020012010c0010175007e0008090803b0004041401b8002009a00cc0010041005e000801e802b000400d40118002005a007c0010029002e000805e801300040044007800205d402f40058036025c005801f018e0d0c00280bb00523a24041800900420094013800700bd00260b8805e800b0024002400b818205cc02f4009803e0d3c06380910682006c0248097003211ec00182db10de032c07984750181001600f80830186394c048400385b620aa000c0090002000c0458e650119) (ReplayFast.packedGroup 2 0x14005800f00060cf400d8015012e0ff4000801f00921c047374001800e000400b802100d20022005c003067a000400b8007060a29ac01085d1081e2a2400e800b1f4a007c0b98349005a0302001c009002a025c0008017000e0c14762801f068a01247d2847b003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24378 : (runProg 6 (evenMask 217) (s24378,get4 s24378 0) p24378).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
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
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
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
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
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
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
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
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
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
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h10 h22 h24 h36 h38 h44 h72 h74 h80 h85 h88 h108 h120
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u10 (R u6 (R u1 Z40 1) 6) 10)
  have u70 := (R u6 Z247 6)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s24378 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4672,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1446,(R Z6433 u85 85),Z1446,Z1446⟩,⟨(R u44 Z2446 44),Z7386,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3259⟩,⟨⟨(R u91 Z541 91),Z5176,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z6663,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨Z2651,(R Z7587 u85 85),Z2651,Z2651⟩,Z3386⟩,⟨⟨(R u80 Z822 80),(R Z5748 u120 120),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u101 Z1936 101),(R Z6846 u68 68),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2856 u120 120),(R Z7733 u104 104),(R Z2856 u120 120),(R Z2856 u120 120)⟩,Z3726⟩,⟨⟨Z1160,(R Z6113 u71 71),Z1160,Z1160⟩,⟨(R u44 Z2242 44),(R (R Z7129 u71 71) u104 104),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3093,Z7842,Z3093,Z3093⟩,Z4272⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4728,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1504,Z6509,Z1504,Z1504⟩,⟨Z2541,(R Z7497 u85 85),Z2541,Z2541⟩,Z3277⟩,⟨⟨Z621,(R Z5375 u36 36),Z621,Z621⟩,⟨Z1712,(R (R (R Z6740 u68 68) u71 71) u104 104),Z1712,Z1712⟩,⟨Z2687,(R (R Z7606 u85 85) u104 104),Z2687,Z2687⟩,Z3510⟩,⟨⟨Z918,(R Z5773 u36 36),Z918,Z918⟩,⟨(R u101 Z1998 101),(R Z6873 u68 68),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2923 57),Z7758,(R u57 Z2923 57),(R u57 Z2923 57)⟩,Z3811⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),(R Z6160 u71 71),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2341,(R (R Z7150 u71 71) u104 104),Z2341,Z2341⟩,(R u121 Z3142 121),Z4460⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z5039,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨Z1533,Z6547,Z1533,Z1533⟩,⟨Z2582,Z7528,Z2582,Z2582⟩,Z3300⟩,⟨⟨(R u6 Z679 6),Z5587,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1799,(R Z6797 u68 68),Z1799,Z1799⟩,⟨(R u101 Z2740 101),(R Z7629 u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3586⟩,⟨⟨(R u91 Z971 91),(R Z5847 u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u44 Z2128 44),(R Z7065 u71 71),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u57 Z2947 57),Z7783,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3866⟩,⟨⟨(R u27 Z1377 27),(R Z6350 u85 85),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2376,(R Z7172 u71 71),Z2376,Z2376⟩,Z3187,Z4536⟩⟩,⟨⟨⟨(R Z455 u74 74),(R Z5128 u36 36),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u27 Z1570 27),Z6584,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2616,Z7556,Z2616,Z2616⟩,Z3341⟩,⟨⟨(R u80 Z754 80),(R Z5659 u120 120),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u37 Z1885 37),(R (R Z6817 u68 68) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2811,(R Z7706 u104 104),Z2811,Z2811⟩,Z3645⟩,⟨⟨Z1030,(R (R Z5978 u68 68) u85 85),Z1030,Z1030⟩,⟨Z2207,(R (R Z7101 u71 71) u85 85),Z2207,Z2207⟩,⟨(R u121 Z2980 121),(R Z7809 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z4096⟩,⟨⟨(R u27 Z1398 27),Z6393,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2414,Z7350,Z2414,Z2414⟩,Z3206,(R Z4580 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4688,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨Z1476,(R Z6441 u85 85),Z1476,Z1476⟩,⟨Z2464,Z7390,Z2464,Z2464⟩,Z3264⟩,⟨⟨(R u91 Z557 91),(R Z5183 u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u88 Z1647 88),Z6681,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2658,(R Z7592 u85 85),Z2658,Z2658⟩,Z3415⟩,⟨⟨Z852,Z5752,Z852,Z852⟩,⟨(R u37 Z1959 37),(R Z6853 u68 68),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2862,Z7738,Z2862,Z2862⟩,Z3745⟩,⟨⟨Z1168,(R (R Z6118 u71 71) u85 85),Z1168,Z1168⟩,⟨(R u37 Z2285 37),(R Z7134 u71 71),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3101 u108 108),Z7847,(R Z3101 u108 108),(R Z3101 u108 108)⟩,Z4292⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5002 u36 36),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1509 22),Z6518,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2560,Z7512,Z2560,Z2560⟩,Z3281⟩,⟨⟨(R Z643 u5 5),(R Z5379 u36 36),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1752,(R (R Z6745 u68 68) u71 71),Z1752,Z1752⟩,⟨(R Z2695 u120 120),(R (R Z7610 u85 85) u104 104),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3536⟩,⟨⟨Z929,(R (R Z5779 u36 36) u120 120),Z929,Z929⟩,⟨(R (R Z2036 u8 8) u36 36),(R Z6877 u68 68),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨(R u121 Z2932 121),Z7762,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3826⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R Z6168 u71 71),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2351 u38 38),(R Z7160 u71 71),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u121 Z3150 121),(R Z4476 u36 36)⟩⟩,⟨⟨⟨Z317,(R Z5078 u36 36),Z317,Z317⟩,⟨(R Z1547 u86 86),Z6556,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2586,Z7534,Z2586,Z2586⟩,Z3309⟩,⟨⟨(R u6 Z691 6),(R Z5604 u120 120),(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1813,(R Z6802 u68 68),Z1813,Z1813⟩,⟨(R u22 Z2768 22),Z7688,(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3615⟩,⟨⟨Z989,Z5851,Z989,Z989⟩,⟨Z2148,(R Z7085 u71 71),Z2148,Z2148⟩,⟨(R u57 Z2951 57),Z7788,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z3879⟩,⟨⟨(R u91 Z1381 91),Z6362,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2380,(R Z7321 u85 85),Z2380,Z2380⟩,Z3194,Z4544⟩⟩,⟨⟨⟨(R u10 Z471 10),Z5141,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u91 Z1586 91),Z6600,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2627,Z7561,Z2627,Z2627⟩,Z3355⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z5703 u120 120),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u101 Z1891 101),(R Z6833 u68 68),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2821,Z7719,Z2821,Z2821⟩,Z3661⟩,⟨⟨(R u22 Z1044 22),(R (R Z5998 u68 68) u104 104),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R Z2219 u108 108),(R (R Z7105 u71 71) u85 85),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7814 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,Z4140⟩,⟨⟨(R u27 Z1402 27),(R Z6405 u85 85),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2430,(R Z7354 u104 104),Z2430,Z2430⟩,Z3210,Z4596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1495 u85 85),Z6493,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7396,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3269⟩,⟨⟨(R u10 Z567 10),(R Z5189 u120 120),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u80 Z1651 80),Z6696,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2668 u36 36),(R Z7596 u85 85),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3445⟩,⟨⟨(R u22 Z884 22),(R Z5761 u36 36),(R u22 Z884 22),(R u22 Z884 22)⟩,⟨(R u37 Z1969 37),(R (R Z6859 u68 68) u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2870,(R Z7744 u104 104),Z2870,Z2870⟩,Z3756⟩,⟨⟨(R (R Z1200 u71 71) u85 85),(R (R Z6137 u71 71) u104 104),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u101 Z2310 101),(R Z7140 u71 71),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3106 57),Z7852,(R u57 Z3106 57),(R u57 Z3106 57)⟩,Z4308⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5016 u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1514 22),Z6526,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2571,Z7518,Z2571,Z2571⟩,Z3285⟩,⟨⟨Z665,Z5405,Z665,Z665⟩,⟨Z1762,(R Z6768 u68 68),Z1762,Z1762⟩,⟨(R Z2699 u120 120),(R Z7620 u85 85),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3563⟩,⟨⟨Z933,(R (R Z5785 u36 36) u120 120),Z933,Z933⟩,⟨(R u121 Z2093 121),(R Z6883 u68 68),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2937 121),Z7766,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3835⟩,⟨⟨Z1329,Z6250,Z1329,Z1329⟩,⟨Z2358,(R Z7164 u71 71),Z2358,Z2358⟩,Z3172,Z4512⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z5085,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1551 u86 86),Z6561,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2590,(R Z7541 u104 104),Z2590,Z2590⟩,(R Z3315 u120 120)⟩,⟨⟨(R u80 Z713 80),(R Z5612 u36 36),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1847,(R (R Z6808 u68 68) u85 85),Z1847,Z1847⟩,⟨Z2796,Z7693,Z2796,Z2796⟩,Z3632⟩,⟨⟨Z1005,(R Z5863 u120 120),Z1005,Z1005⟩,⟨(R (R Z2166 u74 74) u108 108),(R Z7090 u71 71),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u57 Z2955 57),Z7793,(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z3883⟩,⟨⟨(R u91 Z1385 91),Z6378,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2389,(R Z7327 u85 85),Z2389,Z2389⟩,Z3198,(R Z4560 u36 36)⟩⟩,⟨⟨⟨(R u10 (R Z480 u2 2) 10),(R Z5149 u36 36),(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨(R u91 Z1596 91),(R Z6620 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2641,(R Z7578 u85 85),Z2641,Z2641⟩,Z3373⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R (R Z5713 u36 36) u120 120),(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u101 Z1895 101),(R Z6837 u68 68),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2830,Z7724,Z2830,Z2830⟩,Z3670⟩,⟨⟨(R u22 (R u6 Z1101 6) 22),(R Z6012 u68 68),(R u22 (R u6 Z1101 6) 22),(R u22 (R u6 Z1101 6) 22)⟩,⟨(R u44 Z2226 44),(R (R Z7120 u71 71) u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7834,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,Z4164⟩,⟨⟨(R u91 Z1421 91),(R Z6410 u85 85),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2434,Z7360,Z2434,Z2434⟩,Z3239,Z4620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4716 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1500,Z6498,Z1500,Z1500⟩,⟨(R u121 Z2516 121),(R Z7492 u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3273⟩,⟨⟨(R u44 Z585 44),(R (R Z5273 u36 36) u120 120),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6734 u68 68) u71 71),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2677,(R Z7601 u85 85),Z2677,Z2677⟩,Z3465⟩,⟨⟨(R u22 Z896 22),(R Z5769 u36 36),(R u22 Z896 22),(R u22 Z896 22)⟩,⟨(R u37 Z1973 37),(R Z6869 u68 68),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2880,Z7754,Z2880,Z2880⟩,Z3780⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),(R Z6146 u71 71),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u101 Z2317 101),(R (R Z7146 u71 71) u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3132 121),Z4424⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5022,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1518 22),Z6536,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2578,(R Z7523 u104 104),Z2578,Z2578⟩,Z3293⟩,⟨⟨Z670,(R Z5532 u36 36),Z670,Z670⟩,⟨(R Z1787 u36 36),(R Z6777 u68 68),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u101 Z2729 101),(R Z7624 u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3574⟩,⟨⟨(R u27 Z941 27),Z5799,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u121 Z2106 121),(R Z7058 u71 71),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2941 121),(R Z7771 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3860⟩,⟨⟨(R Z1356 u74 74),(R Z6262 u104 104),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2368,(R Z7168 u71 71),Z2368,Z2368⟩,Z3180,Z4524⟩⟩,⟨⟨⟨(R u10 (R u1 Z415 1) 10),Z5120,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u27 Z1558 27),Z6568,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2594,Z7552,Z2594,Z2594⟩,Z3321⟩,⟨⟨Z742,Z5636,Z742,Z742⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R Z6813 u68 68) u85 85),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨(R (R Z2803 u86 86) u120 120),(R Z7697 u104 104),(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩,Z3639⟩,⟨⟨Z1019,Z5872,Z1019,Z1019⟩,⟨Z2170,(R (R Z7096 u71 71) u85 85),Z2170,Z2170⟩,⟨(R u121 Z2976 121),(R Z7804 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4080⟩,⟨⟨(R u91 Z1390 91),Z6386,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2398,Z7344,Z2398,Z2398⟩,Z3202,(R Z4572 u36 36)⟩⟩,⟨⟨⟨(R u10 (R Z485 u2 2) 10),(R Z5155 u36 36),(R u10 (R Z485 u2 2) 10),(R u10 (R Z485 u2 2) 10)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6658,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2646,(R Z7583 u85 85),Z2646,Z2646⟩,Z3380⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5735,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u101 Z1899 101),(R Z6842 u68 68),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2852,Z7729,Z2852,Z2852⟩,Z3692⟩,⟨⟨(R u22 (R u6 Z1114 6) 22),(R Z6021 u68 68),(R u22 (R u6 Z1114 6) 22),(R u22 (R u6 Z1114 6) 22)⟩,⟨(R u44 Z2233 44),(R Z7125 u71 71),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u44 Z3069 44),Z7838,(R u44 Z3069 44),(R u44 Z3069 44)⟩,Z4188⟩,⟨⟨(R u91 Z1427 91),(R (R Z6419 u85 85) u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2438,(R Z7374 u104 104),Z2438,Z2438⟩,Z3251,(R Z4660 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4676,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1447,(R Z6434 u85 85),Z1447,Z1447⟩,⟨(R u44 Z2447 44),Z7387,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3260⟩,⟨⟨(R u91 Z546 91),Z5177,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u80 Z1642 80),Z6665,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2652,(R Z7588 u85 85),Z2652,Z2652⟩,Z3388⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z5749 u120 120),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u101 Z1937 101),(R Z6847 u68 68),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2857 u120 120),Z7735,(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z3727⟩,⟨⟨Z1162,(R Z6114 u71 71),Z1162,Z1162⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z7131 u71 71),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨Z3096,Z7843,Z3096,Z3096⟩,(R Z4274 u36 36)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4732,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1505 22),Z6510,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2553,(R Z7498 u85 85),Z2553,Z2553⟩,Z3278⟩,⟨⟨(R Z639 u5 5),(R Z5376 u36 36),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6742 u68 68) u71 71),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2688,(R (R Z7607 u85 85) u104 104),Z2688,Z2688⟩,Z3521⟩,⟨⟨Z923,(R Z5774 u36 36),Z923,Z923⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6874 u68 68),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2929 57),Z7759,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3816⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),(R Z6161 u71 71),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2345,(R (R Z7151 u71 71) u104 104),Z2345,Z2345⟩,(R u121 Z3143 121),Z4464⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),(R Z5053 u120 120),(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨Z1536,Z6548,Z1536,Z1536⟩,⟨Z2583,Z7529,Z2583,Z2583⟩,Z3302⟩,⟨⟨(R u6 Z680 6),(R Z5594 u120 120),(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1808,(R (R Z6798 u68 68) u104 104),Z1808,Z1808⟩,⟨Z2753,(R Z7630 u85 85),Z2753,Z2753⟩,Z3593⟩,⟨⟨(R u91 Z977 91),(R Z5848 u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u44 (R u10 Z2130 10) 44),(R Z7066 u71 71),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u57 Z2948 57),Z7784,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3868⟩,⟨⟨(R u91 Z1378 91),(R Z6352 u85 85),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2377,Z7309,Z2377,Z2377⟩,Z3188,(R Z4538 u120 120)⟩⟩,⟨⟨⟨(R u10 Z460 10),(R Z5134 u120 120),(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R u27 Z1571 27),Z6588,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2621,Z7557,Z2621,Z2621⟩,Z3351⟩,⟨⟨(R u80 Z757 80),Z5661,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z6829 u68 68),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2813,(R Z7709 u104 104),Z2813,Z2813⟩,Z3647⟩,⟨⟨(R u88 Z1033 88),(R (R Z5980 u68 68) u85 85),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z2211,(R (R Z7102 u71 71) u85 85),Z2211,Z2211⟩,⟨(R u121 Z2981 121),(R Z7811 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R Z4108 u120 120)⟩,⟨⟨(R u27 Z1399 27),Z6394,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2416,Z7351,Z2416,Z2416⟩,Z3207,(R Z4584 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4696 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1483,(R Z6442 u85 85),Z1483,Z1483⟩,⟨(R u80 Z2465 80),Z7392,(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3265⟩,⟨⟨(R u91 Z558 91),Z5184,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u80 Z1648 80),Z6689,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2660,(R Z7593 u85 85),Z2660,Z2660⟩,Z3417⟩,⟨⟨(R u65 Z859 65),(R Z5754 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1960 37),(R Z6855 u68 68),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2864,Z7740,Z2864,Z2864⟩,Z3746⟩,⟨⟨(R Z1170 u24 24),(R (R Z6120 u71 71) u85 85),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u37 Z2291 37),(R Z7135 u71 71),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3102 u108 108),Z7848,(R Z3102 u108 108),(R Z3102 u108 108)⟩,Z4296⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5012 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1510,Z6521,Z1510,Z1510⟩,⟨Z2563,Z7513,Z2563,Z2563⟩,Z3282⟩,⟨⟨(R Z644 u5 5),Z5402,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1759,(R (R Z6746 u68 68) u71 71),Z1759,Z1759⟩,⟨(R Z2696 u120 120),(R (R Z7611 u85 85) u104 104),(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3539⟩,⟨⟨(R Z930 u86 86),(R Z5780 u36 36),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z6878 u68 68),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2933 121),Z7763,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3829⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R Z6241 u85 85),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2353 u38 38),(R Z7161 u71 71),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3155,Z4480⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z5082,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1548 u86 86),Z6557,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2587,Z7536,Z2587,Z2587⟩,(R Z3311 u120 120)⟩,⟨⟨(R u80 Z700 80),Z5606,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1814,(R Z6803 u68 68),Z1814,Z1814⟩,⟨(R u22 Z2771 22),(R Z7689 u104 104),(R u22 Z2771 22),(R u22 Z2771 22)⟩,Z3616⟩,⟨⟨Z999,(R Z5853 u120 120),Z999,Z999⟩,⟨Z2160,(R Z7086 u71 71),Z2160,Z2160⟩,⟨(R u57 Z2952 57),Z7789,(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3880⟩,⟨⟨(R u91 Z1382 91),Z6364,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2381,(R Z7322 u85 85),Z2381,Z2381⟩,Z3195,Z4548⟩⟩,⟨⟨⟨(R u10 Z472 10),(R Z5144 u120 120),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u91 Z1590 91),(R Z6606 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2630,Z7564,Z2630,Z2630⟩,Z3357⟩,⟨⟨(R u80 Z810 80),(R Z5704 u120 120),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u101 Z1892 101),(R Z6834 u68 68),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2824,Z7720,Z2824,Z2824⟩,Z3663⟩,⟨⟨(R u22 Z1046 22),(R (R Z6000 u68 68) u104 104),(R u22 Z1046 22),(R u22 Z1046 22)⟩,⟨(R Z2220 u108 108),(R (R Z7106 u71 71) u85 85),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7815 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,Z4148⟩,⟨⟨(R u27 Z1403 27),(R Z6406 u85 85),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2431,Z7356,Z2431,Z2431⟩,Z3211,(R Z4608 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4710 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1496,Z6494,Z1496,Z1496⟩,⟨(R u57 Z2490 57),Z7397,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3270⟩,⟨⟨(R u44 Z574 44),Z5190,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u88 (R u80 Z1652 80) 88),Z6700,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R Z2672 u36 36),(R (R Z7597 u85 85) u104 104),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3446⟩,⟨⟨(R u22 Z888 22),(R Z5763 u36 36),(R u22 Z888 22),(R u22 Z888 22)⟩,⟨(R u37 Z1970 37),(R (R Z6860 u68 68) u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2871,(R Z7745 u104 104),Z2871,Z2871⟩,Z3763⟩,⟨⟨(R u88 Z1232 88),(R (R Z6138 u71 71) u104 104),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u101 Z2311 101),(R Z7142 u71 71),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 Z3110 57),(R Z4384 u36 36)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5017 u36 36) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1515 22),Z6529,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2573,Z7519,Z2573,Z2573⟩,Z3288⟩,⟨⟨Z666,(R Z5408 u120 120),Z666,Z666⟩,⟨Z1763,(R (R Z6771 u68 68) u104 104),Z1763,Z1763⟩,⟨Z2700,(R Z7621 u85 85),Z2700,Z2700⟩,Z3564⟩,⟨⟨(R Z934 u86 86),(R Z5787 u36 36),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u121 Z2096 121),(R Z7054 u71 71),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2938 121),Z7767,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3854⟩,⟨⟨Z1344,Z6251,Z1344,Z1344⟩,⟨Z2361,(R Z7165 u71 71),Z2361,Z2361⟩,Z3173,(R Z4514 u36 36)⟩⟩,⟨⟨⟨Z406,Z5115,Z406,Z406⟩,⟨(R Z1552 u86 86),Z6563,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2591,(R Z7542 u104 104),Z2591,Z2591⟩,(R Z3316 u120 120)⟩,⟨⟨(R (R Z722 u70 70) u74 74),(R (R Z5613 u36 36) u120 120),(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z6809 u68 68) u85 85),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R Z2800 u120 120),Z7694,(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3633⟩,⟨⟨Z1009,(R Z5869 u120 120),Z1009,Z1009⟩,⟨(R (R Z2167 u74 74) u108 108),(R Z7091 u71 71),(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,⟨(R u121 Z2973 121),Z7794,(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z3884⟩,⟨⟨(R u91 Z1387 91),Z6380,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2392,(R Z7330 u85 85),Z2392,Z2392⟩,Z3199,(R Z4564 u36 36)⟩⟩,⟨⟨⟨(R u10 (R Z481 u2 2) 10),(R Z5150 u36 36),(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨(R u91 Z1597 91),(R Z6621 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2642,(R Z7579 u85 85),Z2642,Z2642⟩,Z3375⟩,⟨⟨(R u80 Z815 80),(R Z5714 u36 36),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u101 Z1896 101),(R Z6838 u68 68),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2847,Z7726,Z2847,Z2847⟩,Z3689⟩,⟨⟨(R u22 (R u6 Z1103 6) 22),(R Z6016 u68 68),(R u22 (R u6 Z1103 6) 22),(R u22 (R u6 Z1103 6) 22)⟩,⟨(R u44 Z2227 44),(R Z7122 u71 71),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7835,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,(R Z4176 u120 120)⟩,⟨⟨(R u91 Z1422 91),(R Z6412 u85 85),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2435,Z7368,Z2435,Z2435⟩,Z3245,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4720 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1501,Z6500,Z1501,Z1501⟩,⟨(R u121 Z2525 121),(R (R Z7493 u85 85) u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3274⟩,⟨⟨(R (R (R Z615 u68 68) u74 74) u108 108),(R Z5342 u36 36),(R (R (R Z615 u68 68) u74 74) u108 108),(R (R (R Z615 u68 68) u74 74) u108 108)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R Z6735 u68 68) u71 71) u85 85),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2681,(R Z7602 u85 85),Z2681,Z2681⟩,Z3477⟩,⟨⟨Z898,(R (R Z5770 u36 36) u120 120),Z898,Z898⟩,⟨(R u37 Z1974 37),(R Z6870 u68 68),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2881 u24 24),Z7755,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3784⟩,⟨⟨(R (R u88 (R Z1249 u86 86) 88) u120 120),(R Z6148 u71 71),(R (R u88 (R Z1249 u86 86) 88) u120 120),(R (R u88 (R Z1249 u86 86) 88) u120 120)⟩,⟨(R u101 Z2320 101),(R (R Z7147 u71 71) u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3136 121),Z4428⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z5026,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u22 Z1520 22),(R Z6538 u104 104),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2579,Z7525,Z2579,Z2579⟩,Z3294⟩,⟨⟨Z671,(R Z5544 u36 36),Z671,Z671⟩,⟨(R Z1788 u36 36),(R (R Z6793 u68 68) u85 85),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u101 Z2732 101),(R Z7625 u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3575⟩,⟨⟨(R u27 Z945 27),(R Z5813 u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z2112,(R (R Z7060 u71 71) u104 104),Z2112,Z2112⟩,⟨(R u121 Z2942 121),(R Z7773 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3861⟩,⟨⟨(R Z1357 u74 74),(R Z6264 u104 104),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2369,(R Z7169 u71 71),Z2369,Z2369⟩,Z3182,Z4526⟩⟩,⟨⟨⟨(R u65 Z443 65),(R Z5123 u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1559 27),(R Z6570 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2597,Z7553,Z2597,Z2597⟩,Z3326⟩,⟨⟨(R Z747 u16 16),(R Z5647 u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R Z6814 u68 68) u85 85),(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,⟨(R Z2804 u86 86),Z7699,(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3641⟩,⟨⟨(R u88 Z1022 88),(R (R Z5960 u68 68) u71 71),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u44 Z2175 44),(R (R Z7097 u71 71) u85 85),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2977 121),(R Z7805 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4084 u36 36)⟩,⟨⟨(R u91 Z1393 91),Z6389,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2403,Z7347,Z2403,Z2403⟩,Z3203,(R (R Z4574 u36 36) u120 120)⟩⟩,⟨⟨⟨(R u27 Z518 27),Z5172,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1628 u24 24),Z6659,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2647,(R Z7584 u85 85),Z2647,Z2647⟩,Z3382⟩,⟨⟨(R u80 Z819 80),Z5736,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u101 Z1901 101),(R Z6843 u68 68),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2853 u120 120),Z7730,(R Z2853 u120 120),(R Z2853 u120 120)⟩,Z3694⟩,⟨⟨(R u22 (R u6 Z1115 6) 22),(R Z6024 u68 68),(R u22 (R u6 Z1115 6) 22),(R u22 (R u6 Z1115 6) 22)⟩,⟨(R u44 Z2235 44),(R Z7126 u71 71),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u44 Z3072 44),Z7839,(R u44 Z3072 44),(R u44 Z3072 44)⟩,Z4204⟩,⟨⟨(R u91 Z1428 91),(R (R Z6420 u85 85) u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2440 44),(R Z7375 u104 104),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3252,Z4662⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4680 u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1455,(R Z6435 u85 85),Z1455,Z1455⟩,⟨Z2449,Z7388,Z2449,Z2449⟩,Z3262⟩,⟨⟨(R u91 Z548 91),(R Z5179 u120 120),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u88 Z1643 88),Z6670,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2654,(R (R Z7589 u85 85) u104 104),Z2654,Z2654⟩,Z3390⟩,⟨⟨(R u80 Z826 80),Z5750,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u101 Z1939 101),(R (R Z6848 u68 68) u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2860,Z7736,Z2860,Z2860⟩,Z3742⟩,⟨⟨Z1164,(R Z6116 u71 71),Z1164,Z1164⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z7132 u71 71),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R Z3099 u108 108),Z7845,(R Z3099 u108 108),(R Z3099 u108 108)⟩,(R Z4276 u36 36)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4911 u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1506,Z6513,Z1506,Z1506⟩,⟨Z2554,(R Z7499 u85 85),Z2554,Z2554⟩,Z3279⟩,⟨⟨(R Z640 u5 5),(R Z5377 u36 36),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R Z6743 u68 68) u71 71),(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨Z2693,(R (R Z7608 u85 85) u104 104),Z2693,Z2693⟩,Z3524⟩,⟨⟨Z924,(R (R Z5775 u36 36) u120 120),Z924,Z924⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R Z6875 u68 68),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2930 121),Z7760,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3823⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R Z6164 u71 71),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2348,(R Z7158 u71 71),Z2348,Z2348⟩,(R u121 Z3144 121),Z4468⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z5076,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1539,Z6553,Z1539,Z1539⟩,⟨Z2584,Z7530,Z2584,Z2584⟩,Z3303⟩,⟨⟨(R u10 (R u6 Z688 6) 10),Z5596,(R u10 (R u6 Z688 6) 10),(R u10 (R u6 Z688 6) 10)⟩,⟨Z1811,(R Z6800 u68 68),Z1811,Z1811⟩,⟨Z2764,(R Z7631 u85 85),Z2764,Z2764⟩,Z3613⟩,⟨⟨(R u91 Z980 91),(R Z5849 u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u44 (R u10 Z2132 10) 44),(R (R Z7082 u71 71) u85 85),(R u44 (R u10 Z2132 10) 44),(R u44 (R u10 Z2132 10) 44)⟩,⟨(R u57 Z2949 57),Z7785,(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3874⟩,⟨⟨(R u91 Z1379 91),Z6358,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2378,(R Z7312 u104 104),Z2378,Z2378⟩,Z3192,(R Z4540 u120 120)⟩⟩,⟨⟨⟨(R u10 Z463 10),Z5136,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u91 Z1580 91),Z6589,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2623,Z7558,Z2623,Z2623⟩,Z3352⟩,⟨⟨(R u80 Z760 80),(R Z5667 u36 36),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u101 Z1889 101),(R Z6830 u68 68),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2815,(R Z7710 u104 104),Z2815,Z2815⟩,Z3649⟩,⟨⟨(R Z1039 u68 68),(R Z5985 u68 68),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z2214,(R (R Z7103 u71 71) u85 85),Z2214,Z2214⟩,⟨(R u121 Z2982 121),(R Z7812 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z4112⟩,⟨⟨(R u27 Z1400 27),Z6396,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2418,Z7352,Z2418,Z2418⟩,Z3208,(R Z4588 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4700,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1489,(R Z6445 u85 85),Z1489,Z1489⟩,⟨(R u80 Z2471 80),Z7394,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3266⟩,⟨⟨Z560,(R Z5187 u120 120),Z560,Z560⟩,⟨(R u88 (R u80 Z1649 80) 88),Z6691,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨Z2662,(R Z7594 u85 85),Z2662,Z2662⟩,Z3441⟩,⟨⟨(R u65 Z866 65),(R (R Z5757 u36 36) u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1961 37),(R (R Z6857 u68 68) u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2865,(R Z7742 u104 104),Z2865,Z2865⟩,Z3749⟩,⟨⟨(R u88 Z1181 88),(R Z6125 u71 71),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u101 Z2304 101),(R Z7136 u71 71),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3103 u108 108),Z7849,(R Z3103 u108 108),(R Z3103 u108 108)⟩,(R Z4300 u120 120)⟩⟩,⟨⟨⟨Z88,(R Z5013 u36 36),Z88,Z88⟩,⟨(R u22 Z1511 22),Z6523,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2568,(R Z7514 u104 104),Z2568,Z2568⟩,Z3283⟩,⟨⟨Z650,Z5403,Z650,Z650⟩,⟨Z1760,(R (R Z6747 u68 68) u71 71),Z1760,Z1760⟩,⟨Z2697,(R Z7618 u85 85),Z2697,Z2697⟩,Z3540⟩,⟨⟨(R Z931 u86 86),(R (R Z5783 u36 36) u120 120),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u57 Z2067 57),(R Z6881 u68 68),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2934 121),Z7764,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3830⟩,⟨⟨Z1307,(R Z6242 u85 85),Z1307,Z1307⟩,⟨(R Z2355 u38 38),(R Z7162 u71 71),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3158,(R Z4500 u120 120)⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z5083,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1549,Z6558,Z1549,Z1549⟩,⟨Z2588,Z7537,Z2588,Z2588⟩,(R Z3312 u120 120)⟩,⟨⟨(R u80 Z701 80),(R Z5608 u36 36),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1815,(R Z6804 u68 68),Z1815,Z1815⟩,⟨(R Z2774 u38 38),Z7691,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3619⟩,⟨⟨Z1003,Z5854,Z1003,Z1003⟩,⟨(R Z2164 u108 108),(R (R Z7087 u71 71) u104 104),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2953 57),Z7790,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z3881⟩,⟨⟨(R u91 Z1383 91),(R Z6371 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2383,(R (R Z7324 u85 85) u104 104),Z2383,Z2383⟩,Z3196,Z4552⟩⟩,⟨⟨⟨(R u10 Z475 10),Z5145,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1591 91),(R Z6616 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2632,Z7565,Z2632,Z2632⟩,Z3359⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z5708 u36 36),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u101 Z1893 101),(R Z6835 u68 68),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2827,Z7721,Z2827,Z2827⟩,Z3665⟩,⟨⟨(R u22 Z1049 22),(R Z6005 u68 68),(R u22 Z1049 22),(R u22 Z1049 22)⟩,⟨(R Z2221 u108 108),(R Z7118 u71 71),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7817 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,Z4156⟩,⟨⟨(R u27 Z1404 27),(R Z6407 u85 85),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2432,Z7358,Z2432,Z2432⟩,Z3219,Z4612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4711 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1498 u85 85),Z6495,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u57 Z2497 57),(R Z7490 u85 85),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3271⟩,⟨⟨(R u10 Z579 10),Z5191,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6701,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2673 u36 36),(R Z7599 u85 85),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3460⟩,⟨⟨(R u22 Z890 22),(R Z5765 u36 36),(R u22 Z890 22),(R u22 Z890 22)⟩,⟨(R u37 Z1971 37),(R (R Z6861 u68 68) u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2873,(R Z7746 u104 104),Z2873,Z2873⟩,Z3775⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),(R (R Z6140 u71 71) u104 104),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u101 Z2313 101),(R Z7143 u71 71),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z3112 57),(R Z4408 u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5018 u36 36),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1516,Z6530,Z1516,Z1516⟩,⟨Z2574,Z7520,Z2574,Z2574⟩,Z3289⟩,⟨⟨Z668,Z5409,Z668,Z668⟩,⟨Z1765,(R Z6773 u68 68),Z1765,Z1765⟩,⟨(R u37 Z2703 37),(R Z7622 u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3568⟩,⟨⟨(R Z935 u86 86),Z5789,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u121 Z2100 121),(R (R Z7055 u71 71) u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2939 121),Z7768,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3858⟩,⟨⟨Z1351,Z6254,Z1351,Z1351⟩,⟨Z2366,(R Z7166 u71 71),Z2366,Z2366⟩,Z3174,(R Z4516 u36 36)⟩⟩,⟨⟨⟨(R u10 (R u1 Z408 1) 10),Z5116,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1553,Z6564,Z1553,Z1553⟩,⟨Z2592,(R Z7543 u104 104),Z2592,Z2592⟩,Z3317⟩,⟨⟨Z724,(R Z5634 u120 120),Z724,Z724⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z6810 u68 68) u85 85) u104 104),(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨(R (R Z2801 u86 86) u120 120),Z7695,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3635⟩,⟨⟨(R Z1011 u24 24),(R Z5870 u120 120),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z2168 u74 74),(R Z7092 u71 71),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2974 121),Z7795,(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z3891⟩,⟨⟨(R u91 Z1388 91),Z6381,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2394,(R Z7331 u85 85),Z2394,Z2394⟩,Z3200,(R Z4568 u36 36)⟩⟩,⟨⟨⟨(R u10 (R Z483 u2 2) 10),(R (R Z5153 u36 36) u120 120),(R u10 (R Z483 u2 2) 10),(R u10 (R Z483 u2 2) 10)⟩,⟨(R u91 Z1598 91),(R Z6622 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2644,(R (R Z7580 u85 85) u104 104),Z2644,Z2644⟩,Z3376⟩,⟨⟨(R u80 Z816 80),Z5732,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u101 Z1897 101),(R Z6839 u68 68),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2849,Z7727,Z2849,Z2849⟩,Z3690⟩,⟨⟨(R u22 (R u6 Z1105 6) 22),(R Z6018 u68 68),(R u22 (R u6 Z1105 6) 22),(R u22 (R u6 Z1105 6) 22)⟩,⟨(R u44 Z2229 44),(R Z7123 u71 71),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7836,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,Z4180⟩,⟨⟨(R u91 Z1423 91),(R Z6413 u85 85),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2436 44),(R Z7371 u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3246,(R Z4636 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4724,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1502 22),(R Z6502 u104 104),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u121 Z2529 121),(R Z7495 u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3275⟩,⟨⟨Z618,(R Z5363 u36 36),Z618,Z618⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6737 u68 68) u71 71),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2682,(R Z7603 u85 85),Z2682,Z2682⟩,Z3508⟩,⟨⟨(R u22 Z901 22),(R Z5771 u36 36),(R u22 Z901 22),(R u22 Z901 22)⟩,⟨(R u101 Z1995 101),(R Z6871 u68 68),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2884 u24 24),Z7756,(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3792⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z6153 u71 71),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2322 101),(R (R Z7148 u71 71) u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3137 121),(R Z4432 u36 36)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z5029,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨Z1527,Z6545,Z1527,Z1527⟩,⟨Z2580,Z7526,Z2580,Z2580⟩,Z3296⟩,⟨⟨(R u10 (R u6 Z676 6) 10),(R Z5548 u36 36),(R u10 (R u6 Z676 6) 10),(R u10 (R u6 Z676 6) 10)⟩,⟨Z1791,(R Z6795 u68 68),Z1791,Z1791⟩,⟨(R u101 Z2734 101),(R Z7627 u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3577⟩,⟨⟨(R u27 Z947 27),Z5820,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z2117,(R Z7062 u71 71),Z2117,Z2117⟩,⟨(R u121 Z2943 121),(R Z7775 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3862⟩,⟨⟨(R Z1358 u74 74),Z6282,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2371,(R Z7170 u71 71),Z2371,Z2371⟩,Z3184,Z4528⟩⟩,⟨⟨⟨(R u65 Z447 65),Z5125,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1560 27),(R Z6572 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2600,Z7554,Z2600,Z2600⟩,Z3327⟩,⟨⟨(R u80 Z751 80),(R Z5648 u120 120),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u37 Z1879 37),(R (R Z6815 u68 68) u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2805 u86 86) u120 120),Z7702,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,Z3642⟩,⟨⟨(R u88 Z1026 88),(R Z5974 u68 68),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u44 Z2179 44),(R (R Z7098 u71 71) u85 85),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2978 121),(R Z7806 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4088⟩,⟨⟨(R u27 Z1395 27),Z6390,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2409,Z7348,Z2409,Z2409⟩,Z3204,(R (R Z4576 u36 36) u120 120)⟩⟩,⟨⟨⟨(R u27 Z522 27),(R Z5174 u120 120),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1630 u16 16) u24 24),Z6661,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨Z2648,(R Z7585 u85 85),Z2648,Z2648⟩,Z3384⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z5737,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u101 Z1903 101),(R Z6844 u68 68),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2854 u120 120),Z7731,(R Z2854 u120 120),(R Z2854 u120 120)⟩,Z3696⟩,⟨⟨(R (R u22 Z1117 22) u24 24),(R Z6028 u68 68),(R (R u22 Z1117 22) u24 24),(R (R u22 Z1117 22) u24 24)⟩,⟨(R u44 Z2236 44),(R Z7127 u71 71),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z3074,Z7840,Z3074,Z3074⟩,Z4220⟩,⟨⟨(R u91 Z1429 91),(R Z6425 u85 85),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2441 44),Z7384,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3257,Z4664⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4684,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1469,(R Z6438 u85 85),Z1469,Z1469⟩,⟨(R u44 Z2452 44),Z7389,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3263⟩,⟨⟨(R u91 Z554 91),Z5180,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z6678,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨Z2656,(R Z7591 u85 85),Z2656,Z2656⟩,Z3413⟩,⟨⟨Z830,Z5751,Z830,Z830⟩,⟨Z1958,(R Z6850 u68 68),Z1958,Z1958⟩,⟨Z2861,Z7737,Z2861,Z2861⟩,Z3743⟩,⟨⟨Z1167,(R (R Z6117 u71 71) u85 85),Z1167,Z1167⟩,⟨(R u37 Z2278 37),(R Z7133 u71 71),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3100,Z7846,Z3100,Z3100⟩,Z4288⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4981 u36 36),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u22 Z1508 22),Z6515,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2557,(R Z7500 u85 85),Z2557,Z2557⟩,Z3280⟩,⟨⟨(R Z642 u5 5),(R (R Z5378 u36 36) u120 120),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R Z6744 u68 68) u71 71),(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨(R Z2694 u120 120),(R (R Z7609 u85 85) u104 104),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3528⟩,⟨⟨Z925,(R Z5776 u36 36),Z925,Z925⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z6876 u68 68),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2931 121),Z7761,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3824⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R Z6166 u71 71),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2350 u38 38),(R Z7159 u71 71),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 Z3149 121),(R Z4474 u36 36)⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),Z5077,(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨Z1545,Z6555,Z1545,Z1545⟩,⟨Z2585,Z7533,Z2585,Z2585⟩,Z3306⟩,⟨⟨(R u10 (R u6 Z689 6) 10),Z5601,(R u10 (R u6 Z689 6) 10),(R u10 (R u6 Z689 6) 10)⟩,⟨Z1812,(R Z6801 u68 68),Z1812,Z1812⟩,⟨(R u22 Z2766 22),(R Z7632 u85 85),(R u22 Z2766 22),(R u22 Z2766 22)⟩,Z3614⟩,⟨⟨Z985,Z5850,Z985,Z985⟩,⟨(R u10 Z2135 10),(R Z7084 u71 71),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u57 Z2950 57),Z7786,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3875⟩,⟨⟨(R u91 Z1380 91),Z6359,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2379,Z7318,Z2379,Z2379⟩,Z3193,Z4542⟩⟩,⟨⟨⟨(R u10 Z466 10),(R Z5138 u36 36),(R u10 Z466 10),(R u10 Z466 10)⟩,⟨(R u91 Z1584 91),Z6591,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2626,Z7559,Z2626,Z2626⟩,Z3353⟩,⟨⟨(R Z776 u71 71),(R (R Z5668 u36 36) u120 120),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u101 Z1890 101),(R (R Z6831 u68 68) u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2819,Z7718,Z2819,Z2819⟩,Z3651⟩,⟨⟨(R u22 Z1043 22),(R Z5986 u68 68),(R u22 Z1043 22),(R u22 Z1043 22)⟩,⟨(R Z2217 u108 108),(R (R Z7104 u71 71) u85 85),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7813 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z4116⟩,⟨⟨(R u27 Z1401 27),Z6398,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2429,Z7353,Z2429,Z2429⟩,Z3209,Z4592⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4704,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1494 u85 85),(R Z6446 u85 85),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u80 Z2477 80),Z7395,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3268⟩,⟨⟨Z565,(R Z5188 u120 120),Z565,Z565⟩,⟨(R u88 Z1650 88),Z6692,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2665,(R Z7595 u85 85),Z2665,Z2665⟩,Z3443⟩,⟨⟨Z883,(R Z5758 u36 36),Z883,Z883⟩,⟨(R u37 Z1962 37),(R (R Z6858 u68 68) u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2867,(R Z7743 u104 104),Z2867,Z2867⟩,Z3754⟩,⟨⟨(R u88 Z1183 88),(R Z6126 u71 71),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u101 Z2307 101),(R Z7139 u71 71),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3105,Z7850,Z3105,Z3105⟩,Z4304⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5014 u36 36),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1513,Z6525,Z1513,Z1513⟩,⟨Z2570,Z7516,Z2570,Z2570⟩,Z3284⟩,⟨⟨Z656,(R Z5404 u120 120),Z656,Z656⟩,⟨Z1761,(R (R Z6766 u68 68) u85 85),Z1761,Z1761⟩,⟨(R Z2698 u120 120),(R Z7619 u85 85),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3542⟩,⟨⟨(R Z932 u86 86),(R (R Z5784 u36 36) u120 120),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z2086,(R Z6882 u68 68),Z2086,Z2086⟩,⟨(R u121 Z2935 121),Z7765,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3833⟩,⟨⟨(R u10 Z1324 10),Z6249,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2356,(R Z7163 u71 71),Z2356,Z2356⟩,Z3160,Z4504⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),(R Z5084 u120 120),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1550 u86 86),Z6559,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2589,(R Z7540 u104 104),Z2589,Z2589⟩,(R Z3314 u120 120)⟩,⟨⟨Z707,(R Z5610 u36 36),Z707,Z707⟩,⟨Z1817,(R (R Z6807 u68 68) u85 85),Z1817,Z1817⟩,⟨Z2784,Z7692,Z2784,Z2784⟩,Z3620⟩,⟨⟨Z1004,(R Z5857 u120 120),Z1004,Z1004⟩,⟨(R (R Z2165 u74 74) u108 108),(R Z7089 u71 71),(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,⟨(R u57 Z2954 57),Z7792,(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z3882⟩,⟨⟨(R u91 Z1384 91),Z6377,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2386,(R Z7326 u85 85),Z2386,Z2386⟩,Z3197,(R Z4556 u36 36)⟩⟩,⟨⟨⟨(R u10 Z478 10),(R Z5148 u36 36),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u91 Z1592 91),(R Z6618 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2639,Z7566,Z2639,Z2639⟩,Z3372⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z5710 u36 36),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u101 Z1894 101),(R Z6836 u68 68),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2829,Z7722,Z2829,Z2829⟩,Z3666⟩,⟨⟨(R Z1068 u5 5),(R Z6008 u68 68),(R Z1068 u5 5),(R Z1068 u5 5)⟩,⟨(R u44 Z2224 44),(R Z7119 u71 71),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7833,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,Z4160⟩,⟨⟨Z1420,(R Z6408 u85 85),Z1420,Z1420⟩,⟨Z2433,Z7359,Z2433,Z2433⟩,Z3233,Z4616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4712 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1499 u85 85),Z6497,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u57 Z2499 57),(R Z7491 u85 85),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3272⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z5192,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6708,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2675,(R Z7600 u85 85),Z2675,Z2675⟩,Z3463⟩,⟨⟨(R u22 Z894 22),(R Z5768 u36 36),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u37 Z1972 37),(R (R Z6862 u68 68) u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2876,(R Z7747 u104 104),Z2876,Z2876⟩,Z3776⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),(R Z6145 u71 71),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u101 Z2316 101),(R Z7144 u71 71),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z3118 57),Z4412⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5021,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u22 Z1517 22),Z6532,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2577,Z7521,Z2577,Z2577⟩,Z3291⟩,⟨⟨Z669,(R Z5412 u120 120),Z669,Z669⟩,⟨(R Z1786 u36 36),(R Z6776 u68 68),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u37 Z2716 37),(R Z7623 u85 85),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3572⟩,⟨⟨(R u27 Z938 27),Z5793,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u121 Z2102 121),(R Z7057 u71 71),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2940 121),(R Z7770 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3859⟩,⟨⟨Z1355,Z6256,Z1355,Z1355⟩,⟨Z2367,(R Z7167 u71 71),Z2367,Z2367⟩,Z3179,Z4520⟩⟩,⟨⟨⟨(R u10 (R u1 Z411 1) 10),(R Z5117 u36 36),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u27 Z1554 27),Z6566,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2593,(R Z7544 u104 104),Z2593,Z2593⟩,Z3319⟩,⟨⟨Z739,Z5635,Z739,Z739⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z6812 u68 68) u85 85),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R (R Z2802 u86 86) u120 120),Z7696,(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩,Z3637⟩,⟨⟨(R u88 Z1016 88),(R Z5871 u120 120),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R (R Z2169 u74 74) u108 108),(R Z7093 u71 71),(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,⟨(R u121 Z2975 121),(R Z7803 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z4052⟩,⟨⟨(R u91 Z1389 91),Z6383,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2395,Z7343,Z2395,Z2395⟩,Z3201,(R Z4570 u36 36)⟩⟩,⟨⟨⟨(R u10 (R Z484 u2 2) 10),(R Z5154 u36 36),(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨Z1606,(R Z6624 u104 104),Z1606,Z1606⟩,⟨Z2645,(R Z7582 u85 85),Z2645,Z2645⟩,Z3378⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z5734 u120 120),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u101 Z1898 101),(R (R Z6840 u68 68) u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2850,Z7728,Z2850,Z2850⟩,Z3691⟩,⟨⟨(R u22 (R u6 Z1112 6) 22),(R Z6020 u68 68),(R u22 (R u6 Z1112 6) 22),(R u22 (R u6 Z1112 6) 22)⟩,⟨(R u44 Z2230 44),(R Z7124 u71 71),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z3052,Z7837,Z3052,Z3052⟩,Z4184⟩,⟨⟨(R u91 Z1424 91),(R (R Z6417 u85 85) u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2437,(R Z7372 u104 104),Z2437,Z2437⟩,Z3247,(R Z4658 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4726,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1503,(R Z6504 u104 104),Z1503,Z1503⟩,⟨Z2537,(R Z7496 u85 85),Z2537,Z2537⟩,Z3276⟩,⟨⟨Z619,(R Z5373 u36 36),Z619,Z619⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6738 u68 68) u71 71),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2683,(R Z7604 u85 85),Z2683,Z2683⟩,Z3509⟩,⟨⟨Z913,(R Z5772 u36 36),Z913,Z913⟩,⟨(R u101 Z1996 101),(R Z6872 u68 68),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2915 57),Z7757,(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3799⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R Z6158 u71 71),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2329,(R (R Z7149 u71 71) u104 104),Z2329,Z2329⟩,(R u121 Z3138 121),(R Z4456 u120 120)⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z5033,(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨Z1530,Z6546,Z1530,Z1530⟩,⟨Z2581,Z7527,Z2581,Z2581⟩,Z3297⟩,⟨⟨(R u10 Z678 10),(R Z5568 u120 120),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1797,(R Z6796 u68 68),Z1797,Z1797⟩,⟨(R u101 Z2738 101),(R Z7628 u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3579⟩,⟨⟨(R u27 Z954 27),Z5840,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u10 Z2124 10),(R Z7064 u71 71),(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u121 Z2945 121),Z7782,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3864⟩,⟨⟨(R u27 Z1363 27),(R Z6349 u85 85),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2374,(R Z7171 u71 71),Z2374,Z2374⟩,Z3186,Z4532⟩⟩,⟨⟨⟨(R u65 Z450 65),Z5127,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1564 27),Z6580,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2604,Z7555,Z2604,Z2604⟩,Z3339⟩,⟨⟨(R u80 Z753 80),(R Z5649 u120 120),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u37 Z1880 37),(R (R Z6816 u68 68) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2806,Z7704,Z2806,Z2806⟩,Z3644⟩,⟨⟨(R u88 Z1028 88),(R (R Z5977 u68 68) u85 85),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2181,(R (R (R Z7099 u71 71) u85 85) u104 104),Z2181,Z2181⟩,⟨(R u121 Z2979 121),(R Z7807 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4092⟩,⟨⟨(R u27 Z1396 27),Z6391,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2411,Z7349,Z2411,Z2411⟩,Z3205,(R Z4578 u36 36)⟩⟩,⟨⟨⟨(R u27 Z531 27),Z5175,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1632 u16 16) u24 24),Z6662,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨Z2649,(R Z7586 u85 85),Z2649,Z2649⟩,Z3385⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R Z5747 u120 120),(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u101 Z1904 101),(R Z6845 u68 68),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2855 u120 120),Z7732,(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3706⟩,⟨⟨Z1148,(R Z6106 u71 71),Z1148,Z1148⟩,⟨(R u44 Z2239 44),(R Z7128 u71 71),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z3089,Z7841,Z3089,Z3089⟩,(R Z4240 u120 120)⟩,⟨⟨(R u91 Z1430 91),(R Z6426 u85 85),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2443,Z7385,Z2443,Z2443⟩,Z3258,Z4668⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24378 ok24378)
