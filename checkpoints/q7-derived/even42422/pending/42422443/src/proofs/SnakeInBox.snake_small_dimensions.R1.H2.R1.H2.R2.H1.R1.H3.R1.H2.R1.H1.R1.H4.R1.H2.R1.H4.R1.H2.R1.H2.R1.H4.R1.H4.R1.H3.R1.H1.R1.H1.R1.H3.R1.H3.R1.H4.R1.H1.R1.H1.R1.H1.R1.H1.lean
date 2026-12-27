import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s24007 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408255) (lf 57349) (lf 57349)) (node (lf 57727649128457) (lf 1143997876692451352) (lf 57727649128457) (lf 57727649128457)) (node (lf 5839167571) (lf 6051252706886319079432) (lf 5839167571) (lf 5839167571)) (node (lf 2056419) (lf 127555160834096) (lf 2056419) (lf 2056419))) (node (node (lf 11544002701) (lf 1026927930309902400) (lf 11544002701) (lf 11544002701)) (node (lf 12819226767) (lf 1035913683719208988) (lf 12819226767) (lf 12819226767)) (node (lf 121510733455517) (lf 1153009474933358624) (lf 121510733455517) (lf 121510733455517)) (lf 68727732019261)) (node (node (lf 102815008792731) (lf 13423067166) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825639465) (lf 8486529196882861523002) (lf 3825639465) (lf 3825639465)) (node (lf 130307766132933) (lf 738668408241160206) (lf 130307766132933) (lf 130307766132933)) (lf 141304358969569)) (node (node (lf 106113677910173) (lf 136353669906516) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738221944865) (lf 127555362455656) (lf 35738221944865) (lf 35738221944865)) (node (lf 1925347) (lf 8781713113267584204826) (lf 1925347) (lf 1925347)) (lf 3440961))) (node (node (node (lf 1597603) (lf 14362894422) (lf 1597603) (lf 1597603)) (node (lf 128105521160329) (lf 6420241642551826022428) (lf 128105521160329) (lf 128105521160329)) (node (lf 6376054867) (lf 8781442887394336833544) (lf 6376054867) (lf 6376054867)) (node (lf 7852433461) (lf 15570108476) (lf 7852433461) (lf 7852433461))) (node (node (lf 10403111059) (lf 125357412712548) (lf 10403111059) (lf 10403111059)) (node (lf 11215908654132681343016) (lf 9150539910550412492830) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 123710025195735) (lf 1044931879969292336) (lf 123710025195735) (lf 123710025195735)) (lf 1153060609606975708)) (node (node (lf 88521223397517) (lf 117659019165736) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416524441) (lf 125357748256868) (lf 12416524441) (lf 12416524441)) (node (lf 61029942616103) (lf 107761669537806) (lf 61029942616103) (lf 61029942616103)) (lf 3178761)) (node (node (lf 1351843) (lf 136354877866086) (lf 1351843) (lf 1351843)) (node (lf 1153027620231119008) (lf 1112519961656279088) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 138554371817644) (lf 10737909792) (lf 138554371817644) (lf 138554371817644)) (lf 3277145))) (node (node (node (lf 1105927) (lf 109964250284060) (lf 1105927) (lf 1105927)) (node (lf 128655344124076) (lf 7084387479601361141788) (lf 128655344124076) (lf 128655344124076)) (node (lf 8120967193) (lf 8707854069482969071624) (lf 8120967193) (lf 8120967193)) (node (lf 2040055) (lf 8781641078763290329156) (lf 2040055) (lf 2040055))) (node (node (lf 954848893111255172) (lf 85772107743256) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 483379) (lf 9298167911833444024360) (lf 483379) (lf 483379)) (node (lf 6510338081) (lf 15570403432) (lf 6510338081) (lf 6510338081)) (lf 9445881521099734106334)) (node (node (lf 52228882915343) (lf 105564793733166) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570860077) (lf 1117018059967430756) (lf 68723570860077) (lf 68723570860077)) (node (lf 66527500754985) (lf 6493992588950267789338) (lf 66527500754985) (lf 66527500754985)) (lf 3178785)) (node (node (lf 99517413531813) (lf 7895963151853741735960) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670170696942895236) (lf 1112519964743286878) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1144045712696983726) (lf 8560280130087163756576) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3424615))) (node (node (node (lf 1188972293469052932) (lf 1026927928967725100) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 130304007577741) (lf 1026930676673052700) (lf 130304007577741) (lf 130304007577741)) (node (lf 16846119067) (lf 882790198755754010) (lf 16846119067) (lf 16846119067)) (node (lf 2056315) (lf 130857722298476) (lf 2056315) (lf 2056315))) (node (node (lf 7895918115861830975622) (lf 95667980976156) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564857) (lf 9298023798844391161900) (lf 1564857) (lf 1564857)) (node (lf 15369789603) (lf 6493947546356924235790) (lf 15369789603) (lf 15369789603)) (lf 70926889590897)) (node (node (lf 8191075032088930599054) (lf 116561118134336) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523358271) (lf 135799216635918) (lf 8523358271) (lf 8523358271)) (node (lf 1117020816129425608) (lf 1071941381091983386) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3326257)) (node (node (lf 6912598055) (lf 864774698855563288) (lf 6912598055) (lf 6912598055)) (node (lf 128657491869890) (lf 6493893499862860808200) (lf 128657491869890) (lf 128657491869890)) (node (lf 111225898279995991999184944) (lf 990882084149493796) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3252619)))) (node (node (node (node (lf 155655) (lf 3211649) (lf 155655) (lf 155655)) (node (lf 92919941079177) (lf 7895918118056491204636) (lf 92919941079177) (lf 92919941079177)) (node (lf 14430134419) (lf 8117288043145546956808) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 8191345257408394657840) (lf 1859763) (lf 1859763))) (node (node (lf 9961593097067773902854) (lf 1135014321366990912) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 131404458745999) (lf 1134992876326748188) (lf 131404458745999) (lf 131404458745999)) (node (lf 1135030266232520916) (lf 11007000612) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 68726792364093)) (node (node (lf 120409073901723) (lf 125354929586206) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362543129) (lf 1117002671636545600) (lf 4362543129) (lf 4362543129)) (node (lf 128108474179749) (lf 8560027918612425900046) (lf 128108474179749) (lf 128108474179749)) (lf 141304224751809)) (node (node (lf 106113677893785) (lf 126458199326806) (lf 106113677893785) (lf 106113677893785)) (node (lf 70922862469153) (lf 130853897338990) (lf 70922862469153) (lf 70922862469153)) (node (lf 62129722662957) (lf 90170691190816) (lf 62129722662957) (lf 62129722662957)) (lf 3195205))) (node (node (node (lf 4630585349) (lf 917571) (lf 4630585349) (lf 4630585349)) (node (lf 8560118005452542083208) (lf 7822194192156302082076) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1108007568553951382) (lf 1044909887320457224) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114357) (lf 1044956066809086012) (lf 16712114357) (lf 16712114357))) (node (node (lf 14295441555) (lf 126456924340326) (lf 14295441555) (lf 14295441555)) (node (lf 11216124835161333661736) (lf 9297996775047603634216) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 140202833862863) (lf 1146940) (lf 140202833862863) (lf 140202833862863)) (lf 2089087)) (node (node (lf 121506572230797) (lf 11275206696) (lf 121506572230797) (lf 121506572230797)) (node (lf 11585104751533025091634) (lf 8265105231896812109908) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 131407277777063) (lf 8781532962685419290638) (lf 131407277777063) (lf 131407277777063)) (lf 3293449)) (node (node (lf 1351717) (lf 138555109113976) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 16577790056) (lf 565315) (lf 565315)) (node (lf 69826572574823) (lf 8191237162221244547104) (lf 69826572574823) (lf 69826572574823)) (lf 3277149))) (node (node (node (lf 9597689991) (lf 1116999920441557020) (lf 9597689991) (lf 9597689991)) (node (lf 33538393350181) (lf 8264979100320919928860) (lf 33538393350181) (lf 33538393350181)) (node (lf 1794139) (lf 8707863076682223829000) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 122060555403356) (lf 2039929) (lf 2039929))) (node (node (lf 954862087519273092) (lf 105563317338136) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1466531) (lf 1035920280788975656) (lf 1466531) (lf 1466531)) (node (lf 8657838113) (lf 999920072951316572) (lf 8657838113) (lf 8657838113)) (lf 9408965512754617893054)) (node (node (lf 88521357615247) (lf 102266661453876) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723839311925) (lf 1144050653250650224) (lf 68723839311925) (lf 68723839311925)) (node (lf 66528037642281) (lf 8781388854094412939290) (lf 66528037642281) (lf 66528037642281)) (lf 3326241)) (node (node (lf 99517413499013) (lf 9150341748868272947224) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595131529) (lf 720652915320291336) (lf 128106595131529) (lf 128106595131529)) (node (lf 9372022478413690945710) (lf 8707863089876363362336) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3195245))) (node (node (node (lf 110512261243017) (lf 878307492533633076) (lf 110512261243017) (lf 110512261243017)) (node (lf 61026184060943) (lf 1135017067730141212) (lf 61026184060943) (lf 61026184060943)) (node (lf 53332555767837) (lf 1044919785341386778) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114833147) (lf 8781650099156684619868) (lf 17114833147) (lf 17114833147))) (node (node (lf 3825475609) (lf 117658213859356) (lf 3825475609) (lf 3825475609)) (node (lf 1564851) (lf 7896161321232462676012) (lf 1564851) (lf 1564851)) (node (lf 1876069) (lf 8707556835206096961550) (lf 1876069) (lf 1876069)) (lf 70926889394241)) (node (node (lf 8191210140077751713934) (lf 12885819456) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575611) (lf 135800424595488) (lf 12953575611) (lf 12953575611)) (node (lf 1117020815994978472) (lf 8781532969282489057306) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3473717)) (node (node (lf 15503532199) (lf 9371900836136794882072) (lf 15503532199) (lf 15503532199)) (node (lf 1827023) (lf 8117206978352254140424) (lf 1827023) (lf 1827023)) (node (lf 1007715) (lf 120957285662756) (lf 1007715) (lf 1007715)) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 13087522846) (lf 1204357) (lf 1204357)) (node (lf 101716705222821) (lf 9371657643955939688476) (lf 101716705222821) (lf 101716705222821)) (node (lf 121510330785989) (lf 8117306057544056471560) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389599349) (lf 8707863098672456384560) (lf 8389599349) (lf 8389599349))) (node (node (lf 95668115988614) (lf 116561319690324) (lf 95668115988614) (lf 95668115988614)) (node (lf 62125695688749) (lf 900812295054360606) (lf 62125695688749) (lf 62125695688749)) (node (lf 1135030266232471708) (lf 1062939681409040420) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 141304224768237)) (node (node (lf 981886983952621714) (lf 139648580960286) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8120639513) (lf 9150620994035402981440) (lf 8120639513) (lf 8120639513)) (node (lf 134705543946405) (lf 96766553096206) (lf 134705543946405) (lf 134705543946405)) (lf 1157564759124410560)) (node (node (lf 864779649745649816) (lf 15033303136) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197744817) (lf 1112510063769780238) (lf 141300197744817) (lf 141300197744817)) (node (lf 13429734148749317144620) (lf 8781388857392947822624) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3342661))) (node (node (node (lf 11074084997) (lf 17047249022) (lf 11074084997) (lf 11074084997)) (node (lf 12550791341) (lf 9297933718055750565916) (lf 12550791341) (lf 12550791341)) (node (lf 8120885333) (lf 8707745983091911983112) (lf 8120885333) (lf 8120885333)) (node (lf 16443547861) (lf 122058944790596) (lf 16443547861) (lf 16443547861))) (node (node (lf 12147990681) (lf 136352529055856) (lf 12147990681) (lf 12147990681)) (node (lf 106114751766697) (lf 1117002670025932840) (lf 106114751766697) (lf 106114751766697)) (node (lf 9371954918371161194654) (lf 13154484292) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 115457138711701987074490430)) (node (node (lf 990879889489084556) (lf 105564659515436) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16845856923) (lf 1117015860944175200) (lf 16845856923) (lf 16845856923)) (node (lf 1108016365787996326) (lf 129751902421006) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3244303)) (node (node (lf 88255274378863047984037892) (lf 6420169582758764707864) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 17181335680) (lf 1613893) (lf 1613893)) (node (lf 69826438291503) (lf 9445615759235775758368) (lf 69826438291503) (lf 69826438291503)) (lf 3211615))) (node (node (node (lf 11208351879) (lf 1116999920575774750) (lf 11208351879) (lf 11208351879)) (node (lf 11879686309) (lf 9297996768450533867548) (lf 11879686309) (lf 11879686309)) (node (lf 14967087323) (lf 8781713103371979554824) (lf 14967087323) (lf 14967087323)) (node (lf 113643749955258445950943288) (lf 140752253354076) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10671562903) (lf 126454038577176) (lf 10671562903) (lf 10671562903)) (node (lf 11363716799950966136882) (lf 1116985074618597416) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 15101321377) (lf 1044957168736731230) (lf 15101321377) (lf 15101321377)) (lf 70927023841377)) (node (node (lf 105014166282383) (lf 105565599039546) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570810909) (lf 1112467182413004808) (lf 68723570810909) (lf 68723570810909)) (node (lf 128108608659657) (lf 8191147086930162090010) (lf 128108608659657) (lf 128108608659657)) (lf 3375401)) (node (node (lf 8412526040113757855906) (lf 8264916047727113371672) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 876635) (lf 9396355080) (lf 876635) (lf 876635)) (node (lf 70926084202601) (lf 8781713116566119088160) (lf 70926084202601) (lf 70926084202601)) (lf 3342701))) (node (node (node (lf 7379454317793297612932) (lf 1116999922052169780) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040468655) (lf 9371909845535072895004) (lf 16040468655) (lf 16040468655)) (node (lf 12839366271999406669852) (lf 792721504743063584) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114816747) (lf 8781713149551467921500) (lf 17114816747) (lf 17114816747))) (node (node (lf 10805780617) (lf 10469900316) (lf 10805780617) (lf 10805780617)) (node (lf 1564823) (lf 9150593961442522431532) (lf 1564823) (lf 1564823)) (node (lf 59930162274341) (lf 7231844330904412749838) (lf 59930162274341) (lf 59930162274341)) (lf 70926084087873)) (node (node (lf 53330676293663) (lf 14362935382) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819325103) (lf 107764153155652) (lf 12819325103) (lf 12819325103)) (node (lf 8255299691) (lf 130852219371546) (lf 8255299691) (lf 8255299691)) (lf 3522871)) (node (node (lf 15503581351) (lf 8486511163792654336024) (lf 15503581351) (lf 15503581351)) (node (lf 14966972559) (lf 8781289765007005958152) (lf 14966972559) (lf 14966972559)) (node (lf 2023669) (lf 8707863092075386617892) (lf 2023669) (lf 2023669)) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 13087703092) (lf 1335431) (lf 1335431)) (node (lf 128104447385737) (lf 8486258964412544385052) (lf 128104447385737) (lf 128104447385737)) (node (lf 14832804037) (lf 7231916385199915925512) (lf 14832804037) (lf 14832804037)) (node (lf 8389566565) (lf 1071964470836232252) (lf 8389566565) (lf 8389566565))) (node (node (lf 927837191354310790) (lf 123152819290123) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 35737416605737) (lf 900814494077648926) (lf 35737416605737) (lf 35737416605737)) (node (lf 69825498701855) (lf 882802293383659568) (lf 69825498701855) (lf 69825498701855)) (lf 141304224653533)) (node (node (lf 51131384569883) (lf 102265856147496) (lf 51131384569883) (lf 51131384569883)) (node (lf 16711622837) (lf 9372062987713613070400) (lf 16711622837) (lf 16711622837)) (node (lf 9003056068993060733092) (lf 9529950222) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 1157563659344150720)) (node (node (lf 1008911880453062808) (lf 126459138850916) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 141300197695649) (lf 882803944261713956) (lf 141300197695649) (lf 141300197695649)) (node (lf 139104127639725) (lf 8117360113933724549152) (lf 139104127639725) (lf 139104127639725)) (lf 3260747))) (node (node (node (lf 13221601413) (lf 107212585173016) (lf 13221601413) (lf 13221601413)) (node (lf 12550791331) (lf 9297942725255005323292) (lf 12550791331) (lf 12550791331)) (node (lf 8120885273) (lf 129751499767816) (lf 8120885273) (lf 8120885273)) (node (lf 991351) (lf 140750642741316) (lf 991351) (lf 991351))) (node (node (lf 14295670937) (lf 1135043458626453624) (lf 14295670937) (lf 14295670937)) (node (lf 105564995961004) (lf 8265105207707556298792) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510338141) (lf 1071964472849842244) (lf 6510338141) (lf 6510338141)) (lf 141304358887615)) (node (node (lf 18144022421519) (lf 136350985551916) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723839311931) (lf 1035953266137808996) (lf 68723839311931) (lf 68723839311931)) (node (lf 66527500755045) (lf 8707908115977032499214) (lf 66527500755045) (lf 66527500755045)) (lf 3162395)) (node (node (lf 99517145063587) (lf 702645112269930520) (lf 99517145063587) (lf 99517145063587)) (node (lf 11953940565910645915652) (lf 1071977669606621276) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 140203773485231) (lf 129753110380576) (lf 140203773485231) (lf 140203773485231)) (lf 3391845))) (node (node (node (lf 1188963496369373188) (lf 107213658914856) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15906218149) (lf 9150449837458353291292) (lf 15906218149) (lf 15906218149)) (node (lf 14967070931) (lf 720660612170121242) (lf 14967070931) (lf 14967070931)) (node (lf 9445854497302812360888) (lf 140752387571806) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14429642899) (lf 139648178307096) (lf 14429642899) (lf 14429642899)) (node (lf 1098979476296319140) (lf 7084360466799689891884) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1153045214564941984) (lf 1071984264059142248) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70927023808577)) (node (node (lf 122608365592731) (lf 136351925076026) (lf 122608365592731) (lf 122608365592731)) (node (lf 1564735) (lf 1112496869227397128) (lf 1564735) (lf 1564735)) (node (lf 136904835899593) (lf 882790193923850266) (lf 136904835899593) (lf 136904835899593)) (lf 3211569)) (node (node (lf 8412526040113757855876) (lf 9150395792063801491480) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1925327) (lf 1062926487001071624) (lf 1925327) (lf 1925327)) (node (lf 62129722695729) (lf 8191147092427720228900) (lf 62129722695729) (lf 62129722695729)) (lf 3457393))) (node (node (node (lf 221195) (lf 954870335869190202) (lf 221195) (lf 221195)) (node (lf 131404458762415) (lf 8486529180390187106332) (lf 131404458762415) (lf 131404458762415)) (node (lf 123709890978005) (lf 990879888347725856) (lf 123709890978005) (lf 123709890978005)) (node (lf 16846119099) (lf 8781713156148537688168) (lf 16846119099) (lf 16846119099))) (node (node (lf 828750302635278472) (lf 92369580261406) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2023575) (lf 9298023803242437673012) (lf 2023575) (lf 2023575)) (node (lf 128108474425509) (lf 8560009904213916385294) (lf 128108474425509) (lf 128108474425509)) (lf 116061638501487749844697152)) (node (node (lf 10625756950164884652056) (lf 17047289982) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114325167) (lf 120958292688988) (lf 17114325167) (lf 17114325167)) (node (lf 1941739) (lf 8707863086577828479002) (lf 1941739) (lf 1941739)) (lf 3195197)) (node (node (lf 26940786663433) (lf 1035911484695953432) (lf 26940786663433) (lf 26940786663433)) (node (lf 15034073288) (lf 84671522357256) (lf 15034073288) (lf 15034073288)) (node (lf 2007219) (lf 8191237171017337569328) (lf 2007219) (lf 2007219)) (lf 3441021))))) (node (node (node (node (node (lf 155653) (lf 3441023) (lf 155653) (lf 155653)) (node (lf 89464347826477860678582308) (lf 9372062965723380514840) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14430150867) (lf 6493974564656153624584) (lf 14430150867) (lf 14430150867)) (node (lf 2056403) (lf 129754184122416) (lf 2056403) (lf 2056403))) (node (node (lf 94568470126724) (lf 1035935129564659776) (lf 94568470126724) (lf 94568470126724)) (node (lf 16040583343) (lf 9150620974244193681436) (lf 16040583343) (lf 16040583343)) (node (lf 139103322218709) (lf 792723703766319140) (lf 139103322218709) (lf 139103322218709)) (lf 70926889492573)) (node (node (lf 120407194837147) (lf 116558836432926) (lf 120407194837147) (lf 120407194837147)) (node (lf 3825639449) (lf 9298194943326812946490) (lf 3825639449) (lf 3825639449)) (node (lf 130307766132901) (lf 7231862345302922264590) (lf 130307766132901) (lf 130307766132901)) (lf 141304358969537)) (node (node (lf 106113677910169) (lf 138552693194836) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862567473) (lf 135805256433768) (lf 70922862567473) (lf 70922862567473)) (node (lf 2056427) (lf 6493992592248802672672) (lf 2056427) (lf 2056427)) (lf 3522881))) (node (node (node (lf 873787397950718084) (lf 15033983072) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6789194545579406164104) (lf 6862963500321660567580) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12618104422856248672278) (lf 882780298319200264) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980582645) (lf 15838576700) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161207443) (lf 1117018065000661092) (lf 14161207443) (lf 14161207443)) (node (lf 11216124826914795126824) (lf 1026907583976079390) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 140202833862875) (lf 1062946278478807088) (lf 140202833862875) (lf 140202833862875)) (lf 1153060609606910172)) (node (node (lf 121506840682651) (lf 123156577386536) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622825) (lf 1117018065336205412) (lf 16711622825) (lf 16711622825)) (node (lf 108203214782563847118798886) (lf 8191237152325639897102) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211529)) (node (node (lf 15235063971) (lf 16643981424) (lf 15235063971) (lf 15235063971)) (node (lf 1153027620231053472) (lf 135805256138812) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1135037413930598572) (lf 1044923081459990560) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3178845))) (node (node (node (lf 1006706695) (lf 954870333855924252) (lf 1006706695) (lf 1006706695)) (node (lf 128655344107682) (lf 900822190524940316) (lf 128655344107682) (lf 128655344107682)) (node (lf 1549291054145634328) (lf 8781641045777941495816) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2089207) (lf 9445723865418042146884) (lf 2089207) (lf 2089207))) (node (node (lf 954862087519273106) (lf 86871619387416) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 417827) (lf 8486529186987256873000) (lf 417827) (lf 417827)) (node (lf 8657838173) (lf 15838838892) (lf 8657838173) (lf 8657838173)) (lf 9445881521099734106302)) (node (node (lf 52228882882575) (lf 123156980039726) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723570860061) (lf 1135032458745348196) (lf 68723570860061) (lf 68723570860061)) (node (lf 66528037642341) (lf 738675005310926874) (lf 66528037642341) (lf 66528037642341)) (lf 3211553)) (node (node (lf 125905692598437) (lf 8264898033328603856920) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026937276495052932) (lf 1112518865902731368) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1076488969238724782) (lf 8707854082677108604960) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3211625))) (node (node (node (lf 92919001325703) (lf 107213927350316) (lf 92919001325703) (lf 92919001325703)) (node (lf 130303739076749) (lf 1035937875927810076) (lf 130303739076749) (lf 130303739076749)) (node (lf 9224371956933029675162) (lf 10335911962) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523849851) (lf 140753327095916) (lf 8523849851) (lf 8523849851))) (node (node (lf 1253401) (lf 105563585773596) (lf 1253401) (lf 1253401)) (node (lf 1515687) (lf 1026930677746794540) (lf 1515687) (lf 1515687)) (node (lf 15772475619) (lf 693632411967373326) (lf 15772475619) (lf 15772475619)) (lf 70926889590881)) (node (node (lf 8191210140627843104918) (lf 117660629778496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228341791) (lf 98416626597914) (lf 4228341791) (lf 4228341791)) (node (lf 1117020816129425576) (lf 8117450182627737239578) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3375413)) (node (node (lf 11342766243) (lf 7896161310237346398232) (lf 11342766243) (lf 11342766243)) (node (lf 7449862223) (lf 639585917903945736) (lf 7449862223) (lf 7449862223)) (node (lf 13577380161132323209264) (lf 8117450188125295378468) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3375481)))) (node (node (node (node (lf 286727) (lf 3309953) (lf 286727) (lf 286727)) (node (lf 97318121824393) (lf 8264852999531353325596) (lf 97318121824393) (lf 97318121824393)) (node (lf 8043744303020015894674) (lf 8707583853505326350344) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1728691) (lf 8560280138883256778800) (lf 1728691) (lf 1728691))) (node (node (lf 9961593105863866925062) (lf 13423370352) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8781505959783715618958) (lf 1144000075715706908) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1008927827197329564) (lf 990882087370981412) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 114852675792889672658419804)) (node (node (lf 837756402579759250) (lf 10604118046) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8120705081) (lf 1008911877164236864) (lf 8120705081) (lf 8120705081)) (node (lf 134706081079493) (lf 8707601871202370748430) (lf 134706081079493) (lf 134706081079493)) (lf 141304224555201)) (node (node (lf 123705863938201) (lf 14362214486) (lf 123705863938201) (lf 123705863938201)) (node (lf 96716463925156082222497824) (lf 140749501988992) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 68727060930605) (lf 8117306070738196004896) (lf 68727060930605) (lf 68727060930605)) (lf 3227973))) (node (node (node (lf 4630814725) (lf 1597552) (lf 4630814725) (lf 4630814725)) (node (lf 8560118009301034123400) (lf 8264916049926136627228) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 135254360342678) (lf 107761266884616) (lf 135254360342678) (lf 135254360342678)) (node (lf 16980549861) (lf 1071977664975962172) (lf 16980549861) (lf 16980549861))) (node (node (lf 12147990675) (lf 1117019164512288870) (lf 12147990675) (lf 12147990675)) (node (lf 97318524526761) (lf 1008916278968844328) (lf 97318524526761) (lf 97318524526761)) (node (lf 140202833862815) (lf 120955675050044) (lf 140202833862815) (lf 140202833862815)) (lf 70927023726687)) (node (node (lf 10805813389) (lf 136350717116456) (lf 10805813389) (lf 10805813389)) (node (lf 94905178124558541550665754) (lf 9150548947436481200212) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1108016365787996386) (lf 120955809267726) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3326217)) (node (node (lf 55528894308389) (lf 139654620758136) (lf 55528894308389) (lf 55528894308389)) (node (lf 1614019) (lf 16577822828) (lf 1614019) (lf 1614019)) (node (lf 62129856897071) (lf 8560172043696106668064) (lf 62129856897071) (lf 62129856897071)) (lf 3293533))) (node (node (node (lf 10134560903) (lf 1135014318951071772) (lf 10134560903) (lf 10134560903)) (node (lf 59926672416805) (lf 8412553052910864777244) (lf 59926672416805) (lf 59926672416805)) (node (lf 6376104027) (lf 8781650052977196253192) (lf 6376104027) (lf 6376104027)) (node (lf 8121131113) (lf 127558113624156) (lf 8121131113) (lf 8121131113))) (node (node (lf 2080579607) (lf 13423018008) (lf 2080579607) (lf 2080579607)) (node (lf 1466515) (lf 9150620980841263448104) (lf 1466515) (lf 1466515)) (node (lf 15101321437) (lf 1044956069225103452) (lf 15101321437) (lf 15101321437)) (lf 2105473)) (node (node (lf 105014166282395) (lf 105565196386356) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723839311917) (lf 1144052852273938544) (lf 68723839311917) (lf 68723839311917)) (node (lf 13282160193960349040680) (lf 7231916395095520575514) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3195173)) (node (node (lf 125906229502117) (lf 9371702677753190219800) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638012041) (lf 738667313829806088) (lf 15638012041) (lf 15638012041)) (node (lf 62129856946281) (lf 8781650066171335786528) (lf 62129856946281) (lf 62129856946281)) (lf 3244397))) (node (node (node (lf 756688309476966532) (lf 1026927929504596020) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11879702695) (lf 8412670146501176623132) (lf 11879702695) (lf 11879702695)) (node (lf 68725987057693) (lf 1062934183850901530) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599019) (lf 8707908158857985982556) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805780631) (lf 123155772080156) (lf 10805780631) (lf 10805780631)) (node (lf 1466535) (lf 8265096202707324796972) (lf 1466535) (lf 1466535)) (node (lf 59930430971973) (lf 6051252710184853962766) (lf 59930430971973) (lf 59930430971973)) (lf 70926621089889)) (node (node (lf 1318945) (lf 136352327729216) (lf 1318945) (lf 1318945)) (node (lf 12953575599) (lf 135801498337328) (lf 12953575599) (lf 12953575599)) (node (lf 1925227) (lf 120956614574106) (lf 1925227) (lf 1925227)) (lf 3359031)) (node (node (lf 11745419427) (lf 8265105198911463276568) (lf 11745419427) (lf 11745419427)) (node (lf 1958095) (lf 8190993954647226564616) (lf 1958095) (lf 1958095)) (node (lf 811091) (lf 122056797306916) (lf 811091) (lf 811091)) (lf 3473785)))) (node (node (node (node (lf 1335429) (lf 13087604776) (lf 1335429) (lf 1335429)) (node (lf 97318121808009) (lf 6862945485923151052828) (lf 97318121808009) (lf 97318121808009)) (node (lf 14832804051) (lf 8191093033839028895752) (lf 14832804051) (lf 14832804051)) (node (lf 8121131109) (lf 8781695110963702595632) (lf 8121131109) (lf 8121131109))) (node (node (lf 113260302033030) (lf 1135023667417153620) (lf 113260302033030) (lf 113260302033030)) (node (lf 35737416622121) (lf 7822176178857304195102) (lf 35737416622121) (lf 35737416622121)) (node (lf 1826911) (lf 1071946880663797796) (lf 1826911) (lf 1826911)) (lf 141304224768221)) (node (node (lf 1286173) (lf 94569274638376) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 1116998268758130752) (lf 12953526453) (lf 12953526453)) (node (lf 9003074085041039229124) (lf 8560081961807954444302) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 9482770506747171569856)) (node (node (lf 1008894837821505688) (lf 136354475212896) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197744801) (lf 1112485875318915098) (lf 141300197744801) (lf 141300197744801)) (node (lf 13429788193594314407980) (lf 9445471644047699640352) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3162443))) (node (node (node (lf 13221568645) (lf 878288798956634136) (lf 13221568645) (lf 13221568645)) (node (lf 15772016813) (lf 9371720694350722990108) (lf 15772016813) (lf 15772016813)) (node (lf 5839167513) (lf 8781532959386884407304) (lf 5839167513) (lf 5839167513)) (node (lf 16443547829) (lf 127556503011396) (lf 16443547829) (lf 16443547829))) (node (node (lf 14295474329) (lf 138551552344176) (lf 14295474329) (lf 14295474329)) (node (lf 864788446912544936) (lf 7896161319033439420456) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 9371954918371161129118) (lf 990899679557025860) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304358985967)) (node (node (lf 1302559) (lf 13423181868) (lf 1302559) (lf 1302559)) (node (lf 1126004372998078618) (lf 1144037459111051360) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1108016365720846502) (lf 130851414065166) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3260687)) (node (node (lf 88255274414891845003001860) (lf 6862891440528599253016) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1459221260487139394) (lf 17181892736) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 110621361578709332567834702) (lf 120957017227296) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3277151))) (node (node (node (lf 747680011046158471) (lf 878307491728326696) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 11879686285) (lf 7822284264148849655836) (lf 11879686285) (lf 11879686285)) (node (lf 14832853203) (lf 9445795890026731372552) (lf 14832853203) (lf 14832853203)) (node (lf 136905641238713) (lf 127558247841886) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10268893319) (lf 10201464856) (lf 10268893319) (lf 10268893319)) (node (lf 11363716797751741530148) (lf 1134999473396514856) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 17248821469) (lf 1062971567246245982) (lf 17248821469) (lf 17248821469)) (lf 70927023841345)) (node (node (lf 87421577519247) (lf 116560715481146) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570745373) (lf 98415417982984) (lf 68723570745373) (lf 68723570745373)) (node (lf 128108608659625) (lf 8560081968405024210970) (lf 128108608659625) (lf 128108608659625)) (lf 3408169)) (node (node (lf 8412490009117514285188) (lf 9150359763266782461976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12175328519692063621130) (lf 990868892963012616) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 62129856913457) (lf 9445795903220870905888) (lf 62129856913457) (lf 62129856913457)) (lf 3162479))) (node (node (node (lf 900812294652502150) (lf 1135014320561684532) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 97318524477583) (lf 9150593952646429409308) (lf 97318524477583) (lf 97318524477583)) (node (lf 12839492374438441861148) (lf 87970325954592) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114816731) (lf 9445795936206219739228) (lf 17114816731) (lf 17114816731))) (node (node (lf 12416458905) (lf 136349911810076) (lf 12416458905) (lf 12416458905)) (node (lf 2023615) (lf 109962840637486) (lf 2023615) (lf 2023615)) (node (lf 107598678076773038304280612) (lf 87970459942926) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 116061638510497148659695712)) (node (node (lf 35736342732825) (lf 15436677222) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819325087) (lf 135802840514628) (lf 12819325087) (lf 12819325087)) (node (lf 16040960235) (lf 8191345245313766752282) (lf 16040960235) (lf 16040960235)) (lf 3359035)) (node (node (lf 15503515783) (lf 1008889886931681304) (lf 15503515783) (lf 15503515783)) (node (lf 16040714383) (lf 6493947543058389352456) (lf 16040714383) (lf 16040714383)) (node (lf 2056437) (lf 11811651632) (lf 2056437) (lf 2056437)) (lf 3375485)))) (node (node (node (node (lf 1597575) (lf 13087752250) (lf 1597575) (lf 1597575)) (node (lf 101716705222793) (lf 756690506821730332) (lf 101716705222793) (lf 101716705222793)) (node (lf 16443482325) (lf 96766150443016) (lf 16443482325) (lf 16443482325)) (node (lf 8389566549) (lf 1153029265336860732) (lf 8389566549) (lf 8389566549))) (node (node (lf 1237139) (lf 123158389456992) (lf 1237139) (lf 1237139)) (node (lf 62125695672361) (lf 8264916051025648255006) (lf 62125695672361) (lf 62125695672361)) (node (lf 69825364418591) (lf 11812306992) (lf 69825364418591) (lf 69825364418591)) (lf 139104664527069)) (node (node (lf 51131384602653) (lf 105564391079976) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953526441) (lf 116561655234644) (lf 12953526441) (lf 12953526441)) (node (lf 9003074083391570215076) (lf 990869989521588238) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3318163)) (node (node (lf 1335331) (lf 15301738596) (lf 1335331) (lf 1335331)) (node (lf 141300197630113) (lf 12013928496) (lf 141300197630113) (lf 141300197630113)) (node (lf 139104127590573) (lf 8560081971703559094304) (lf 139104127590573) (lf 139104127590573)) (lf 3342667))) (node (node (node (lf 1351813) (lf 1116999920173121560) (lf 1351813) (lf 1351813)) (node (lf 15772115119) (lf 6862999529118679597084) (lf 15772115119) (lf 15772115119)) (node (lf 8120967253) (lf 130851011411976) (lf 8120967253) (lf 8120967253)) (node (lf 1040503) (lf 8191345268403510935620) (lf 1040503) (lf 1040503))) (node (node (lf 12147990661) (lf 1144050653250650179) (lf 12147990661) (lf 12147990661)) (node (lf 105564995961000) (lf 9150548923247225389096) (lf 105564995961000) (lf 105564995961000)) (node (lf 70925010329693) (lf 1153029266142658628) (lf 70925010329693) (lf 70925010329693)) (lf 141304358756543)) (node (node (lf 34636831121423) (lf 138550008840236) (lf 34636831121423) (lf 34636831121423)) (node (lf 33539064504365) (lf 9150621013826612281444) (lf 33539064504365) (lf 33539064504365)) (node (lf 57731273498665) (lf 8781695092272004923406) (lf 57731273498665) (lf 57731273498665)) (lf 3195163)) (node (node (lf 125905424130211) (lf 9297861658262689251352) (lf 125905424130211) (lf 125905424130211)) (node (lf 125908377215173) (lf 1112519964609069148) (lf 125908377215173) (lf 125908377215173)) (node (lf 140203773452463) (lf 130852622024736) (lf 140203773452463) (lf 140203773452463)) (lf 3457381))) (node (node (node (lf 1188972292462395396) (lf 1116999921246863400) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 15906218125) (lf 9298023790048298139676) (lf 15906218125) (lf 15906218125)) (node (lf 16846151899) (lf 738675010679635994) (lf 16846151899) (lf 16846151899)) (node (lf 1153058410315284664) (lf 129757942218856) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10671546503) (lf 86871887822876) (lf 10671546503) (lf 10671546503)) (node (lf 516135) (lf 9297969755648862617644) (lf 516135) (lf 516135)) (node (lf 6913040483) (lf 1153049057351958632) (lf 6913040483) (lf 6913040483)) (lf 70927023743073)) (node (node (lf 122606218043535) (lf 138550948364346) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592315) (lf 16577003528) (lf 4362592315) (lf 4362592315)) (node (lf 136904835899561) (lf 10335256602) (lf 136904835899561) (lf 136904835899561)) (lf 3244337)) (node (node (lf 1368103) (lf 837753101091291160) (lf 1368103) (lf 1368103)) (node (lf 1794243) (lf 1071933686255829000) (lf 1794243) (lf 1794243)) (node (lf 70926084186161) (lf 8707655926492527198244) (lf 70926084186161) (lf 70926084186161)) (lf 3482023))) (node (node (node (lf 94568470126724) (lf 107214866874426) (lf 94568470126724) (lf 94568470126724)) (node (lf 131403519221903) (lf 9150611967044938924060) (lf 131403519221903) (lf 131403519221903)) (node (lf 139103322218715) (lf 1044923083876270112) (lf 139103322218715) (lf 139103322218715)) (lf 9372081034554964132026)) (node (node (lf 32437673631771) (lf 94568603549726) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361316282518) (lf 9298023806540972556346) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 130307497681093) (lf 8707583856803861233678) (lf 130307497681093) (lf 130307497681093)) (lf 141304359002361)) (node (node (lf 10625756967207516225564) (lf 117661971955796) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325151) (lf 135804451127388) (lf 17114325151) (lf 17114325151)) (node (lf 16040943843) (lf 8781650062872800903194) (lf 16040943843) (lf 16040943843)) (lf 3277117)) (node (node (lf 26940786647049) (lf 9150620972045170425880) (lf 26940786647049) (lf 26940786647049)) (node (lf 1687752) (lf 8117261021547782684680) (lf 1687752) (lf 1687752)) (node (lf 2056439) (lf 8707746005082144538672) (lf 2056439) (lf 2056439)) (lf 3539325))))) (node (node (node (node (node (lf 286725) (lf 3473791) (lf 286725) (lf 286725)) (node (lf 89464347826477860678582280) (lf 9372080980121890029592) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14698586323) (lf 720650711196762120) (lf 14698586323) (lf 14698586323)) (node (lf 2056371) (lf 130853695766576) (lf 2056371) (lf 2056371))) (node (node (lf 1171471) (lf 107215269527616) (lf 1171471) (lf 1171471)) (node (lf 16040452239) (lf 9371981903129110954012) (lf 16040452239) (lf 16040452239)) (node (lf 123709890928797) (lf 90169349210148) (lf 123709890928797) (lf 123709890928797)) (lf 70926889492541)) (node (node (lf 120409073885339) (lf 117658348077086) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120639541) (lf 963880284305670208) (lf 8120639541) (lf 8120639541)) (node (lf 134705812644037) (lf 90169483231246) (lf 134705812644037) (lf 134705812644037)) (lf 141304358772929)) (node (node (lf 123705863954585) (lf 139652204838996) (lf 123705863954585) (lf 123705863954585)) (node (lf 70922862567457) (lf 129754385711212) (lf 70922862567457) (lf 70922862567457)) (node (lf 1941613) (lf 738678303845810208) (lf 1941613) (lf 1941613)) (lf 3547567))) (node (node (node (lf 1089541) (lf 15302418532) (lf 1089541) (lf 1089541)) (node (lf 8560118009301034123428) (lf 7084324429206577840156) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 122609976631447) (lf 9127297032) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712114405) (lf 15972810812) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537345171) (lf 1135032463510175844) (lf 10537345171) (lf 10537345171)) (node (lf 11216124835161333678124) (lf 1116979577060458526) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 123710025195679) (lf 1071953477733564464) (lf 123710025195679) (lf 123710025195679)) (lf 1139548161054703836)) (node (node (lf 10537361549) (lf 125355600674856) (lf 10537361549) (lf 10537361549)) (node (lf 16711622809) (lf 136352864600176) (lf 16711622809) (lf 16711622809)) (node (lf 13208400238713586335782) (lf 8560172033800502018062) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3227913)) (node (node (lf 1368227) (lf 16912449648) (lf 1368227) (lf 1368227)) (node (lf 9445602264933327044768) (lf 16577495108) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 138554371768492) (lf 107762877497376) (lf 138554371768492) (lf 138554371768492)) (lf 3195229))) (node (node (node (lf 1543626759) (lf 963877533110681628) (lf 1543626759) (lf 1543626759)) (node (lf 128655344124066) (lf 7822257242551085383708) (lf 128655344124066) (lf 128655344124066)) (node (lf 1549304248285167640) (lf 9445723832432693313544) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 2023655) (lf 8560289157077627813956) (lf 2023655) (lf 2023655))) (node (node (lf 954862087250788484) (lf 92369177608216) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1482931) (lf 1026913081534218280) (lf 1482931) (lf 1482931)) (node (lf 6510321697) (lf 15973056622) (lf 6510321697) (lf 6510321697)) (lf 9445881521099733975230)) (node (node (lf 52231030431759) (lf 11677859886) (lf 52231030431759) (lf 52231030431759)) (node (lf 35738221977645) (lf 1117019159479058534) (lf 35738221977645) (lf 35738221977645)) (node (lf 62129454227497) (lf 8117306067439661121562) (lf 62129454227497) (lf 62129454227497)) (lf 3244321)) (node (node (lf 125906229469349) (lf 8486258962213521129496) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638012101) (lf 1112519965414375528) (lf 15638012101) (lf 15638012101)) (node (lf 1144045712696787118) (lf 8781641058972081029152) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3309929))) (node (node (node (lf 110511187370119) (lf 1135014320024813612) (lf 110511187370119) (lf 110511187370119)) (node (lf 1062946280693858444) (lf 109961632677916) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1810525) (lf 990876589812842522) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 8560289170271767347292) (lf 8389615675) (lf 8389615675))) (node (node (lf 18143619768329) (lf 13423050780) (lf 18143619768329) (lf 18143619768329)) (node (lf 1515671) (lf 109962706419756) (lf 1515671) (lf 1515671)) (node (lf 15504007331) (lf 7231817309306648477710) (lf 15504007331) (lf 15504007331)) (lf 70926889590849)) (node (node (lf 8191210140627843104910) (lf 123158187999296) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341883) (lf 135800021942298) (lf 8523341883) (lf 8523341883)) (node (lf 1049465172316979368) (lf 8191237158922709663770) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3391797)) (node (node (lf 11745435815) (lf 8265096191712208519192) (lf 11745435815) (lf 11745435815)) (node (lf 6375989263) (lf 7231763262812585050120) (lf 6375989263) (lf 6375989263)) (node (lf 13577380161132188991536) (lf 8191237164420267802660) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3408249)))) (node (node (node (node (lf 548883) (lf 13087473688) (lf 548883) (lf 548883)) (node (lf 128104984289447) (lf 8412426952121298173980) (lf 128104984289447) (lf 128104984289447)) (node (lf 1744981) (lf 6493992579054663139336) (lf 1744981) (lf 1744981)) (node (lf 9224480056518695862450) (lf 8707854091473201627184) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9961593105864873598986) (lf 138551888470140) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1450033) (lf 9298275991627431346204) (lf 1450033) (lf 1450033)) (node (lf 1135030266232520860) (lf 999889286625738788) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 114852675792889672658419772)) (node (node (lf 981871590655615122) (lf 136350046027806) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3825541145) (lf 9150593972437638709312) (lf 3825541145) (lf 3825541145)) (node (lf 134706081079461) (lf 8781388847497343172622) (lf 134706081079461) (lf 134706081079461)) (lf 141303956119745)) (node (node (lf 123708011454621) (lf 136353804124246) (lf 123708011454621) (lf 123708011454621)) (node (lf 96718788228421268288241712) (lf 140754065391744) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 68726792429613) (lf 8560027928508030550048) (lf 68726792429613) (lf 68726792429613)) (lf 3260741))) (node (node (node (lf 9463472261) (lf 16644595832) (lf 9463472261) (lf 9463472261)) (node (lf 8560118009301034107016) (lf 774704905331245084) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 135254830145686) (lf 8117450172732132589576) (lf 135254830145686) (lf 135254830145686)) (node (lf 16980549845) (lf 1071984262045827132) (lf 16980549845) (lf 16980549845))) (node (node (lf 14295474323) (lf 1135033563021803622) (lf 14295474323) (lf 14295474323)) (node (lf 106114751783085) (lf 1026930677478359080) (lf 106114751783085) (lf 106114751783085)) (node (lf 9371954918371161194702) (lf 127552744915004) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 115457138711704186634747966)) (node (node (lf 14832378013) (lf 138549740404776) (lf 14832378013) (lf 14832378013)) (node (lf 11585104751532957909018) (lf 9150593983432754987092) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9076870068535266394278) (lf 122055320911886) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3162383)) (node (node (lf 88253503491431971867082756) (lf 139654889193596) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1728707) (lf 15973376110) (lf 1728707) (lf 1728707)) (node (lf 69826572574767) (lf 8707745996286051516448) (lf 69826572574767) (lf 69826572574767)) (lf 3342685))) (node (node (node (lf 11208302727) (lf 963877533244899358) (lf 11208302727) (lf 11208302727)) (node (lf 59927477755949) (lf 837755300114546716) (lf 59927477755949) (lf 59927477755949)) (node (lf 6241869851) (lf 8707908112678497615880) (lf 6241869851) (lf 6241869851)) (node (lf 8658034793) (lf 129757136912476) (lf 8658034793) (lf 8658034793))) (node (node (lf 5838725143) (lf 116558433779736) (lf 5838725143) (lf 5838725143)) (node (lf 1482805) (lf 9298194933431208296488) (lf 1482805) (lf 1482805)) (node (lf 141302345490653) (lf 1062970467734618204) (lf 141302345490653) (lf 141302345490653)) (lf 70927023841401)) (node (node (lf 122606352326811) (lf 12080513076) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723839311901) (lf 135799082385416) (lf 68723839311901) (lf 68723839311901)) (node (lf 13282196226605860028456) (lf 96767358402586) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3227941)) (node (node (lf 125906229436549) (lf 7822194189957278826520) (lf 125906229436549) (lf 125906229436549)) (node (lf 127556839309448) (lf 76974941241352) (lf 127556839309448) (lf 127556839309448)) (node (lf 70926084202605) (lf 8707908125872637149216) (lf 70926084202605) (lf 70926084202605)) (lf 3260781))) (node (node (node (lf 900803497552822404) (lf 1035935128759353396) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12819243183) (lf 9298113862040845713436) (lf 12819243183) (lf 12819243183)) (node (lf 68725718556701) (lf 1071941383105658906) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599003) (lf 8781695135152958406748) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893321) (lf 125354795368476) (lf 10268893321) (lf 10268893321)) (node (lf 1466519) (lf 9150539918246993887276) (lf 1466519) (lf 1466519)) (node (lf 59930430971941) (lf 6493974567954688507918) (lf 59930430971941) (lf 59930430971941)) (lf 70926621089857)) (node (node (lf 53328528793629) (lf 138551351017536) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575583) (lf 12013633596) (lf 12953575583) (lf 12953575583)) (node (lf 7449976939) (lf 122056126218266) (lf 7449976939) (lf 7449976939)) (lf 3408183)) (node (node (lf 15503515811) (lf 9150548914451132366872) (lf 15503515811) (lf 15503515811)) (node (lf 1695887) (lf 8559928836122088685576) (lf 1695887) (lf 1695887)) (node (lf 811059) (lf 127554355527716) (lf 811059) (lf 811059)) (lf 3539321)))) (node (node (node (node (lf 1597573) (lf 13087637548) (lf 1597573) (lf 1597573)) (node (lf 128104984289445) (lf 900812294920142876) (lf 128104984289445) (lf 128104984289445)) (node (lf 14295916741) (lf 8707601867903835865096) (lf 14295916741) (lf 14295916741)) (node (lf 8121131093) (lf 13153894460) (lf 8121131093) (lf 8121131093))) (node (node (lf 113261375774854) (lf 1035945575126450262) (lf 113261375774854) (lf 113261375774854)) (node (lf 62125695688745) (lf 756691606333358110) (lf 62125695688745) (lf 62125695688745)) (node (lf 69825498701911) (lf 1153011673956614180) (lf 69825498701911) (lf 69825498701911)) (lf 139105067180253)) (node (node (lf 33537319477275) (lf 95668786282536) (lf 33537319477275) (lf 33537319477275)) (node (lf 12416622761) (lf 1135012667536048192) (lf 12416622761) (lf 12416622761)) (node (lf 9003074085041039229092) (lf 8707655914397899292686) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 1157564759124213952)) (node (node (lf 1008911880453079196) (lf 138553498501216) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115288670369) (lf 16577200160) (lf 106115288670369) (lf 106115288670369)) (node (lf 13429788191944845590572) (lf 7231916398394055458848) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3195211))) (node (node (node (lf 1155205) (lf 963877532842246168) (lf 1155205) (lf 1155205)) (node (lf 12550774947) (lf 6862972507520915324956) (lf 12550774947) (lf 12550774947)) (node (lf 8120967255) (lf 120955406614536) (lf 8120967255) (lf 8120967255)) (node (lf 16443416757) (lf 129755526299716) (lf 16443416757) (lf 16443416757))) (node (node (lf 12147957893) (lf 139651063988336) (lf 12147957893) (lf 12147957893)) (node (lf 864788446912544936) (lf 8265096200508301541416) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 9371954918370892693662) (lf 999906878811783236) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304358985919)) (node (node (lf 18144022454287) (lf 125355869110316) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738222026805) (lf 9372063005305799114848) (lf 35738222026805) (lf 35738222026805)) (node (lf 1908841) (lf 8560280120191559106574) (lf 1908841) (lf 1908841)) (lf 3293455)) (node (node (lf 88255274414894044227608580) (lf 7084252369413516525592) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1459212463387459588) (lf 1112516666074136668) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 110620845065368920025317422) (lf 122056528871456) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3318163))) (node (node (node (lf 1122313) (lf 1026927928699289640) (lf 1122313) (lf 1122313)) (node (lf 15906250925) (lf 8265006121918684200988) (lf 15906250925) (lf 15906250925)) (node (lf 16846135515) (lf 9530605582) (lf 16846135515) (lf 16846135515)) (node (lf 141303956185273) (lf 129757271130206) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14429659287) (lf 136349643374616) (lf 14429659287) (lf 14429659287)) (node (lf 12416622757) (lf 1144006672785473576) (lf 12416622757) (lf 12416622757)) (node (lf 15101304993) (lf 1153043559793819742) (lf 15101304993) (lf 15101304993)) (lf 70927023808625)) (node (node (lf 105014032031887) (lf 123157785346106) (lf 105014032031887) (lf 105014032031887)) (node (lf 95507501207548606221221916) (lf 135798813327368) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 136904835915977) (lf 8707655920994969059354) (lf 136904835915977) (lf 136904835915977)) (lf 3457321)) (node (node (lf 8412526037914533249156) (lf 8264925054926368129048) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1695939) (lf 999876092217769992) (lf 1695939) (lf 1695939)) (node (lf 70926084202545) (lf 9445804910420125663264) (lf 70926084202545) (lf 70926084202545)) (lf 3285391))) (node (node (node (lf 900812294652502148) (lf 1144021519816441908) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 131403519221927) (lf 9298167905236374257692) (lf 131403519221927) (lf 131403519221927)) (node (lf 12839492372788973043740) (lf 882793497290637344) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17114816699) (lf 9445777922907221852254) (lf 17114816699) (lf 17114816699))) (node (node (lf 12416393353) (lf 138548935098396) (lf 12416393353) (lf 12416393353)) (node (lf 1368215) (lf 7084387492795500675124) (lf 1368215) (lf 1368215)) (node (lf 130307766132963) (lf 8117288046444081840142) (lf 130307766132963) (lf 130307766132963)) (lf 116061638510497148122693696)) (node (node (lf 53330676293657) (lf 1638512) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325179) (lf 1466508) (lf 17114325179) (lf 17114325179)) (node (lf 15906726115) (lf 8707854079378573721626) (lf 15906726115) (lf 15906726115)) (lf 3391803)) (node (node (lf 8486285992611741450374) (lf 9150593950447406153752) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15101190345) (lf 693629113432489992) (lf 15101190345) (lf 15101190345)) (node (lf 2007267) (lf 107763951239216) (lf 2007267) (lf 2007267)) (lf 3391869)))) (node (node (node (node (lf 1335443) (lf 13087801408) (lf 1335443) (lf 1335443)) (node (lf 128105521225897) (lf 9150341751067296202780) (lf 128105521225897) (lf 128105521225897)) (node (lf 16443416773) (lf 8117360100739585015816) (lf 16443416773) (lf 16443416773)) (node (lf 8389566517) (lf 14764703804) (lf 8389566517) (lf 8389566517))) (node (node (lf 1269907) (lf 1135030264486920288) (lf 1269907) (lf 1269907)) (node (lf 62126769446957) (lf 8412490003615593103390) (lf 62126769446957) (lf 62126769446957)) (node (lf 105785658228184424664186958) (lf 990888684440748080) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 9445872513900345131228)) (node (node (lf 10478164998020239958042) (lf 13423149096) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12953526425) (lf 1117009269243183188) (lf 12953526425) (lf 12953526425)) (node (lf 9003074085041038983332) (lf 1044913185855340558) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3547567)) (node (node (lf 2617548835) (lf 136354743648356) (lf 2617548835) (lf 2617548835)) (node (lf 869299194036617376) (lf 16577331248) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 138554371817700) (lf 8707655924293503942688) (lf 138554371817700) (lf 138554371817700)) (lf 3424599))) (node (node (node (lf 1613957) (lf 878300893853155356) (lf 1613957) (lf 1613957)) (node (lf 102266259734690) (lf 7084360458003596869660) (lf 102266259734690) (lf 102266259734690)) (node (lf 6510256153) (lf 8191345235418162102280) (lf 6510256153) (lf 6510256153)) (node (lf 974951) (lf 8560280149878373056580) (lf 974951) (lf 974951))) (node (node (lf 14295670941) (lf 1144052852273938499) (lf 14295670941) (lf 14295670941)) (node (lf 105564995944616) (lf 1008898683024703528) (lf 105564995944616) (lf 105564995944616)) (node (lf 53332690051105) (lf 14765097052) (lf 53332690051105) (lf 53332690051105)) (lf 140204578824415)) (node (node (lf 52229017165839) (lf 139649520484396) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570860085) (lf 9298194966416557129828) (lf 68723570860085) (lf 68723570860085)) (node (lf 66528037642343) (lf 7231844337501482516506) (lf 66528037642343) (lf 66528037642343)) (lf 3277083)) (node (node (lf 99517413499043) (lf 900812294651707416) (lf 99517413499043) (lf 99517413499043)) (node (lf 954873085387358340) (lf 1112516666208354398) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 140203773255855) (lf 140748226822176) (lf 140203773255855) (lf 140203773255855)) (lf 3359079))) (node (node (node (lf 9740061028098481635332) (lf 1135014319756378152) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 97318390243469) (lf 963880281889751068) (lf 97318390243469) (lf 97318390243469)) (node (lf 14967070875) (lf 792718206208180250) (lf 14967070875) (lf 14967070875)) (node (lf 1121531563521933496) (lf 130857453863016) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14429708439) (lf 92369446043676) (lf 14429708439) (lf 14429708439)) (node (lf 93696104730989123072213014) (lf 7084387488397454164012) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15504023779) (lf 1153051256375214188) (lf 15504023779) (lf 15504023779)) (lf 70927023743041)) (node (node (lf 122608365592719) (lf 139650460008506) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362592303) (lf 1071955126732570632) (lf 4362592303) (lf 4362592303)) (node (lf 128108474212521) (lf 990876586591354906) (lf 128108474212521) (lf 128108474212521)) (lf 3260721)) (node (node (lf 3154452519) (lf 900825488791437336) (lf 3154452519) (lf 3154452519)) (node (lf 1925315) (lf 1152998479548645384) (lf 1925315) (lf 1925315)) (node (lf 70926084153393) (lf 882795691481989156) (lf 70926084153393) (lf 70926084153393)) (lf 3359091))) (node (node (node (lf 10470137988) (lf 1144021520219095098) (lf 10470137988) (lf 10470137988)) (node (lf 11745419407) (lf 9298185919634883772444) (lf 11745419407) (lf 11745419407)) (node (lf 123709890977949) (lf 1062937482385784864) (lf 123709890977949) (lf 123709890977949)) (lf 2072701)) (node (node (lf 85232590831888008332066826) (lf 95668115193886) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515577) (lf 8486457139288823463994) (lf 1515577) (lf 1515577)) (node (lf 125909316706469) (lf 8781370833098833657870) (lf 125909316706469) (lf 125909316706469)) (lf 141304359002337)) (node (node (lf 10625756967207516225560) (lf 123159530176596) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1581121) (lf 122057804316766) (lf 1581121) (lf 1581121)) (node (lf 16846282987) (lf 8781695098869074690074) (lf 16846282987) (lf 16846282987)) (lf 3350935)) (node (node (lf 57727649128485) (lf 1116976278525575192) (lf 57727649128485) (lf 57727649128485)) (node (lf 1835214) (lf 8707556831907562078216) (lf 1835214) (lf 1835214)) (node (lf 2023651) (lf 120958090969136) (lf 2023651) (lf 2023651)) (lf 3359103))))) (node (node (node (node (node (lf 548869) (lf 3539327) (lf 548869) (lf 548869)) (node (lf 97318121824421) (lf 6862900449926877265948) (lf 97318121824421) (lf 97318121824421)) (node (lf 14698602707) (lf 87970057289736) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 140749300564016) (lf 1859795) (lf 1859795))) (node (node (lf 9961448981879698046982) (lf 1116999922857476160) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 131403384938639) (lf 1116978477548830748) (lf 131403384938639) (lf 131403384938639)) (node (lf 139103053717661) (lf 882795696313892900) (lf 139103053717661) (lf 139103053717661)) (lf 70926889361469)) (node (node (lf 102815008776339) (lf 123155906297886) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362543145) (lf 109964048597056) (lf 4362543145) (lf 4362543145)) (node (lf 134705812644005) (lf 8191093037137563779086) (lf 134705812644005) (lf 134705812644005)) (lf 141304224751841)) (node (node (lf 123708011454623) (lf 123159664394326) (lf 123708011454623) (lf 123708011454623)) (node (lf 35737953509409) (lf 135805524869228) (lf 35737953509409) (lf 35737953509409)) (node (lf 68727060930661) (lf 7231862355198526914592) (lf 68727060930661) (lf 68727060930661)) (lf 3178821))) (node (node (node (lf 2483101701) (lf 15436636262) (lf 2483101701) (lf 2483101701)) (node (lf 8560081976655523119240) (lf 900814493943431196) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 135254830145746) (lf 990866690986704904) (lf 135254830145746) (lf 135254830145746)) (node (lf 16712114389) (lf 17180917820) (lf 16712114389) (lf 16712114389))) (node (node (lf 12147957907) (lf 1144039662764933220) (lf 12147957907) (lf 12147957907)) (node (lf 11216124835161333678120) (lf 7822257249148155150376) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 140202833862871) (lf 107761535320124) (lf 140202833862871) (lf 140202833862871)) (lf 1153060609204256988)) (node (node (lf 14832345243) (lf 126455112319016) (lf 14832345243) (lf 14832345243)) (node (lf 1531963) (lf 139651399532656) (lf 1531963) (lf 1531963)) (node (lf 131407277777123) (lf 8707745986390446866446) (lf 131407277777123) (lf 131407277777123)) (lf 3260681)) (node (node (lf 1859747) (lf 17046683760) (lf 1859747) (lf 1859747)) (node (lf 1153027619828400288) (lf 1044942877702815812) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1957999) (lf 8117450185926272122912) (lf 1957999) (lf 1957999)) (lf 3244381))) (node (node (node (lf 2617368583) (lf 1008913529384468508) (lf 2617368583) (lf 2617368583)) (node (lf 1417261) (lf 7896044218846057807900) (lf 1417261) (lf 1417261)) (node (lf 1549304248956256280) (lf 8560289124092278980616) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2023639) (lf 8707863109667572662340) (lf 2023639) (lf 2023639))) (node (node (lf 954862087519223940) (lf 98966247473176) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1532083) (lf 9150611973642008690728) (lf 1532083) (lf 1532083)) (node (lf 70925010313249) (lf 17181016192) (lf 70925010313249) (lf 70925010313249)) (lf 9445881518900173848766)) (node (node (lf 88521357615255) (lf 138550143057966) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738221977629) (lf 1135043453861691504) (lf 35738221977629) (lf 35738221977629)) (node (lf 66527500738601) (lf 8707601877799440515098) (lf 66527500738601) (lf 66527500738601)) (lf 3277089)) (node (node (lf 125905424130181) (lf 756688307798474776) (lf 125905424130181) (lf 125905424130181)) (node (lf 13490495625) (lf 1112519965682810988) (lf 13490495625) (lf 13490495625)) (node (lf 1144045712428351662) (lf 9445723845626832846880) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3178861))) (node (node (node (lf 92919001325701) (lf 107214061568046) (lf 92919001325701) (lf 92919001325701)) (node (lf 1433647) (lf 1117002669220626460) (lf 1433647) (lf 1433647)) (node (lf 68725987057749) (lf 999883789067599898) (lf 68725987057749) (lf 68725987057749)) (node (lf 8523833403) (lf 8707863122861712195676) (lf 8523833403) (lf 8523833403))) (node (node (lf 2214797321) (lf 116558702215196) (lf 2214797321) (lf 2214797321)) (node (lf 2023609) (lf 1117002670294368300) (lf 2023609) (lf 2023609)) (node (lf 8634112179769926238370) (lf 8559982882616152113166) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70926889525313)) (node (node (lf 8191210140627843072142) (lf 125357211287616) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341871) (lf 98417029251104) (lf 8523341871) (lf 8523341871)) (node (lf 1117020816129196200) (lf 8707745992987516633114) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3424565)) (node (node (lf 11342766215) (lf 9150539907251877609496) (lf 11342766215) (lf 11342766215)) (node (lf 7449731087) (lf 78074452492296) (lf 7449731087) (lf 7449731087)) (node (lf 1007733) (lf 8707745998485074772004) (lf 1007733) (lf 1007733)) (lf 3424633)))) (node (node (node (node (lf 1106053) (lf 13087506460) (lf 1106053) (lf 1106053)) (node (lf 128104447402121) (lf 9297870667660967264284) (lf 128104447402121) (lf 128104447402121)) (node (lf 6241820741) (lf 738665109706276872) (lf 6241820741) (lf 6241820741)) (node (lf 2007157) (lf 8781641067768174051376) (lf 2007157) (lf 2007157))) (node (node (lf 96217938911367) (lf 139651400097918) (lf 96217938911367) (lf 96217938911367)) (node (lf 26941189365801) (lf 9372080982320913285148) (lf 26941189365801) (lf 26941189365801)) (node (lf 1135028616763703452) (lf 1044925282899525668) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 114852675792889672658288700)) (node (node (lf 981886983818403986) (lf 138549069316126) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120639529) (lf 9371954901322555981888) (lf 8120639529) (lf 8120639529)) (node (lf 130307497435301) (lf 7231916388498450808846) (lf 130307497435301) (lf 130307497435301)) (lf 1157564759124410592)) (node (node (lf 123708011454617) (lf 139652339056726) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691323553) (lf 990890333842407438) (lf 106115691323553) (lf 106115691323553)) (node (lf 13429788193594314408036) (lf 8707601881097975398432) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3293509))) (node (node (node (lf 1122437) (lf 16913031292) (lf 1122437) (lf 1122437)) (node (lf 11745468579) (lf 9150359765465805717532) (lf 11745468579) (lf 11745468579)) (node (lf 6510272597) (lf 8191237149027105013768) (lf 6510272597) (lf 6510272597)) (node (lf 16980549813) (lf 120959433146436) (lf 16980549813) (lf 16980549813))) (node (node (lf 10537345157) (lf 1144040762276560998) (lf 10537345157) (lf 10537345157)) (node (lf 106114751783081) (lf 109962437984296) (lf 106114751783081) (lf 106114751783081)) (node (lf 8265145767599913156766) (lf 129751768203324) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 115457138711704186634616894)) (node (node (lf 14832345229) (lf 139649252048936) (lf 14832345229) (lf 14832345229)) (node (lf 12819325083) (lf 9150593984532266614870) (lf 12819325083) (lf 12819325083)) (node (lf 1108013067185963174) (lf 127552879132686) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3211535)) (node (node (lf 88255274414894044227608610) (lf 6346382606463792283672) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1859779) (lf 16577839214) (lf 1859779) (lf 1859779)) (node (lf 69826438324327) (lf 8781532972581023940640) (lf 69826438324327) (lf 69826438324327)) (lf 3162463))) (node (node (node (lf 10134610055) (lf 107212987826206) (lf 10134610055) (lf 10134610055)) (node (lf 59927477723173) (lf 9150422815860589019164) (lf 59927477723173) (lf 59927477723173)) (node (lf 6376087579) (lf 8781695088973470040072) (lf 6376087579) (lf 6376087579)) (node (lf 8121032761) (lf 130856648556636) (lf 8121032761) (lf 8121032761))) (node (node (lf 10268893331) (lf 117657945423896) (lf 10268893331) (lf 10268893331)) (node (lf 93091568025198314593337380) (lf 9371981909726180720680) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 17248821471) (lf 1071977666989375580) (lf 17248821471) (lf 17248821471)) (lf 70927023841393)) (node (node (lf 88521357582479) (lf 138550545711156) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570810925) (lf 806222407751811080) (lf 68723570810925) (lf 68723570810925)) (node (lf 136904835916005) (lf 8117360110635189665818) (lf 136904835916005) (lf 136904835916005)) (lf 3309861)) (node (node (lf 6641602578041397330052) (lf 7895981166252251250712) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 745551) (lf 882782501905924104) (lf 745551) (lf 745551)) (node (lf 62129856946225) (lf 9445777888822361391136) (lf 62129856946225) (lf 62129856946225)) (lf 3309933))) (node (node (node (lf 900812293645844612) (lf 107214464221236) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11879702671) (lf 8265105201110486532124) (lf 11879702671) (lf 11879702671)) (node (lf 12839492374438441861204) (lf 738678309214519328) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980598971) (lf 9445777921807710224476) (lf 16980598971) (lf 16980598971))) (node (node (lf 88520954929289) (lf 126454307012636) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564839) (lf 9150548925446248644652) (lf 1564839) (lf 1564839)) (node (lf 57731139018789) (lf 720654009731645454) (lf 57731139018789) (lf 57731139018789)) (lf 70926620958785)) (node (node (lf 35736342749209) (lf 139650862661696) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114341567) (lf 16577036348) (lf 17114341567) (lf 17114341567)) (node (lf 7449960547) (lf 129752707727386) (lf 7449960547) (lf 7449960547)) (lf 3424567)) (node (node (lf 11745419399) (lf 9371909843336049639448) (lf 11745419399) (lf 11745419399)) (node (lf 16040845519) (lf 8707502788712033533960) (lf 16040845519) (lf 16040845519)) (node (lf 111830139851395718072385586) (lf 8707854084876131860516) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 13087653934) (lf 1204359) (lf 1204359)) (node (lf 101716168319113) (lf 8412471988117571960860) (lf 101716168319113) (lf 101716168319113)) (node (lf 134705007206597) (lf 8781388844198808289288) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131061) (lf 990899676335603772) (lf 8121131061) (lf 8121131061))) (node (node (lf 113261375897743) (lf 117660831318102) (lf 113261375897743) (lf 113261375897743)) (node (lf 62126769446959) (lf 7084324430306089467934) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332690001951) (lf 96766418976816) (lf 53332690001951) (lf 53332690001951)) (lf 141304224719085)) (node (node (lf 51129505521691) (lf 98967321215016) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416622745) (lf 9298276011418640646208) (lf 12416622745) (lf 12416622745)) (node (lf 8707908163813707907236) (lf 882783596854083598) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 1157564758855778496)) (node (node (lf 1008911880453079192) (lf 139653010145376) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197695665) (lf 1112516662047604768) (lf 141300197695665) (lf 141300197695665)) (node (lf 13429788193594314358828) (lf 96767761055776) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3244363))) (node (node (node (lf 11074117765) (lf 1035935126880305176) (lf 11074117765) (lf 11074117765)) (node (lf 15772115117) (lf 900815593455075356) (lf 15772115117) (lf 15772115117)) (node (lf 6510272537) (lf 122054918258696) (lf 6510272537) (lf 6510272537)) (node (lf 9298276040562678857908) (lf 130855037943876) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14295441541) (lf 1135043453861691459) (lf 14295441541) (lf 14295441541)) (node (lf 97318457409704) (lf 9150539916047970631720) (lf 97318457409704) (lf 97318457409704)) (node (lf 1843297) (lf 1062957273595084868) (lf 1843297) (lf 1843297)) (lf 141304358887647)) (node (node (lf 52229017165851) (lf 11543642156) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738222026797) (lf 9372081019704308629600) (lf 35738222026797) (lf 35738222026797)) (node (lf 62129454243941) (lf 9445723835731228196878) (lf 62129454243941) (lf 62129454243941)) (lf 3326223)) (node (node (lf 95119098552483) (lf 8264843990133075312664) (lf 95119098552483) (lf 95119098552483)) (node (lf 1459221259480481796) (lf 1062970466325332060) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 110621361578709332567638062) (lf 127554087092256) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3375461))) (node (node (node (lf 9740061028098481635332) (lf 1035935127954047016) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11611185293) (lf 864776897878818844) (lf 11611185293) (lf 11611185293)) (node (lf 14832853147) (lf 990869992743075854) (lf 14832853147) (lf 14832853147)) (node (lf 1153058410315284712) (lf 130856782774366) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10671546515) (lf 138548666662936) (lf 10671546515) (lf 10671546515)) (node (lf 16443154597) (lf 6862999537914772619308) (lf 16443154597) (lf 16443154597)) (node (lf 17248821409) (lf 1062977064804384872) (lf 17248821409) (lf 17248821409)) (lf 70927023808609)) (node (node (lf 122606218076303) (lf 12483166266) (lf 122606218076303) (lf 122606218076303)) (node (lf 95509714830349899516968988) (lf 882803942382665736) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 128108608430249) (lf 8781442897289941483546) (lf 128108608430249) (lf 128108608430249)) (lf 3178801)) (node (node (lf 8412526040113556504708) (lf 810731503327019032) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1794255) (lf 1044912088491556872) (lf 1794255) (lf 1794255)) (node (lf 70926084186217) (lf 96768029491236) (lf 70926084186217) (lf 70926084186217)) (lf 3441009))) (node (node (node (lf 122891) (lf 878307492936286266) (lf 122891) (lf 122891)) (node (lf 105015240155279) (lf 9371954881531346681884) (lf 105015240155279) (lf 105015240155279)) (node (lf 12839492374438441811996) (lf 10738565152) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16846250171) (lf 8781713150650979549278) (lf 16846250171) (lf 16846250171))) (node (node (lf 101715631349897) (lf 139648446742556) (lf 101715631349897) (lf 101715631349897)) (node (lf 2023591) (lf 9297996781644673400884) (lf 2023591) (lf 2023591)) (node (lf 128108474425541) (lf 8191075022739054264334) (lf 128108474425541) (lf 128108474425541)) (lf 116061638510494949099438144)) (node (node (lf 10625612834976808796184) (lf 16644636792) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12819226783) (lf 2023564) (lf 12819226783) (lf 12819226783)) (node (lf 16846266603) (lf 8781641055673546145818) (lf 16846266603) (lf 16846266603)) (lf 3522875)) (node (node (lf 1384489) (lf 9371954879332323426328) (lf 1384489) (lf 1384489)) (node (lf 15034073288) (lf 7231817306008113594376) (lf 15034073288) (lf 15034073288)) (node (lf 2007251) (lf 8117450194722365145136) (lf 2007251) (lf 2007251)) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 14228676692) (lf 1597587) (lf 1597587)) (node (lf 128104984289417) (lf 9297915703657241051164) (lf 128104984289417) (lf 128104984289417)) (node (lf 1098999269653364932) (lf 8707655911099364409352) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852564565) (lf 14898937916) (lf 7852564565) (lf 7852564565))) (node (node (lf 1728659) (lf 1035953271707844708) (lf 1728659) (lf 1728659)) (node (lf 62126769446953) (lf 1008916278297755678) (lf 62126769446953) (lf 62126769446953)) (node (lf 105785658228184424664121374) (lf 999895883695505456) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 1153060609606975724)) (node (node (lf 10805813403) (lf 116559507521576) (lf 10805813403) (lf 10805813403)) (node (lf 16711688377) (lf 1035953272043389028) (lf 16711688377) (lf 16711688377)) (node (lf 1892455) (lf 1071934784022216718) (lf 1892455) (lf 1892455)) (lf 3383707)) (node (node (lf 11208532131) (lf 15435956326) (lf 11208532131) (lf 11208532131)) (node (lf 1153027620231119024) (lf 1112516663121346608) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 130307833233580) (lf 882793492458733600) (lf 130307833233580) (lf 130307833233580)) (lf 3227993))) (node (node (node (lf 13221798021) (lf 878307490923020316) (lf 13221798021) (lf 13221798021)) (node (lf 128654538801314) (lf 9297969746852769595420) (lf 128654538801314) (lf 128654538801314)) (node (lf 8120868889) (lf 8560280116893024223240) (lf 8120868889) (lf 8120868889)) (node (lf 974935) (lf 8707854102468317904964) (lf 974935) (lf 974935))) (node (node (lf 810733705035399300) (lf 1144052856904466556) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 434227) (lf 9150593959243499175976) (lf 434227) (lf 434227)) (node (lf 8657838175) (lf 14899314782) (lf 8657838175) (lf 8657838175)) (lf 140204578824383)) (node (node (lf 52228882915351) (lf 102266258800686) (lf 52228882915351) (lf 52228882915351)) (node (lf 33539064438813) (lf 9371981942711529554020) (lf 33539064438813) (lf 33539064438813)) (node (lf 62129454243881) (lf 87971265249306) (lf 62129454243881) (lf 62129454243881)) (lf 3522845)) (node (node (lf 125906229436579) (lf 7822176175558769311768) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026930679425286276) (lf 1112518865231642718) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1144045712696983758) (lf 8191345248612301635616) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3408231))) (node (node (node (lf 1188972293469052934) (lf 1144021519011135528) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 130304007577765) (lf 1008916278163537948) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569883) (lf 84671791071258) (lf 14698569883) (lf 14698569883)) (node (lf 1153058410315186360) (lf 140753058660456) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14429642887) (lf 94568469331996) (lf 14429642887) (lf 14429642887)) (node (lf 1515699) (lf 9297996777246626889772) (lf 1515699) (lf 1515699)) (node (lf 15772459235) (lf 1153052355886841966) (lf 15772459235) (lf 15772459235)) (lf 70927023611969)) (node (node (lf 7010483411371519295630) (lf 13423345728) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362592287) (lf 1112519958971924488) (lf 4362592287) (lf 4362592287)) (node (lf 136904835670185) (lf 1044919782925107226) (lf 136904835670185) (lf 136904835670185)) (lf 3309873)) (node (node (lf 6912548903) (lf 8265006119719660945432) (lf 6912548903) (lf 6912548903)) (node (lf 1925339) (lf 6051171642093026263048) (lf 1925339) (lf 1925339)) (node (lf 13577380161132323242088) (lf 11006345252) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3391859))) (node (node (node (lf 11543879812) (lf 109964250579008) (lf 11543879812) (lf 11543879812)) (node (lf 16040452263) (lf 9371972895929856196636) (lf 16040452263) (lf 16040452263)) (node (lf 139103053766869) (lf 1071944681640542240) (lf 139103053766869) (lf 139103053766869)) (lf 70926889607277)) (node (node (lf 85232590957989897410068490) (lf 105563719991326) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362543157) (lf 9150539925943575281722) (lf 4362543157) (lf 4362543157)) (node (lf 134706081112293) (lf 6493992582353198022670) (lf 134706081112293) (lf 134706081112293)) (lf 141304359002305)) (node (node (lf 10625756967207516209176) (lf 14227996756) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738356162593) (lf 135804585345118) (lf 35738356162593) (lf 35738356162593)) (node (lf 1958123) (lf 9445777885523826507802) (lf 1958123) (lf 1958123)) (lf 3375425)) (node (node (lf 57727112224777) (lf 1134990677303492632) (lf 57727112224777) (lf 57727112224777)) (node (lf 1835208) (lf 8781343808202534502408) (lf 1835208) (lf 1835208)) (node (lf 2023635) (lf 122057602613296) (lf 2023635) (lf 2023635)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p24007 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xeac01f83be9c37385c3418e1a9d0b0b1c74247a98f521f543c64ff788a2122a7fac01701253fce664811918cd3fc633986c49fdf1a242c94fed85020bea7f5c31d1f6203e27f4c0491fcf00bc0354fe58c8e013c2164fd786da3f5c0b34333858e0dcc1994c6586da0e74172816298b3316408a811b18c9316663c811918b13f8e344896c9fc318042be852f0b913f7e4b789650dae25aa263c4c708e53f7616383329fb70a147ecc57f047d3f5e172839c8857191c2154fd58c1a3e8c1d783e09a933e046a44fd39eee05da7e8c38105493f3e07380589f9b160c3064fcb84ae3f260d082428f831fa43e04fc78afe09023b0c77d0ec13f1616a81ce9f87085c07a806a9f8300d4092809d018d3e7e142857f1f3d3efe7d3860c9f7b1f543934fbb87560f0a7dcc4c508e13ede1008fb581ce017a7adc1370982039c0bc406182ae3d6a02fc0610002017a7d9c3c507ed3ec6178839c9f5f10647d6c3ab1f593ba60688ee89f5b00f41e1479d8fd21e727d5c1a103a93ea63c487429f4f0ebc2c083e094af160c2c0860c937326e47748a568e731ce43f787409f4b0a147b847498efa1d22798c6471e613e8e2be857b0c193e861c0817a9f3f091400c80988cab0e6417d86550e313e760978f789f3713541fc4f99834e09127cbc6b70b893e5631186a49ef300dc7bc4f93875e18327c8c1a104793e3e0d081ce9f1b048403e47798fe21de27c5c31d07393e2626b83fc9f0f00647ae4f8583f632227c1c3ab078e3d127c0c2571dc53dae01b81a11ed53dfe26783fc9efb0124744477b8faa1dea7bdc24d19853de612b80829eef1f543a34f758afe3d461228f5104813dce3f887a49ee315fc2e24f6f9d8e11ca7b6c57f07c13dae12b81ce9ed311442594f6788a21adc26684b29ecb18b434f4f63823611ca7b0c09d0d4d3d7e02480929ebb15fc1224f5b813a3d6622e810c9eaf191c32184ac9eab06840114f5384f6025239ec7d50e793d460d082649e9f06841224071806601c27a6c5931e971f3c3d5439987260e6417d4f4985960b2401141ad83f606b27a3c28501291d7e3da875e9e8b00f420c83bc9e87053c0a882fa9e83077c4ec47cf8f6a1f3a25ac32101f112c625a83d7096112be1ec83df095d3cfe06c84289e27190c1ba8f128d8b190c3624f3d8cc618ec36785ad0d591cb639687ef0e411e6e3cd83d29e770c6405f4f2186de0e7a55dc64115751c963f087248cbf190432f47fd9e421ff23e4c7f10f913aa63208ea89e730c94754432b85820caa79bc2e505c2057a3ffc7ff0ff93cd6227814101f93cce17883a48f131fc43c44abb8abe2aea798c40308553cbe17a815e8f071e0c3c287fa8ecf1fa43b347738ffe1dca796c1e90a5d3cae27a860c9e53059416846598c82156c32c4f278c061a82792c3790b850b4615f82d09e47190c33486c09e431ffc3f147558fb61d5278fc7810fcf1fa43f34f1d8c561a8278dc7550fb61faa0b2c7650fc905860b082f102c93c663f887429e2f18bc350471d8e3a1e0a3eec6410c520c6432c471f8e3e1f742f74f1589ba14ba3b2c7f70ec93c4e33a86c48ed71c7c3b582dc8f7b1ffc3de47d98fb61f62788c60505f50e2e3bf838a9e1f0b1c32186750c190b6616282d89e1b1994194c2c106513c2e33486c29e1315e4783c1a1047d3c164e9843b13991a9e22b810c8d471a9c2f986a29e07190431289e69e0318ac3528eff8c0214524f7c6411dfd147631686a48a2f19044f743a78a2e17d428e43a3874e0b841d14eff8646189c32e4b33961e2ccc3768b349dfb0b84177822896272c4c5a386d316913bee0968419091505360a68ef9813a043277bc03900f93bd6382836f0d893bce190822a9de303e4777c12b1dd53bb60598eeb806a01f2774c31d030603e2773c39707220bea3e2c78f0a961c6e38d87c49dcb098c771c03700fd3b867668edf8f961e2e3f0878a9dbb00d4097807c9db70c7c32f4ed980720efa76bc64115752afe01c807e95770c8c32f47c38a9a1f243f887c293db17cc301841e845b097403f4227844e0b8c11649e7864619724f2c9e513ce27b421789f4956f0c9432f49ef864a19724f5c9eb15762afc2178ab693d727ac55c8431156927ae21a843b156527964f189eb086227924f1c4350876278a4f4ca0313de10c44f44ed583e213742964ed38c4a195a768c5d91d953b3e13885c29d9b0ea42758029076d3b2e27585909d930c4c1d04ec78faa1ea2762c3a909e200ac1db4ec3804e07fc02d4ec18af20f8275fc57307c13af60d3860c9d77096c2cf4eb981e202fa75bc78f0e9f1ed43a74eb588b21832759c5730b3d3ac6134808a9d5f0fb41fd4ead88ba0f82755c0131d453aa6311865a9d4f096c03f408b80ee022a752c3ed1d413a8e129807e9d4309bc04a4e9f8032004c74ec21f00dd3a6e037806d0642089274cc31d07491f7e3fb87de9d2f173c2c84e9585ba1d8c3ff876a9d270fac1fd4e918fde1cb2747c0ef05f53a363f787389d171cec3f8872e8e9b1f843a64e8987da0252057c0a5015e008a743c64503d20bea742c3750cea0cca2ddc6430b762d160f8853295973a145a2854515953a1629b853b15a13a0e29b8b249d0307a42964e7f8a6e136c2794e7d81aa10a2106c21d041a0bea73dc2ff066a0e324ecc4db0a450c2617f830913b1) (q (ReplayFast.packedGroup 6 0x19d41ba86c2a1e70dcc087426184c201fa878c4fb0a161832877c72f0f923a5a876d06f011243ae39b87aca1d3160c1f050e7826a03ca860c043218143962268fb9881e3ee2871c4f11d2d438617d80f51fd1437e06e842c9d2f15b474b50dd80923a82110c20f0441436e3158514a1b3114476050d787c61dba139c09304e602527f6c27d1fd943560ad815d05f509ce1bb827288131024215506f897a41ba869c12721a3027408750cf88a21222212c425081543360df8022a1970b840b150c9826e113c07e50c7809e014417d50c5807e118422f8fa51f7540360aa900c8e73113409a80fd0e7205e239ec44d026a1cf407e50c381ea406a860c13d0982022485fc179217b3ddc39950bb8e423a44044c3e5027a0222819c1a120653ab62b98eaca1730c5c07c4e8381ce3a0a85bc57f1d5942d625d846ea167098c01b8082a163096c04150af8e5a016a856c1a709cd41a63149068a157140481d50a986360892853c26b047d18d605f8635018142960248f4787e63d1a851c31505b142863269030a13f02fc060863505b142760788f88a137069c28c50998d32168284bc2670a3e170a84ac71b0a99424e805860d0aee0f82848c28504891ec63c987b0a11f0eac1f0508d84aa167a845c03d077d422681f872d00ad41a618c865a819341a404540c38192004406150878af2095411f508588be18327fdc7bf0f6a13ca34ac59d0d361a548058ffb0c19420e0a4903ca10315e42cf507f8a1e3eba83ec21b00d541ee34c859ca0f3098455f50778086016a83ac7190e2e19a4364507386ea19d43644f2b89fe3caa838c093009e0bea81fc3e7207d41be22584709d1f03dc747504d88964132836c5030b3d41ae05983bca0d3099c784506786e23f7275ec10508be118475e82428b47142c2d1862d1f75419631686a0a0c700a43c58fe684bb00dc12e807aa0c316443e5878b076d417e33c8332a0bb0bec82dc0d701b6008a82cce9101111cf639e87330111415e34185db0b2d415600b806ca023094c808454b89da152a756c3ef1d59414e7ee8f98a0a30ef4827c6310a29413625c8470a097009c0fd805aa09340d41db5047818218cc0e5831705b1411680d806aa087094c03d504184a62afa81fc0431d613cd60d18f34832f0e6c0cb503d823e3be281bc6030855408e13780969fcf103c1da4807882a18323bbc777100d164e2c98fe187a211ca4f1c11f13c53e9627e85110c1903be077821a9f3f00ec81b400d9d1a113407e800d0edd3e26018821300d53dfe1c790229ecf03c47f34f4184de0aea079c043011103ae07580f305f53cd627c852709cd3a0e02180589cf70f6411f49e3813a03024ecc45308aa13f430647e982821fa4405c009011116de2b682690b6d086e105821b05f51fde1f98f9e8feb17ec7f047f187d63e223f7c3ef1efd1fa603c8f348fc318f47a047db8882278a328c63d13b1149631e85248a4718f429143b587520ed21dcc3a907710ece1d483b2876f0ea41db432d85820cb2211c63f084518e631c86508d5f18ec35746b18c761ac2356c63b0d5903fe03c80fe8fab14e474140fd80f203f2046c07701190b3e15f82ce85a70afc169408780ee021a044c07701111f4e1ad8e7a8f0b0fcc7d2477d87de3d9a3bbc7850eed1cfe3c2873e85bb1fa416e47378efa1cda3c9c7f10f251d2e3f8874a8f771f6c3dd47b98fee1fd23dac7f70f711dd63fb87748f5f1ed440547a18faa1e823cfc7e10f3d1dbe3f7876e8f331fbc3e947978fde1eba1e9c79907a51e563cb83d28f271e541e9476f8f260f4a16ec76f05b940ee01983be9e73190479c4f3d86ce3cf2796c6451e593cfe2048f3e9e17190c78546598646196278ac6451e293bd63218ef4956f190455b4ed38c823b4a76dc6411db5279e32089e69dab191476a46c18c861b02184c30b06111b2632186c88d87190c361440b875a102a32ec6410cb9195e32086568d8f190c363465b8c82196a297c6450a5d2d163228b448a671914299452b8c8a14aa740c6451d0114b6322852c8a63191429844e7875e139a1e0c3ab07810efe1d583be9cfb191c73e44278c8e109a214c647085110b6323842c87870eac1e1428787e60a1a7afc3ed1ebd3c2612c8f089e07156c7814ed987563b623d9c7d50f6508d600e8235021d40e61288f06a06f0bec07982d5017d40d63c48722a06709440e943c3807e105c28883c2a0631aac5a4500b88aa402a817c64d134540b6136832f1f3140ae12881cea0530f5c245427384e60bea813c4f70a0a18327a9c3f31ea5409609680f10331408e1ca901aa04300ec0e9501f8cde090a80ec0770e461cbc02c808901c604cc0c9501b8096013417d5019876e3b7c2c85017805a01f280acca709d632b27a2c3ab1e891cae3be872a80eb087c039c073001e01d2809c62b0d3d40462bf8271047d1f7e26983fc8edb1a2423945ef81ce13140bf41d985ba17bc3ef876c83a3076400981d0850f01441438094a01f0c5405f500d82a60bea805c4530c194026351896ca00f3d2c2ca422184420bea3b8c2dd0f0a1dc27cac7151f2a1c5a39dc7f10e753ef602f87479f7a1d1a7ccc5811f313c660bf87a59e321e92802c5690ace137429943bd87560ef2801cc7318be045c65550018402017a7ffc1c3044d3ff61c4868312d93fee1d683e09ff3) (ReplayFast.packedGroup 6 0x48761e583faa43700c410c81a10a06074a90cc65b0bea189490bc5330ac94856192865aa427096c8d25211821a0f5c049520f881e4132906c0a70045482e23d83e08113010c044506d84be15e48364f93875a3e4a85dc04321763f3a030c12500c148263138656a40f3dcc3e4847107a21642902c2271251480e02b800b036148061e28e92a3ff0eac7b64509878a14247fc51fd8b8617041bd857d09561b120a6c45d0299417e1e28501077d0426084905ea217442c1db408184a602028fdc09d022147e61f483fca3ef0f147a251f58806109a8f9c3c707f5435e22590d6a3e30f1c74951ef807a0ef2845c3c521151fd63fa8fdca3730fa48dc40db80923d7c06d8f7c8eef060c8c445c786ca199c19487770d5917062e383d90b8105968f3816521ed16f604e810a8b7316e42de83e0a28709c48a151ed8cca1a3a801c6190cca161c3464c5998b2400a328c1e10b5619428f5c30f0c713c363b98f0ca2530c1c2a486170dda44a28a7c627229d47a630885490c710b4630e82d0a3cf185c16751e58626478e31782d89d531c2418f8ea8a3c3188c32b51df86f21b1a357c6630d5d477608b8086a3b70de489a42dd8c52476a022c045008e0b728edc3190cb9476618c862905b1475e1d691869047208c01151d58df63aa28e9c31f0e063c8206dc37700da01bc06d80f503ca0bea8e8c6270a2d473e55b8ed700e5473655d8ab700d5472e046911905491bd61c186870de947261248fd0a15f42bc81f51c79d0a12c28e2c1251dd5470e0928082a383039c02b51bfa07e09a48de4ae787ca2b9a8ded119054546ee1c085ee9de30c8477882f5044546e626883f8a36f14e449545c98afe17228dac32f047941661ee80229cf7094c73d4059a0b201628d9c0f100e546c604e903d08be1a9c31a841f018125e63558978a35f094c07e51ad806240ca8d5c52b0a6218047cc8fa705de11747ee51a9805a3a8a8d3c4dd0a554696016807e81fb00d403f4087826a05ec3a187410e763a440468087079e002407e51a38142051c08651a182363e828cfc21305791dc616083630ee13f2612c8fc8a33b15cc8998ff107c1466e28182631d6539ee137807f001e004c73d8094a333113408b80fc8edb046c25e844b0ed9465e26583f8876b0ed43d4846ea32b1e9c8c9c78b076546468b6816695e300e47dd4aeb95e210fc575518f9f5609928c6c0291d05462e26484bf1b91462618e83a0a30f0354215518585e20b8407c47b58f6a1f92474c8f311ce10c4474518387d20fe2684c8f3087623aa573c14101e52b9612b807e95c7120c316869c95c312ac1bd86c695bf2b7c6818d0909d6342a56fcadf09de13c469c4adf9a4e13b469240b7816e02a40114add9f4a2b6e01f8fba80b7010c82c805a95b32b94571854315cd2b5e56b8ae115b60cd456f4ad795ae2b7419e8ad895af0ce41a48ad6a30308044f5517f9d0a1712067c0d3019e008a8bed01b004545ee4928549133509fe13f828305f545e627b8527215945de09684908fd33a3474883e50fd145d627a900aa2e7010c5e8517181b2008a0d3c2c9034e402a596cb2d192d32be6428caf22df09246484c8f991e13c466b516d86ee0dcc7ae516b8c4e1972642c24b049a321287bc61721ed45a63f387d69503150454051678ee61fca888c3df07ae2e6632286430b7d2cbe0218c1a965b093c6414b2b807602fa594c3db05da014c7a449e589d613b45cc47db93ca1f6c594843708662cb2594cb2b087a2cba3edc43f0fb610e45944ab18aa23c52557c03b018603041629110955b2ab45578b210a8e2c92557c5450a922c8a556caaf1562150c556516587d60fda405c80b01f9036e06d80d100d9458e08980bea2c33ddc0bc515f9d8e11da8aec6ab093d456e12d91598af2090a8abc7a908e945562079153876a1ea4238507d81e200bc1c78395213e406c04d907ca2a30524049514f8abe279a77ac669094e3bd28a6c0231e9207ac17d466b8cd619b41f0514b86ce1ab28a4c00f0032075a144c289228f054404b43c19e0627bc1e051458e2e1c5431189e6a28715fc81c514189aa0ff289fc3691fb944f60c683a0a277198c356513982020cca89bc5730b4144d633486c4a26711441f783e0895f09440d083df08ae1154783824304da3f72116c37b0d9100de01b822c895b0f6425784ad06f61b0a898c5730b3943ce8798ef88ea7080c3a984f2a25f0f7c2cf47538f6a1d4a896c3df091544ae0278ee6a25318e478f838ca24f00d40978082900f1074403512588ba049477c5059a0b21c82891c3d322433b1c237414d823e053288fc6410ac544761cd82bca23711343c951199d221d5a75bceb7076d40661d484eb0bb2406288bc45d02cd3f9e0148fe6a22b1e241da51138f961f44392874d0ec206c4154800b02e6015a823c039208d430631990c0a12315fc848511181360bea3a7c1fb076e1e3c3c8874f0e5606c4887c00b00b544363378fdca1f3103c87c510b9d6e06c2884c029220f103c882cfb90f520ed2881c15b012543a622d90e8a203116c22c90f0a1ff00ac27883b8a1fb3ee43d187a71d1a1e2c07e80030769411e04e8fc1208e020a860c1cb05b142ae07390c087930f2485550fb84d2023287cd0f907693ac61f38eb0a1f31ea483750f7860a18e287ac48d091618b4335860c86eb))) (q (ReplayFast.packedGroup 6 0x424e0608317018d13fe27f90928df3193437c49f182364bba4eac9d50b5627c28bac4ff22e94bee04e8130a5f315e484752f782ae47ea97acf23164d131e2268117098d4bce0ab9022a55f1a0c95752f1861e080a977c68908ed4bb60928ef6a5d70eac0198f48a5d33bdc017806d016642b2468c43911a14b9e00687a2a58f0f6484c510380660f1c06d40d581aa10b25b2c3f122052d8e5b28b6305f5421e1379086a45f00c49634c7b995a045463d4f278bee3c9a870d22f21c14b9606881629e2317ec78851f9899e47e2971c413013e0302970c631083e181c28c52dfa22e043a103c211040e0bea8dac26d23694b768a681ef05f5407e80f9066a5b709542d052d9879a0ffa96bc4cb23f141f61ef848e9f1303c47c4907ca4330ffc96484d31d26486480252d581ce36e2969c3e500b13fde2658ff6a5a303b48224fcf8e563f3a2ffc5ff083d45f63558ad4a2bb0f9c227814122b9137e1d881cf84a2084c01892c7235a06840e78fc50c66144c2fe83af0c02137c833823f013a09b48be50c3805e01bc8618072a59f4b1c15b82bd06d63b9c8c452cd84a209b415b52cb85f609d415d827986de171213ac27504f14b2632286410acd4b1e16282c9039d3b3e2bf8ece84f309e417d52c584de4a92961c3cd07f54b062678dbea51b0b1494652bf8e4a48aa95ec2711eb93dc61388f70a5771c1c83452b98d523f7c36c86df1325496e2f885fb0c86496a199c27b1eba1e1433a8332a0eb41d48a289e70be61b22830c56d09d6172c8305285a1ae4a1295bc21505793e7e08f8f9ea56b13c42758deca45b173491652b384de0ada1dbc4f1076d0f4e1e992b19d8e11d28d6c21323593e267bf8f88a55f15b42e6858ea55b135424652ab8ada172c2c740598086016288ac3eb2281407688a901ca5530f5c1fd52a787963a4a952c251056d46ce1e591b29f3f02747cf52a384a2090a03ac3cb01e201d2950c4e920654a7e26a9141025a40a238bc6410c861c5a94ec3cd25314a6e1e5929989ae0ffa94bc1ef22994a561ea83fc898f1a0c26345b38c7618f42d94fcd805e036a1fbc4d307ed3e661228f991f99433e26590ce8fef3a143fb526f813649ba0d1c3af0346008a949c1f10a614a463fe86aca51f160c11f528d86260bea090c1211f194a2e8ab8ec4a50f103c9435289881e113408c8689250f455c7f352858f0e3f9a941c09f083d48467a585968243003c0088149024248420c8c093002e02fc1898190a5030b54061527f849a1a242cb527d84423a3c039527b8d1204642394f0b8dfe3c2a92ac36b073d0ede1db8edf0b29443e2b690d69e331a2492a476d897a1db408d8f18a21700a476284f1049607ec3c8910b0e56443a93cc44d22111d767bb875ca4ef25a44d3927586de1b1a8afd15f0f1949ce09b844f093d49c679f860ca4df02740b1526d8f123f9a935c12f091549a63c8872b1f69164e12686890236164a933c12f091d434609290d09ff7136c7fd8522a4b71a9438845c987e6190c32282850b9146662b685cf24b52cae07a8b2a9d1b000c7469198a20b103c22681172209499641c88b10872225a92ec4f12215363627884eb1b1905961a4816481430284011525b805613c412590608413085c10482fa9f87496c7e1925ca4c7034417d4b2b85aa2caa7e8c24d1fa14986011809b1fd9041e076809b01c1024604a83d507b20fc401182450122035c083525f826e496287ec40f089a045c87e525da45e058a92dc0310092056c92d4fc3806201247e1900c9f8b00c410b8fc4a4b73f0c17d5259822a3e827f7c24d1fdd493e226924ea4af176c1c4924920ad49560bf87a508ed494e3929202a4a349242cb524f822e11c2926c457091d492e3e78594a49349241544f4d8eda1a247a652498f921d628fdc45d23f5491e1b981628b2313c41258590a1eb43d41f0524586da0e72083c373020e058a921c11b097a1db43d28fa0a1a7115c8695241809200c47a450cd80920f320e6c1cd219926664cc899b247f14f44ce5103809e440a91ec3df0b4109ce0288272a47709dc04b44038806107a7f4c0f11fd142362bc908ca4730b2c163810e9feb0fb48a046a78af21672091c12302923fd435352378342419a842c4612109419e1219067047d48d63268446a46718cc16c50718be6180428c4f439e8641c206ec64701ba0bea88fc645223d0b0e15b82b9063608a20d9c2c3057e06ca75bc57904863f2484d41b39d6e06ca918c3ed243948be0768fe8a45b1aac4d350dd87da4372885c02b221546c608f91b08e7b045c39e4ebd87be3af239cc1170e71003603c800ca2530a7c8945047a08e2bc2915c0291f9d16de2e785b69d3b0f2c74e41ad804e06b20b2c30502c947a637091e896530bac594513d862644f290dc25924353a7e1e58e9e8eef0db43bb46518a6e19428f3c30523cd45e62c0917885130fcc14447e18a761f827e4c5791f9142b601c83bc9e7f16048564f358af63cd2745c6471e7d1966312865881ff3a2c07f49ad935625bc37289aca43f0fa490f522986d60a2a913c21900e5278e01780f113c53c9679285bea44b052c1c781949d0313742a98e80a44700e40414f61824e3d82910c3c7207506b616182bf03593ce63838f38a1c7092c87140efa44201b4077806ea44301340258e8f043601ca90fc4d107f9) (q (ReplayFast.packedGroup 6 0x282e5b48b7b02362dba214c3690342063c0c1818905ae29c42148a0b14de282459b928d1ef22dfa59bce1f0172063c0c191770312117c89f866f1ef2332459b937508d12cde4238a75213e1a240f78f0919a529be05a831706d229bc9468f11227e3e345bb4a778d562cda537c0b9031e060c8bb81890342117c89f86770cde3de453b8cbd0b4229ba53bcf7904b232f4537ca6f18d64dcc62f4a6f823232a222fc2f705ae0b1477c83db0cf2117c537909f0c1a072c0f98f3e94e305345389037227d29c60a691c694df0f6c1ef909f03de3c1a508cef907ae0ff2505c369058a190c74286751fb24a347c98231046e4dc484f44298312060c2144a099412282c537849b14ed282e24c849714e128265058a09092a28428bbcf6122ee19bc89f5377814e02d405c909f1046207c8eb842f10414dd623388e6a6e71a24234c8f5130611a44ca5371802e07cc08683d708ba170c83944298852180c2038ef9227d3f661b48313058a190c839928d034a09fc7ec5267839a48ca906c317058a0bec0f381e3213f02d490647fd83ce1ff2807c0730022403c84f45998b321a8a7d9c4cf1f65166e22883ab025e3ebc20c859b0916499c266866b20254b4e09e92d2a4d7106493546578cae3b4c311859c8027004c808536f827a43ea7e3c2711f8d4dae0e093508ffb078c01146b18c26150c31c43678b5a1b541b386390ffa1ac27f2c6710d813afe0f2828a84830fcc75f41b59fca024a0d7c579048100160da8005035d4d9633c9066a5633bb4856519587560f326d5d36b1b553dbe2a293649dff17cc77f46078c0e180423145959ee61f242ca4d8da5621f3259cc3b11b1a4dac6e64ac9881e465423b43b79d8a0edc3c683d11edd0ede01583b6958f1c3426c4ac58a7e2b1a561cac316722b1429c8ac89673151c2a08b38a2cf459c31c4ac38a9214f42a18ac2a6db45a431c536ba6d6363c2778daca6d713ac2768d86a6d316a49b44e8b8b4e2d12216ce8b0046037c21653698d5a178c9b3c7d910094d960d58deca6c70bbc1708222a25f3bbc6de47398f963a5a0bcc1170e7204d400181790e8e3a0a880d101225d4d862b983ef211d4d7e2e285bf03e214ba9aec1171eb543c601e90f1077d4d6e8c292e486531dcc194535988c2117c8135357824a3de29aacf131eb94d4e3e087d6a2cf45a42f147838dce0ce41c6878320050cae8b3832aa6a30c548f1534f858a0c5417d434f869e0d0457a4f9986623e62794c3d707b219ea30bc6171e5243da78fc38d1e3e43da57bc33706960d1457b52a385c60bd407c4c979c46321464b51ff83f608046f64b1d885e2c720c0c1812489411e09290468b6f0f9c2db50f387d647fa1b2c09d21e50ca61b28328a2074bac88151e983424a8a083c04b020d100e313840288130c3c8f440d981b210228a9c67107c13a3609a84c5081e11347dc91531d1a1e8a9a6c415204d0026004922aa13f01cc008909f038202fa9a5c28705123d0a9a4c4cf1c3d05660ac832f23f513fe27a84fea2573d4c143912a8a2b181c28a5347849606c29a2c3eb07f94d0e2df8f251fe14d0601c905ea4db40fc936872ea67f095c8d2533d8712389a99dc9ed20c94ce61e283faa66f3b4c9048faca66b0f148b253338e5a4002998c3ed1e8e15fc142801900360f8404b81091eb94076021901ca1f70f9c87d4fd39fa61cca091c3ed0245428e0dc90a2a0ab1a0c3448e268023004482a532f853e244a996c64d16494c4683480be9923352c6fc81411a1d2c7621a8b1c9697004400b806e962f0064009806e962726b458b8b1316964c4258bc6d50dba1b3c58b4b4b8dda1b643728b4a8c170bb43058428991f323c27584ef192146f68de808aa57f4afc39841918126025c00781ef01d606447a1532b8702472a994c4e915e1166e57892230b36123a993c13322494c9608990b1806a42c2095c035025642c2991ce911d614c86306841508154c7e1e391b88b0315e42c08514a63b15b42e78feea637173c7e8519787d2465a98cc1131dd53f3e7f3802900863f3c3c8531789d23eb298ad101211d497e260925e9fc3096c07e44e583da139429745959fc21652930c1a124c14c4e18f86251eab1c3432d4b35831e46241d1836b056d059637281649657027459585ff163227b4018901b166a02e407682fb0412067c0ea80230c623e4a59ac09d0bfe2c644f686351f263d522ffc5f10bfd2c6630585f9083d2c3e2879220961b2c3c58c8b0d0dba2cd258cc6db0de22c62587c6ed0dd61b5458740d381a2034c04953118d9a25b2987c3ed0fbd4c3604a837701250ca63338328895312a425183e08e9f00ac3a7473d808604d439e800300b14c2e1f683fca613189c32d49159252246c14b8914a60f0dbc1b4867aa60b0b1c1658149023e042a848c5f90c160b14165841f018d3ae60178eb89f2f0fbc7cb49278a7a152449342c985920b1c848511980ce018c01145018a021672150d11905414c0e0818130a5df039c46252bd85be0bb416282cb25dd254617582e905920b1c11e82430afe0a2a4a5c94b12a20cf44b6515b85920b1c8ad523985920b1c95e511785d20bb416382cb0216445c91c522f84be48ba129c253224d456616482c704aa4562980c251245f084c91752eb80924baa97fca5b067a290297ec2df05da03e2977c0f9017d) (ReplayFast.packedGroup 6 0x122e17b82f316f62d8c08c8b6e839b0c5c507866d246606fc319810b09f217ec053850302260ab405c84910d3e0e6c24585670399122e1ed848a89f30bcc08982ad01720c5c0c7840b2312097484f870b14160f6c247410b862e283c3368633246613e40df81c9022602e4162810b20160adc1b5928d03de427c7c9848b091e1a4c59a410b941e0c5c3369233037e042a508c11719c5042e05381c9022607d418b82c5056e0dac946810b03de063c9bb4a0f8392044c0fa80b9062e0b1410a9351043e0b644cc80b50be2124403d8a0f041919b60e482c5223e19b42b191d9204241a40cf8ee68cdb28440e4c113017207240c78eeb0cda261e81491408cdb0c5c86081f5045207240c7838f03060e6c33682b120d228a44c3811916f628746654987862e31a44c38b62945308a45b78cad143b4a344c3c563252a16c2336c1130b79159e03280f88393044c05c81c90ace3bac62c848f07b607242b38113055a08a405c8317092226642059017213e3a7c53c4567822602e4926815f822607d418b82c5014e3bac5078a0b02be4a320e4c11303ea0c5c31791e304be029c0e490d3021e118435241c982260c5c8f1825d037a07242b3825f039618bc158822901720b1453c8c59223e122c89683db0cda402c34f84e70b623b9a2b3c113055a08a40fa83171332102c38587770b7a3a7453c415f8b7a043c0c18a1d02bd0ab611481f501720c5c156862f0c5218cc058856721a63b744c388e4943328a4522834114d9261e248818f14f215a410f80f88acf0ffc1568633016a02c431485f103ea0b142b385690562083403d8a0f11c9159e05880b5208608a40c780b1014e07d418b80f921ba057c2de8a7911c9086e10d90c2855b0c5c16c81f51f920c5c16c8a43073641a42b380b104ba0e3c05380b50452261c15682af14322e0c9464a19833e07bc0e981a3143207324c3c31705b207d45404567842a15a42b381cb1421126e4cb89870936241a540c2511f21284650882b694f331ec6344a658c82190c3874a6394c6386c7114a638d0e1a1471f4a5f95122a3436a8a8e9487290c18b8a5f23124b3416c4a5fa3120dac0fa831705b20ac47c84a43862e0b64521821301f1290e1148a4325922ea2521c2c50722430c85c410b84ba042a114c53505ba08a2085cc59021e042c50ec3d704e5286e5328a15108214fc2d88a6294330eac289499f94d2290c1a08a26924f249c4cf8a190a7a286a4cfc5491501249e50e8a870a7e2a0a0afc36d02bd14b650a854114c5102e032899886a7102c33d860c84eb190c1b7928c8453249c114852d056e0d4c0e5917b04e925ce05381a30a5d249e13a852d1422249c2a48541133d249e493892884eb14b44b98a1104ea082a508c36b0c8a07c4946427592e614b429a8317058a09d449589a30a7e268213ac64504ea3b520afc10b02bd283e1b6838f0b7a31624b9c1f5045225cc7c84999831e03e24b9c52d06a608a429a8317058a06f40e588a3155a082c32285b1213e0194297853100a615ec1f992ca8a5b08a410990b9045207141a98317058a0e3c743899886a708a40fa8353055e0ac40dc823c885313a4507842886a708a401d92a104510cfe0c783fc84530c5c16c85f50be202c48f291d9246614d40fa82c514224a34773836f14be091c114833f1f8e14b219fc35312e62c0453c8b3b167a2cfc19f8a5d8d9a389a4b9ca5d13390d4e1a98e2712e614ec8db49739342151c56686cd159d08a618b82d90bea47649198535045214bc03487d58faa2c8c58f853d16411f563ea897294bf0c5c8ec92330a6a297c158822900d22b6252fc31705b217d48ec92330a6a14bc1054a11862e029c05a91d9246607d450887fd0b62082a1a9ca5f06820d4c5098547149d297e52f833f143e151c5464a5f960614ec5544a5d8a822492085d2df021516c60f685b0942300841ee8a11055e0912508c20b03e20f740108244941f151c2a188588853216c45885451145082e5618acb16822b1459d41f586d210a418b82d90be24a342f981a5227e02c405a91e5246607d41ce81831f1a3be41ed83df213e07bc11f859d04c907d61b4831708520b642f8928d0be60694135913f0bea0b14507814d231203e4105901b213e07d41ee8f970a560f2c8614a0fa51a06940588a0f031e060c5084a0f81620c5c16280f92036437484f816707b63be22d8c1f3213d02460d2805101210ede08d824f0d120eda266c46d08d625f222fc6190b0e16c47fd4367861e0d9a214c31706d210a41ce81a104a2117c788826b251d117e18b836908520e740d080b108be283c0e284cd258a059a266c3690852462452f8a5d062e02e41ce80b1099a09745058a718c8229be32388e894bf0c5c1b481a105ae02c422f82c51f26427c80d8ee894bb0da42148317073a02c412e80b906d210a418b839d0162117c0848a6f0c820bdc32381a1141629c484381671eae0f5484f805300ca297c58e8a5c94e302e41b48429062e0e74058845f021229bc321864105ae4624352870e94df40a48968f57207209bc0b34a0f873a094481091ad0969117e507831706d210a41ce81a104a209ac947845f227d283e18b836908520e748c4928d1e2244fc0588f611df209441eb83df08ba3c1c12e826f14160ff4385923d16fe2da45bd8b6f16c22e1c09e8689141d)))) (q (q (ReplayFast.packedGroup 6 0x19c18b807b00c60bbc1ce8189030607d405c846b027e2a8457f80fb068616f46ae413f80ce11ac18b807b00c60bbc1cf86cb073a060c0fa80b90c2204fc0df8541039a0d0c6f9820101e2309a0e6c0b910f216c457e41bf8d9611ac30891eb0fca1ee44a981b9868647b209fca93154e0d8c07d83430cca0cac8f6406780ce01ec031831705de0e740c4818f017204fc475410b8b5a16ac542406782160c5c03d806305de0e7c1ce818903b60bdc0fa80b923b2474c38481a9033e0b740dc81a302be019c3b988f511e2238447b88ed08be23ba033c5652182019a0dcc19f05ee07cc0d1410b862e01ec03182ef073a0624078810a835f10ac22c84b2821714d416e8a1b124e46542d84063821614d416e810b0162029c156807b00c606ba033ca15133e28dc513828f1be5018e29a8317044a3bcc033806300d206e44208022835f042c05882ad062e06bc1a09232835f0ab4058810b124e14d418b81af05b217d429741af855a02c40858aad124e02e456d81af021614d411482f304ea01ec0fa80b9062e06fc20584e5034506fe38783a301e24b620d7c2ad0162042c18b91e300f60d040d780b50a6a3bcc031806912e61f520d7c1cd04520ab4058810b062e478c03d81bf068206bc1b6827506a623ca1a0c535038a3c5449341af81620ab405c835882170c5c085862f068206ba1acc8e70c2a23ca1a0c7090cb50ca62d6914a835f01ec08581bf035e02c415680b911d610ec47341bf831e06f638583a2835f0ab40588a73055a02c405c813f8a5a239a085c10b04ea04fc03d81af01e21c3c1d141af816202e41568229062e03e41c9856682170c5c08580b1055a08a4179827503ea02e4162862923b206f432d839901f2068c03288e4827f042c05882ad04520db40e6827500f607d40c783a30d961c34470831701720d6486081af037e292c5068a7f14d629ec1b3813f142e07049b1806914c106fe0df88f0827f1994160813e837f0c5c05c8359218206bc0df88f68523015407c41bf8b0e16b479e88050fb2177a0d7ca51151e28e45368a7d15122a34333861f0b5a1ab440187e723d6287c07c806914d1042e27c80b1055a073413a807b03ea06fc27483290dc60a44085818f0746169436581af14622a242c48ca2835f06bc2c68ca2835f28cc51685ad1e7a161c9b385e0821702e450c849102160d0423381af08761ddc51741af8b1a06bc706434188761ddc546429183ea073415684f9016201ec13a81bf06521b8c3f9829115120d0452647f3855a02c446f43298eee210c5188a33144628bc36683290fe6400c5164843835e3e4464b41bf81620ab40e681f5037d1dde7c891d8837f0c5c0df88ec8ee7156416e46e3946a28e41a08a2086cf185430d8a8c86a7238447b835311e22374476854306cd13e6156807b017213e41d1818f0312159e47390691a1114b621d88f2827f077431d830f23d61f8c3b987ff0ed60cb409f86ae89f302c480b82c504520bcc1cc90b8821729240858a74899b14b4533435391d6236c24c88f6855b08a41b681f5022616f418b80b903ea01ec0e682ad031e0e8c38593190226316483e8f5120f60cfe86085a0855b044c114836d039a07d405c8317067e16f42668c59092244b415641a385ae029c05a82c5213e068c1ed83dd23ae0d4a24dc4f90936369c08a8d6289f3385c6ac81171b3d1336089833f062e405c07c449b8236046469e449782261334234433f83ea09d40e6822906da0e4c19f9069022616f405c849b096213e424b85670dc640dc78b46e3930619b621d89a88acf159c1a18953087625622b3c46b1c4e357437180fb12b113e6258906912aa264c4cb84f90966116c78b89950686297227cc31707b2461c2fb8f4f05b1126e08985bd09363bbc245449b84ba39f42fb86030d42126c4aa897d120e265407d846d0686357224dc497093226ac21d8984892f240c24ac43b1219097624d825d12221254482448b9fe6387a19fc113017244b418b8491055b3d3c8f1425d892e12644c74229839a01ec0fa80b9062e0e74946818f030606242f882d9016a16f40d08ae5048a29c4896848a839b01ec0fa80b9062e0dac1ce818f0306062405a836b251a17c42de82d9073a2b945388987091507261b6816282bf0dac0f7928c82170d04515407b862e042c16c85f1014e02d415681f5058a01ec1cd8ee701f2019413581a520b2091203dc10b23ca47640588eeb00f60ab4114815f039a072412e838f230a0f2c66d425d80f602c408591d923ca057c0e681c90eee0c5c16c85f71dd646240c7842b141212c466a41cd862e042c16c85f306de1b0c362918907de0cfa0e4ca5f0dc21b34545415f82164764058807b11e5042e03d80b1021641a40e4815f11e50726058807b0172239a0afc43b02be01ec05888ea82bf042c8348317017201ec05882d702be0ab40c78999081601a484f80b5017206f40cf8a6f259d042e18b80b900f602c416b815f055a0e6c07c80650215057e42191d7108a10c421788491eaa211a085c1a1213d01ee03d811303ea16f4869818302bd01ee0e4811300f6042c0e482ad045229e41c780b5014e03c48ca8b83062e4a349069297056d06fe7c8923280f702d403d410b941e044c15681f5062e19b43199233037e1564281810b0bf6190c27c81cd0d4a1c3c3bb85bd04ba) (q (ReplayFast.packedGroup 6 0x10ec9884a7b8866225a53cc8b1116a1b344594a7587ba0f5413cc36b04f121862c3886094e7479405f485591421634459442988522152538c015003e03121a9c8910c5a0d4a537c6e5105929a61ee802124aa0e7c1b48244894f129c213489f9156150c44f485b90b629a4458453b8a6e14ec42c4a6d8c8619a47c9446985fe11a2124cca7193209246434a6b8c4a1462534c54110b1299e1ee83db063e4c1c1d04a5f94be22cc45886e51109298653086dd0dce22fa530c8b50da622ca52fca5f11121b844434a5f8dda1b9c45c4a51945e20b4370882e945f28bc6634435875a20b42208435101a461c4104a4d8042005400d801f1045216e29e853f10b5292e0f485329487209c2d48830945f290c5178a4b07462072525ca431c4e381c1c0912e90ef21a419e8876948700547514855914221542a488a29473206419a881a946f20744178349103128d6100866c9467103c40f4a2f9dde331a516c0150036473208ec11d104520d6218843f106920fe41f887706862222514c04b0855289e1728f3294474bfc510c3350692294250fc4510756105c208895c8feb09c43fa4a1d8ae60fac2e24a1ba17a3e8250cc25f0b41285e24480bd0919283e0619283017d28362818cc0941304c406149e587d627660f88f150b7d26a6997893693430bbc2978f24933f0b744f780c488eb42b476c840d09d2484423a493f864224fa4cac3050d61264e1be829f1229263e782843d08822bb2050c04b01411e568c987948ecb101420f435f86da0dac04b40cb81960d7c3b54399859e0e6473f42d38eca0b4a4c4c6e7053e0e324c3c7b1093d261678687e2890f121c28e437382020dcc8864983805e403a0c4c1891f15214618d82b107392136189839c8bc716ac32893530bc520ce228848c8607260c1814099a18e0262181c30305a11fe64268851087220ca347c68f0ff21d9c168477181961dc24c1cf0d0ec525f6189839e92e73cdc92241f18b7e07c42e2459f8a1e167a4aed0e91f7d256e272852f075e008a4acc41308363f524abc033077925561eb83f892a7113408c824f242211ca3facf5d1d0a1fd24a7c4ff048123ce1ed88f2928f103c1da493f83ca11aa2d2c5a5077124467d78efb0786276247bc4550cd6123a47aced324123eea479c4ff0b3923c6355892e91df402c87a48eda06a400227fc45307ae13fa473c36906d63d72472c6910d2e3e4a470c3d10b1d237e2258683216923760fd80270cd923463358f6490f30bbc170822a908f077414a92f08253112c1f19122810304a40404845878a3aba421c207057516b612581fb0b59210680f85a0900b049485840ff82822b9c22780fe8dc70794371822a8fe7091c63e8e2304923b8c6c747d587d211641f0479b8ba608048df477795e6477c593473fa61a058a37fc2010052412483b46e385c20a2a33dc6891fce103c8af466d808642ba30bc03d20bd170622590570d0612ec2d8d1210f9916b62e791be8b4b42543c745679d564042271c5c509c614ba2b2d08704de0064744452d878a0efa27cc8dd11e20a7c47144978076498224ac2bf06be3a542344491863e1c34984448b86de3fc2236c37720b911ae1bb926288d318741a482ce88bf40848ec443b8c4e4852038c0330ffa01c206fc0df22e1102e067806287331eec3b44393a58e1f7a1b3cfe51e4616821b1c40d26510d662d386cb0ba21aac97a420f841e0134025927c841f01b4037820f1d1d0d4e241841e86832e6c195d1af16e90ab62b683e70f3506e61568b9b04ea18242fc8341065614648ac91a917022e140dc85cb13350cae1a08b9b22b20caa1a0d30117350cae13a86090bf2146c5cd82ad0b4e182417583cb043e485a16cc68915910ab65d6923917350a3e37e859c84eb08a45cd42738d6e3e5212ec9a111a22622114d04116e907d629e882a83cf0f2c8dc41e38492388a0dcc9e51bda27940dc41db84d20f9c8de41cd858a0b2c75c41bf860a185a0dcc4f1174d068e4a7833512b5067e026806e827f19ec7c940fb85de089205ac3cb078e0e9a053c36f0d8901ee17b827280cf130c25c8cd480c701ec18b806305de0e740c7806703c6079c9bb4067862e01ec03181f50172019c07d91e3016a029c177839d030606240cf839f0e121bfc0c7813f034606e4258842b080e0fa425941b98b7a3bbc245912d0489068e24980d504b9057e4158817052a204a09fc2ef05ee07bc411914d103e047621d882c81f7019c18b807b00c60bbc1ce81890306063c0fa80b9092204748ec91d30b7a04fc0af81a3092e03ea0d1c19f05ee07bc0d140fb83720d0c6ae80fb11fa23e414a890a837324644ab8295127d057e18b807b00c60bbc1ce819f0312063c05c849105ee07d46f983430346057c0f985c1092e25744ab893f0b5a383a09fc31700f6018c177839d03ea060c0c4818f01721244033895b027e11a40dc413f80c604748ec819f027e24b20dcc1bf01f6243a09fc0a7016a018c17b882f134a008c14a815f128d047609f811d03ea256418b807b00c60bbc1ce818f03ea10ec4aa411d827e0c5c03d806305de0e740c78067073e1b2c0c181cd08da186c1a181b90ff61cfc0b5811d01f6125448341cd862e01ec03182ef073a063c4ca866d027d06fe2de8d4e827f02e44c1831700f6018c177839d0312063c05c849112fa) (ReplayFast.packedGroup 6 0x20b4307936d0bbd183e29e8895087220da2adc2db03ca077c1ea83fb079603841128323062220bc1ee859d0c1e144e2ad85131161183e72d85e5904a161c41545138ab622a429c88a081c3085c1ea83fb00d20f2c1ae83ad252a20bc06584cf084e0b6c0f283110fbe0f741d580210036007c28987110c860de42f28243058e19d47ee820901c244e45958aae8bcb06a40e081c304b217942c6c8a9110a22c4450858d10dd17962ad84090b0e396a2adc89f0a6e14f44514513802a007c4cf435da52a20bc06582db09ae077c18d836b07390c461d7860e860f4a4487b42db87aa0f7416d85c506ba077c4178831102e20ac41380cb0d9e3cf440187c10fce194441283070e221c3c41686110a7a18e487b8311103220341628633031e04fc42643078ab60c1a16dc82f01960b6c38287030a250d761d78a4a85b720bc065881d0bca0b6c380929485b7205c415829706ba032c36583dd075e0f5441686110616186c2e181e90a5e14d42ab85530c7245a416d461b8616184406586cb20e6206c19c8783071a20943c08e810fce209c29e86388bcb1794065460f8aae14ba2f2c4cf2529178e17282f50455178630e861110e116ee02a83cc8b1b14e40b245898c6614622b0c1e52451144e01080150036007c21a44f3802a01f441e81c104c9136e416881b061618e41ad8339130910d621a88228813229444088a302ca21aa187c38b0d9620bc413882d104a207440a86110616163426d86390f6a13ca101c0cb040622fa183c3dd075e0eac30d86250386168428942ab855621944308862855721542c585891149098626b929483bf077c41782ab04c10b6e29a882b01961b2c1d788250ac2161c29985a70bc10aae29a80cb10561b2c14683d507f615742af8557104a20b441385870bc6179440b87d7055e1f9c40e830b0d6109861d583d525860ebc0ef8f2d104e20ac10982610a7a14dc416861b104909860ef8213075e3cb4417882b07ba005413082ab102a01fc2d0858b19ad0986413882b07ba0eac00a83d5102e170c2d58cd904c20e9c73c82058b0e20920efc28d102620bc30781dd905a20ac1d583d5081215243f187ff03ba081402a83fb060e0f320eec0cb0d960ebc16d81dd03be16ec40b882710622d142d3913a860f10243f6871d0fd61f642a48611061e032c36583d5252a0fec8b385e5099e169c2c388250aa2290c3829073103a0c1c40d460f81961b2c14683d50c1e14d4415929507f61c343808555103a20c431088268c1f0b7440c88130756008400a801b07aa20ac1fd83cd00d6145c312882503aa3dba2ddc3af03ba077c40b85bb104d146e1d783ab0c1e1864308851b1145081618782051e361022183c30706b60ce44c446218cc60d849b4461f98f21a24639461b875e0eac53544ad87be12b229dc1cd1f1104fe1b7813e894f0d1c5104495875a1f52247c549108d024613e8090869f0c744cc434b86960d3a242c3e91f6511a61f6915088770f1c4ab43a186de3c2a065c67d01950c067f48fc285a74b2480242cf822e3a320d9c64124b5033601581b281970b3c0658a511161032e065831f0c82033410183af14ce0e8417482ef06de0da453a8f9320d221d443e85330c1e189419e888f157622d442f88af114e21d42c3830103560e62065ca7d01960b4c434861d145e221443f86f11576156429a855510a6220444183010356077c2c384db0ea617547fd4401828234fa169d06914f903361c582d3252a0634066801f002a063c060438b81962072169c82d059f28bc370882a83c3078440b42c1949a063440742bf86d20e8209fc3dd07b60bcc1b4813e8407080c51786a914f21b5436788b8840728bc10182c1019a0b3c83482d310e6188476d93130a6a0afc44642d3945e0b0406682cf0c361b3c1018edb262614d444582bf9576155415f42cf91261b3c44842bf945e0afc45288b310e621744568301035616a43f082d30f7d0afe31d86cf0cc621bc450885911520afc18081ab09b60e2c8eb889708021c7c3b187b7059e1a14279438b881a29c2160c2c10d9e1b4444d42c191661b6c44e4203819628bc44486cf1109032e0658a2f06fa297a065c0cb040622342ac86f08407032c51788a50dd222cc06688930c3e22343788abb0a6a155442e9069115a0c1c14f81df10e6136c0d582030ea621243a840cd802a007c21d9309090a3cea065ca2f0dd2032c5168a6f019a0b0451786e7075e298444888a1094e16ec30d888b112e22a455d863f080214ec26d885920d221bc15f81ab08d21d8c3b4871f0f7619fc27942c1945e1b9c312921514c2224441c84a714f5032e5378a2f01960b045308a2f0dce2b8444583d50de215548fe42c18dd228ba065ca2f01961ba2066c3ab075a189c242848f083d032e5378a2f0dce0ebc1d68a6110ce213c253835d112e18fc0668495114219643128859242a3c3c18381dd052620e443d816f05820ce4065838a892b28bc373888b15762164834830703ba21bc0d58494890b0eac1d684850dc928b6517837d14be044c00a801f145a10ec83480c6945b044c00a801f26211bc651691948dd31ba445986f111391ba637386e9113529fe1d583ad083d29f652f8a2e94df29bc51744a7875a129a425c6330a3521263de85cd0fc11b96313841e891f28bc1ed8015003e212c24786e51092))) (q (q (ReplayFast.packedGroup 6 0xc2c09f8063252a1b2c31c85e70c2a1ab42d481d482bf047400f8063002a077a08ed29500c61bf44188181027e147c00f929500c61bf43658361035604740af866710562064521853d060d06ae0c0813f0d9606ac40c81dd10061f9c0fa90f683bb007c1b08181061604fc28f929500c61bf4365882b1486206c29e86ad21ee3c7c2f487e3068a1ef440a8523046207820d5c01f06c2060409f851f252a018c38386cb10320c2c1d783ab066a1f4c78f87810a6a144c3b3862b0a3206a48f34181a52a018c383882c827f4a540318707105a20ac0ee8181104e191409f81f9003e4a5403186fd0d960ebc1d688311032204c1b090f722521fac1a28a390eaa2054163866f0462183440b862b0356123a0fcc3d50aae0fea0efc2db26d6047209fd29500c61bf400f86450c5e0ebc1d682c50c1a19bc09f86610d96077c3f187ff10620ca43568e8b102d077e03186450c5e0ebc1d682c50c1a1a4c00f830b0d960eac31c861513da207a0c0d29500c61bf40c041dda52a018c37e85350303060441340cb819620920afc81b105608c414b8816827f0d841ad887c823b205414e882a804309343f9401f802a207200dc6130a7218e200ac063023a207c316815f002a008400d801f14fe120c411813f03ba0b84534413f8042007c00a801b027e018a0eec063023a207c316815f145e0e7c16f831f14da20b436b883083130b9c179839c82bf018c0af870b2529057e1468063068206243168a6d02bd07561d583ad06a5062608e881e83030ebc17e852a823b018c1d78021002a0eb400d801f023a28bc0c086430cd20dbc0ea882310560624375860d0c4620b20eac06303023bd4410836f023a19a432183af075a06243068623086220b20c4c2df06820a341cf4181823a057e5178063106220ac36a8ea9105904760318021002a006c00f870b0e12047209fc70b0e1210d2070cc4d18521a2461f406381c204fc03185850612032e0e582d68167103c6fe406383be032c031838b07aa1f7c6fe815f03be03840658063071609846cb83dd016618cc2ce8e028167018c1c581810e220eb494a84cf084e0f543ef80cb01c202cc0ef83db075e0eac00a801b003e3c3c20f810f016201ac40f840f106a3064073883a82bf077c06580630716098494a84cf07aa1f7c6fe8181075a109c07083dd0756380c2ce815f0c660b941708317083e058c1ea801b01260eac3fc8a33192106061ea83fb019603840ef83dd0ee616741848e02827f0f54031838b07f603840598021027e1c443b9845e827f018c1c59295019602cc38081d480c7038418981df00c60984790820280c7038418982c50166077c1d7839d05e20bbc09f8a7500c618cc31485330ac60c420afc3dd067e1672065c0b3102620bc06586cb01c202cc16d831303be0f741ed8015003620ac0af829b06d6205442690c10b3a179441282311c46186440d83430cca203c16080bd030206240c6881f102201ac406848908ce0c34620868b176e07e43b887fa81c320bc06586cb040a038429a882d103206fc0ee80b3102620ac14d881502be2064417833d0462206a155c18f1d31077610280b303ab204c0ee882e81c3081405980e10852008400a81d5055637b2070c82f0196038405982db002a006c187806b063a09840ef839d06d6057a187c3d5061d03860ef8df306220384417881906a2203a070c1df1be6081405983af01c20d7429782ef031228da1aec85b10ae22a42a488aa81c3077c6f98a3703120bbc53a8e131e2a06241b780e0862302cc00a801b07aa01ac187d19507f508160598205061e189400a801b00de01ac2ac8516861f08141ea83fb0ab24652102c2050166008400a81d507ba16740ef82ab0612376a155c0b3035508160598021002a07541ee859d03be0b6c18f91d304061c34102918f00fa060415581ab902620640d5882485570f742ce82ab0613179441742ab87b60f54259801b0042005400f8df11062208c24c8810840b02cc010801503aa0f742ce81df00fe0aac10242fd87ba005400d83d5003e07c44ad85be85b7204c415829f10390b5e1d783ab1095081640a81659c4645bc65140e1948620aa059c82f01960b6c0f281df07ba0f6c1d783ab004200541d683d5003e4a541fd84d70fbe0c441ae80e1079a14d42ae855f0b3a1c44321837902ca0c8497e80f90446034c17e8ebf1f021acc711860d05ae18dc0eb80b30462043c41f84a718b213ca0b2c82b105e0b6c0f283d507f60c441ae83ab01c20f3429a855d0abe081417e81a9061e0704204861901961b2c0b28883110e21a473f87b51329059630c830902ca22ac43883490731059630c80cb0d9618e40b287eb10da1eec73f42fd83520aac0e0858d0b0e1022102c82b07aa0fec1d580e1079a157c41682db03ca077c070822305fa20bc1ea83fb01960eac1e6855f07ba15742ce851b06ba1c441bc85350fbe4a5426786cb0c721fac3ec84db13da1b242d382050bbd136e3f287b905b607940ef80e104460c5416f882f07aa0fec06583ab079a157c1ee855d0b3a146c1ae87110c8614d436583af075a18dc787860d0cc220942c3868d10ee032c36584da81c30d741d69295105e032c267842705b607941ea83fb06221b2c0ef83ab079601a4070822505c20bf419183150e2217842ad80b520e2161436485a724ca) (ReplayFast.packedGroup 6 0x1452381c13d2485067e78a81e9033d1a3e22584b90d1211ba198c3310d1d1bc672284ed1bc91bbe09a92588ddb104452b46eba1f61cdc15646df8d4a14742888fba8db33f94360867305f91af67b988088cdf19bc78e46ad9da62c4a33cc98f0d79186e30d82fc86972c341a58fdf0dde1b7c5a4460383ba328214acb07164a1b645934293922a0a4c4c98294852725a414989448b9315e412c85a08ac30fcc9a543ef87ae4d0a1abc3df06ad0b5e12c82d685630ca41f741d5a3fe0752106c5c90419018e1588062867b180c19e44599da61ab21bbc3df0cf1090e1ef824280f70bac03d42af855e1582051c45901450c061bb83008cab299432a435989260d62374d29323550cf62fd8f9886070cf41814071809a01c2156c077055901ee17a807a884b2ce46d54295852a25020b4c3af02d1028e05184248dcb32a408c8c628beb17d430086a08db70b9c17b822a8daf0c4c0e846d18402326a35ecaeb13a11ac63588d231b5204d46b246b1880233c409b8ce48d5b1f7476b81d08cf319e491b44b392d212cc4d2413f90f20c6c09f45438a861ab437686dd13551ab64d186d9134d0ce65118a3b147e0ce451e469386f6077a2f1c1a30bc6389a347c09d210a043a2f1d2b91359151684281308a8725a44b586d512dd07762a181dd0a9215144ce41a39296068c19c8349129104fe2f1822b1d0e04fa346c30f1e390d2e5868b3316621b64585433b8d162b5c1a58af906762bea345c37d15ee2b5a33fc40f05e519d6396808a8cd747fc6cd4669806a470a333c37b226919967f3903520951986005904a8ca304643f4464f8e7e024a325c02b2209190e3a187410e763a4440545c58b8a0bea31fc02f0bd118ee1d18a968c73406c2f44637a0e2184436289d887170e2c1124633861e3c5a314c2850f0a3d1c7428f868c4f00c407889e3023e46c40a58b2a8b8b00bc968448b8056441a200c13d08010d5e1eb848b0b89032674880c8859b0b341ab4519a0e2181c23185f70a31188635e86b309b1187604f809d08c507d6100811b070207d20ccc2630331186e1878297852e1a8230cc03b018a4bec2b446158262031a2a1c929124a150c4954613861e1a82308c2ef1e2a3c920ccc50f1d6506560ca893f0331183e0ca8199127e0ae204cc3ab013117a604e80228bcf03643ed45e5826604d47b08c668bc310e44bb45df889a49ea2e1c2592101156e2bb855a83c307844ad41d98c9e192c0ec45b9875e059a2c8c7f70f09004e00990428b1b07ec02d4273881609ca1f7c3ef066615fc12142d783420b5a2becf791819078e12581e2893312646aa453389d614ca2b4d281155d158e8d18f9e8ab7116c17e455994c6390a2a3c3a3070a257a29cc36313e114ce20783b28a5f117497c452b823646ea293c68911c211b2291d35717f9069e1f985731732069a28fc457060d146e22b83328a270fbc2288f57061a15f40978959225913fe228833289e715fc18644e78826106c52b44a7894e35021c2c45f1c0e0e146f944db85c60eaa259c6d3134d12a6127868902361652253d1251bb1126604e8f591c21125e0869222891f15fc21ac3ef061210d2241c689007242b41df840d09d2401c4f8446d8d123d8a233c5791d7510a62148e6888bf0e0499e443587de2e6475a82fc885b046c5084429826604d48928d76883f01e488d440b87de0c22050c30f08c5005600a80a08813005447b43e1802a25721eec01511dd0f6e00a88d087ab005490543af802a416a038c01500e10eb600a846c8757005496e4399802a102a06fc01501bd0e3600a9118871700543fe40cf802a033a1bac01524cd090600a824086df00542164361802a3ab21aec01509510d6e00a849686a700549204345802a16e205bc015016d0cfe00a90d8866f00548ce4333802a3db2194c015216d0c4600a8f48861f0054335430d802a44ca185c01522990c2600a90e8860f005476042fd802a0f82057c015015d008e00a8022853700647e241a7802a15cc120829b09fe17d429381a709cd0bce8ab83b285e3116479542db86ee3cbc1454243a6ca090a106c27b07e6025c7a9801922da15fc122804f041a3dc419982bb0cea055c89580a685af15e442042c1805231d214dc0150ae60fcc4a78694852f17dc2314261889a34fa11fc11f0b7907a60f485531e2908d6828903a840b04bc89384570219080e344895283f340d4762410d802a027401a810d06ca059c11a905a83eb039c7de85ee83e700541ba90b71e2507b630e868e83c300540f681f30045077e00a8ff122a61b120eec99b0a8e268a0eacc4f03fa305a0d5c01507d211744ae41819fee0fa450f415f847e3c1c84d413f83ca170a08ec11d1cd638342e98e70823b047470585cb1c1d04762e785d91cd903ee1728fb0819717642e78e2c80c70c6c42881c301f5007e1108568803743fc76f8590802b006c517801500c62074415801f0dda20b43118a6d05be475200fc01b145e005440e882b0dba20c200dd295002a018c1ee83af075a0f5436587070dfa007c09f851f0b7e0604185811d058a18bc0af81d5105620c4521836103560e340ee88e50c1a198433786ad1036200c19b87e7102a006c06541dd85ce2e845e291e3042a4adc0e5856283ab147c1d783ab0a6a216c28981c50a3106ae3bf87ff0f021f9c00f83610302)) (q (ReplayFast.packedGroup 6 0x2f443fe879a82f706047a2817a838b32fc5e8873f196105ee0e284d3232e06840b5836502f507168cb81a102d632fc09e84c1153e0d940b0418180020f3413a8c9b000205ac0c081c48423033c07c41c5879a00fc1e185a704a20d2c1fe84d311ea1b6415b8211055e3ebc0e282bf0b0608ec8098b130676389a15fc4af211d084615b821104a22a0415f82b8856f094401f8f8f056e0af41368ec8869700fc0d0836f0b4e0f641fa91e9207241cc1b989e7055e45141a58cc686e70684128803f20663e3c15e83bb05ba0e643ed418180020f342d384cb07d211447ab803f078609440d083e1143e06040518adb219e073c136826b040e014c7c7802305ba02c42f341cf87d20c2426584511eae2a041b98f6920261aec1d0884280033154000921b00020f2c24681ce81bf132c1f4845103420c2417e84ad01be10ac79885f70d3e433a246c269232e330c65f85cf26de1cd43af8fd11951073e0e78c9a8003000462a4393827a19b2000c1cf0002326c6608cbf0ba64dbc26087350f5e26442698cc70712193435586f6800320440e78f831936330c6608cb10ea215b480c8ed100024c8c3e341cf8b4e084c24681cf04be4b5c15e83931db649d43d88a0d21191ec665f8815198d073e2d381cf091b084c01883cb1d3a489c026853a839f3e0c0e7417b998632c46638c63091a32fa0afc29b02be05ec62a8bd10e0b322434dc8dd193505ee0bd8c548cdb04d4633417b82f62f444088c89004e179607383e725a6179402c41f983f232220bdc17b18a912361d487b082f705ec6448bd101ce07e601392d3197d05ee0bd9197078a45cc6448bd1198632c40fc922a82f7132c0bd83cd23050fde5eb85cb17b105ee1f484cb045211447ab8fa7143e1f520afc29b02be3154336869b19360f2c8cb817b07ee12342ea8cc6891b322465f936f0e6a1d7c3fc417ba32e0f5c1ec87050baa331c8cb84d30d3241ec2468113197e04f49b784c10e663ddc0bd837d053e1c647818aaa8e0b09a41f385a70e0a32fc66383890d5649da382c3d92132091c65f813d23961a561c08ca8860f15e418391750d291a6e64d866d07961a6c8cb8c891986092c65f8cb109e243bc9b7469ba3ee19b63368c548b8b07f42e9824b0b8a00040ed466d998219b464d85d312ea05ac34d8307067e115c65f8161027a242a34dc3e907ea32fc26089908cdb3e0c64d8c891962466466145c583fa09a42e9824b0e09057e14d802f02be0f2c10f8e9d00e6013407a921882bf3e0c0af81668473132c4194167998232246588cc3195200ac127906082bf05ac96b802f1f06095484685790f6e41c434d815f1d6e09b411c8fdd002a059a29dc2d3064a4862159c1a104a23f14159826d04d61712159c1a104a20aca20dd03f01ce4cca14dc1cd1b663bbc65e81cd839a0a6a1edc4cb1fee0f6c419401b8b9e006a1b6c41b1fed0a9e6008c0b0036300a0e6ceef18aa07341538bd1025a4a7c20684d507fe0f141f38cb100524072153c3cb09aa2554096802f01e240949569227002229ca0e6c1cd1b663bbc65e81cd839a0a6e76e8c76839b3bbc660853b09aa073464d8c5517a22ddc5ba820111ba19b46448029122232c20e6c12d09aa409407881cd06fa064c099836d193631542e980f1005e0f9c13490fb23962ddc39a82470ebe0a9c0fb81fd1ece411414d8c888a77204c26a853a8e0b076c151800b0e0a1d6240ac5d121411ec61f384bf0f6116960fe84ef0b49204e26a83ff253e10641e6453b96ee04b429d47c589de07f43e283b8902311441f483068e2f3bf483a453b8a7640921c8c39104da0ad2307c39b223a1c5c30744999aaa049424c47559be61d54703416782ce3d823d8c44f0f61203e1028d50901b33442998cc88e0b1d2c382480b89d62b223ffc53319811ff63a88c9a8ff7321459642b18342095c15847f9993632a413491c88c87190c8d047f7807a41aa330c66103611fd620693168bdf091c14c9223022617ba3f6c45d05f91fae14691ff24091f9e7e88c268323052411f9083023e0cbc1eb81908f6301dc2b687b122b91f968b687f485674a3c540913f0565106e209841b07c11f8e13b914685e3156c23382f1060d0cd64eb89e1066a276a009c12f00251f8609a90bf21cd1f668a18c8a8faf052481147d58912436c7d747d39dfa1b1a3dfc5df1be51ef63158fac8dc7046c08c8d3e83a700fc784850f04b2068437181d28f77450c5e547b98cfa1ede2bc92da8f6b039c63e46018c02414a2cfc2550af2167a3c2c30f090e3c04578454b83fe152a3c1d2b5074e24223c0c5cf263a09a43e887611fa11dfe344876989e243fc945878f07a2492a25ec11b097a1da23b9c36906da47ea3b8c1fd09da49423b4c13d14364dba156c44d05591d9e05680228eab1a143438e0c8b631a242d88fee8ea73b7c93f47519ef632a23a0c6350eca030237cc7af0df11276224833287a70ea420783d2884315fc8bf8f7483b311342258d6c828b234c4c584390866268c8a7897e828712740a281430842076239fc02921750d961b28f608b731304396436588ae00ec09383650b711cb61f2844f022a190c92c401b8ada006a38fc2ed05d6014c188471d8cda1cbc00387928e13103c87f87a90d1d1c160fe84ed268d158e1b28562836b437c0da4497824a421424b45158bee) (ReplayFast.packedGroup 6 0x12c514932109b2430c16986b51dce3ce40a58f28815304a405491af196102a605491af17a1067e1f49314829b045c09a92e7249d02a61e3803d244210ec3188229235e119403380a9013a053482791f307ae0fa43db83ff23ea13643488b77264105362fe84e1002a40b410d40a9887610541e39221045246bc2328067015247cc1f487b707fe13643488b7721e102a63188581007a067c77f904f09c21194033813118b2419c4c191d101520e342668cc082970dc415d4129810a000410891a9208230b2033c067010a169c094814b028f00ec7e48f0903420dc414581ef0bd20b5a094c39900ce05ac042812900aa052c01b906d029a4a74232814681933f9c064878682530e642328067243e04a41d8814b006e097c836820f253a0ada107c25f042644740a3412980ce05ac042814b006e05340948bce8297019c0b58085025601d20a3cfc9211a19bc2e4412984be48bc8cf909d174a3dfa03bcc4924da3842033ceef19860e3c10780670732103c2b683a9243e0f9c03b8129089612e486b8147224504a65ea926d193d019e107838f0ada05ac04283a900ee0a6c20780670972435c09481478f0e1a247f38bcc80cf05ac0428067043208541c7829b051a0d04107856d0752487c1f3807717aa2dfc7f387870ede11242268c67007640f414a809d028e052c17183ab25490866042816b071e0a6c232820f0ada487c1f380770432112c668880d09d6172c3c787cf0b1e1a2470f420f871e05ac0428067243e0e64107856d075201dc1c84399810a05ac14d4391997e435c3c387fe871f3bbc0b58085029a32c21b9c3cb244d0dbe1f380770ada1a241e9436da63a1a246c6436b8a06170a1b3c3e907b50d9602a87ea86b3092c3b84355807e1b7a198c5fb06610436092810c828745640a14191a60a06421a5c24f0efd0cde1f58336857f2adc15f42c987be0fba106c2c904190cf6302833c839b17e40e641a5834a429a03dc2e300f50cee38985e286030d4c1804295823e158a10cc40f07521e543b784eb0f0e3f9c5eb420f843246ca0e6c5f10bee17cc20e8adc830348247698ada819f033c02940d98fb60364062414d80ea169c28481cd029a2c3c0e9414d839a1424000814d1936330c65f8cc10b9e15b422584b9030210ec20685b119510536661850919824c7c0a68001039a15b41f380771936318c5e8903f0402113438e41818302326a0e6c59f000208a4284846507ce01dc90f8cc1197e330c654844b097215b42e58689041e047c14a84d7266e1a8c66386ab0c9a22dc0e64295998600046548689197e11942d39225052a1a8c66386c714ed0a561288294841f32a463186e5041d0a5626b860e841f050497385de82870fa484685790612125479540ef878e03361f483fa80eb31dc033c07501de487c0a180cd00023224033833b24da2f42033c00104d24a6c0338cb1081e083c225929b198e17543558ca90d0e1bd435e846e841f4a6c1e585a716fa2dfc66a85d50eee2c6c57986a9005e083c170836b26120a520a1c0751935033664d80011962103c6448cbf089612e4660802b07520f9c03b81fd0ba613bc06683b90f2a1f142d287870ade15c431e85210b5e1e5c0a1849e867723745e740ef80ea0cec0008c8901de0d2c64d861717a216b4661434ba44210ec1e4929b09d2103464d8cc7197e330c12585c081df3224077869b17a10cee03a8c890d364c7c5e8419789ae065a196c50b083a3eb20e6c79310121bca03ac28d068207346448075065a487c0008cbf089612e4658802b06750cb603a803d20be330403a803d20be0cb490f8c890b4e2f440ff834b266e32fc66385d10c9a1aac56887d316910d2e90f85a709ae0e6c38b825522390cb601e905f01df0f1c94c91cf1982331c2e8932c80eb00040778075000201dc90f8bd1198632c465f856d07524a1203ac07502cd03be077803d19120d2c90f8cc1078a14b494c83bd09d2103465f8cc3198e0cb4957434ba43e2f440ff834b198e17443268cc309da1f0c957434b8a6a32fc5e881ff0972169c26b839b1986172c38b8abc81df169c03a931f078e488421d80ef2532473c77f8631071e1a74360834b1626336a1a5ccc716260d6465f433b881e1ee41da432d9e96237a0e6c46503990c166c388dd1b290b560178e9d043e0f2c026853b00e50afe3ee920901850a9635588d881df00cc1e382350bfa03ba108cedd000105b68d7812f02d62e4c6a5873f101e11441f4836c8277009c02181fb211104e609a890081d305ac09a88fd008f25cc4a04045870209a41f3856d0b9e093415291cb0eb21d5c3ad813d026a04ec09c87c90ef23a443cc879f0b2e022c2db85b30b6a1a1434086af008e200440187750f821e7419685250bd617b4211804501d21114221830502da0d520e7c381026a04547e990fa82bf04d499540df88a2132c935409f8086037a000ccbd0536057c62a81cf013e000410842b797aa2f5c2d3836708b220545ee421197a21794014907f1961073e408809f813e31520bdc4c92469027e04f800102f614248b98bd1193632c406fd2bf207d027e0bd8509000207140bd800102d6169c0d0825109960fa42288f57042a00ec8198f8f01be1c7c2838a1705aa0e441f082110826027c05192e30756073a0bdc00102f645cc75887310e4a33047db8bd08303))))) (q (q (q (ReplayFast.packedGroup 6 0x3bfc780822521520b847ee81a28117131402983e7243a25d41f485ab0b52022c39787331ee61ecc4f88d5524e63842079c4c5000e014c1f38c1f0ada4bb45f98117001b04d400687a30f7d033e1f487ec813f014c0038c1a80b3014c64d400780b2027c003808524da0a6a04fc06700b2014c6cb4059800e00a41f380e700b204cc39f8fcf013e014c06080cf1ec2449470440cf810a014c003809f1f9e00a41f380e700b204d45cd83b102da353a060c0850001001e06080530b4e02140a3800681470fa42ad400780ce028c02980070609030603380a300a6001c6ca903f0e5e1f24042829b1b5a4c746cf40078182001c06780a311ba3b940338d88800f03cc28480cf207e1cbc3e4873701820214051829b00ce044451a879b26ae001c3f982ad1a7d04466d1931d1b9903ce067903f0e5e1f2404280a30536019c46e8d8f263a3612067c06700a6028c6cb40c18296028e1f380e70146073c060903f0e663ddc06780f32166098c0d580e70e7a14ac08840f3818240fc3998f7701ce04ec05180c91bc614ac6ee40cf818240fc39a875f039e028c0e980cf03a6030481f87350ebe09a40e780a301ce0f9c39e935701e5074e06080e70276028c6f380c91bc61e046ee40c18182073e0518053010a000464c903f0e663ddc2958ca6835719a40978e17039e358a088c6691ab1033e1348f9d019d03ce6ac931b1acd033e71f931b1c2d030605180e700a60f9c0648df7098a050c6a58df3023642ac07993271bf1028e07380a301824d04067841b02763b946f640cf80a6028c06080c91bfa039c1f3873d00a637cc08d90ab173620142bc84671726067c6a840c18146021400080c1083640fc39887330e4a3ddc741852b004a417c65640c18146015402985a7010a0304012802720be074c64140c181ce0f9c04280010e7a014c62e80a325a6327c1f4852e8147014c2d380a30182142476e80cf04d2106c81f87350ebe044408e8e6b1fa238a2088d03f01ce1ccc7bb841b07ce1cf42958110819f033c0d2cedd00a637f2067c0e707ce1cf4262805500a6019c6f9811b215603cc09984990a123de40928d530b96234c9518ef301623daa060c0a30072039c06480c104d2106c81f813b0e5e1cd439887331bda1f243af87251eee14b402f84e9019e14ac2f78e971c4503060298dfd01ce014c1f3873d1be61314073805307ce046c85580f30266129c06084988147021400081a50a12028c20d8cd70f0232b2051c1a50a1200fc07383e7010a000439e805500a6019c6518c5d014632820d2c0530e0904469ab8d5e819f37bc2e78fd11bc1032604280a988ca084203ace55175606aa029d1af015201d40298085019e0002029c0c920f2014a064c0530b3e014c1f380a900ea00f482f857904aa069464480270086015416182670cea3a0a03ad1af0222021414d80530152010c03383e718ea032403a411180a641e402980850b3e01d2029d1af00a50306344811b098a009c74187231ee612a41b1847680a702a403383e7010a000408880c10f6a31f45c284c51f9e050c65b8c6b1c46046c855805319a503060548085000203040a580cf9f9e32c2060c1110152052c284808501ce00fc02a8067041e3304051c5cb11a64a8c0d080cf0bd1014e02a808508ba0fa404e8509007e169c12881a1236a1ba42f480a305f20bdc02940a387d23e9c0f78251039a00fc1f088070146014c10392a304d63e3c46980c1056a2754267913c841f02a41f380850002052c07384c50286318a0a5c06718ed0446042800101520f9c03a80e7098a3f3c0a1814b041e2e1c65b8b8518d600f41e2809d077e0ef427b9359100e388c08d90ab01e6334c09983e9022219dc17e40f3a17e03ca107c0850002052c05480751f9e32c4054803d0a5a13a4042800100ea039c2628c89004e3a0c96987230f9212a49578e1f090a389a0a5ccc3015202140008075098a32240138e830e46330465484ed0951050e08b87e08153050c109814b041e02a404280370002131401b908d0f6e13a410c8bcc8427050c109803702960214000820f01522f6410a803b098a40cc5e684e902360b62109c143006e052c0428001041e13140548bd907ee2f5c27585330f1e1e343e78ec70a4e2f320a5c085028600dc000820f098a02a4033821308ca0a341a091ad02961edc2748a0b0cfa2b22109c14304260a341a0821f07964b240a5421f8286137c054420f828600dc146834100ce2da40a58bc882cf13c49574143a35e059c1078bcd0152059c107808500ea0004262840f1796087c5ec802b02362d342078143211a2f54274904d0f520ee210fd0ff0f1a3b1c4f88bcc841f02140008465051a0d0403385a70796087c01783ff2592083c037421ba692389a0b3d1af0152330404280750002059c64484ef098a1edc65482198cfa046c56441678762059a094d2b505b102a60548037051a04a45e7834116e6052e109803b04a2068415991b51f8a18e2094c0a9006e2f4401d821308760f1c0398b17017240aa054c28d00ce169c0948465235e02a40a58bcf06822dcc01783cb043e3a741ff820f809a0b4c8618b4b005e09b48ec82bb158e12443b98614829746bc23280670b4e08a40a58bd083df0fa4184414b878a00f41de84150a5a13dc2829339043e3a7495483ff07d201cc5a592c9009a) (q (ReplayFast.packedGroup 6 0x405a088c4c5059e405c9538113024a37cc6a98689101503a60228fcf00ee326c60f8fcf098a0b3c5f981250afa0edc6f9407780ee46bc65e4077808a01dc8d48001198a01146618077254e103c2628cc10a661e3476389f1195102f665f88df198d01de03b91af000233346678bd3008648ac39187891d8a1f6203bd1af1f9e00045ed84c50f762f641db8bcc808b01dc0228dfc80ef011403b8df5000247c47024077817a01146fa8e0301d2044403b8c1b01ce37cc08d84c5215605e49ab8d5080ef306c02184c51c0201dc6eb4111878a42b4597840d1be6046c8768dfe81e700e429684f70a0a125c0c481b281d300e4262800101d2308407381791aae033c22e812521a208dc04140e98fde0e141d18755201101de03b8df281930c3c1aa40bd9936011602291a9196200048f88cc4808b46bc6589041197a46bc0228bd080b300f41e28058813f1a24341821a808b02f404f82292286039c26280450086330464483291d86318c3938135022e4582022c03d078a14b41de8631008902f605e8bd08183039c0fc40bd997e42ac054c11b1951027e8d780878002331203bc4ed1d8612a43914067a54e0b5202cc52d269a0ef2029c0011c09011e1f5851a808b13dc247401b800238da006c5d7205d001e1e5916480030004042829b008a00d47538045001a00040338059081e001c80b8113024a3e0469f844d008e006c1b78d84800f01642078045001a0004003805300ce302c2e782a71ef2044c0928c0504c20dba02cc001000e019c6038da50002019c0229017024a34fc2268113001a10ec206804706da3682023c00100ce36e2022c067000231da006c06700a6365c000c0451fc202140008045008e0164262800d081e0444232806718b20f9c134807718ce0fa402985a7010a15e40a382fd18b61124245404780b2011c0228579019e32fa03bc13d241e43ac0464045810a02a404f8087008a09a4003805300ce0f9c2d3808500ee310480b91a5024a091c6ba8e23026a0e048e580e9023a0b6c1e5813880ef027c03b933f00ee0114262800d081e044404f808704d2014c03380b31a8e405c8d2802b0226388c1c084bd1af20fa405e823305fa112488340b3824a405a03bc09f006a021c0038045098a0034207811117fa049404180531c4612f403b807188ba0fa403890d0813f03040438045001a1314207811118d6027c0438e23098a00bc043804504d2014c03385a7010a0e0425e8cd3170a2e1c05980bd9286250426783a2816702740ac828b05ea136a04fc087000e2f62043c0850152027c04380450b9e09a400383e70166469480b8247024a032412b80bc8193466400640bd9a8a057c6f040b38b9e09a405990fb0e6a1d7c3f340b3826604d409e8bfb224a30f204fc087001a01142b6800707ce1314207814d00361e0404f91a5202e049412b8d42813f303c9ab8bf4810f021400080bd008b016476e8053001a01640228007183e405c7068075859e04946aa4045808a0162038c23705f9011604280450152044c0038053202e307408d8df2808b0214054800d00a602cc0298df31f0200340298dd7069637f2006c00d008a01d40648071010e3b747174087808a01d4402800d019201c4134800700ce1194262849b2426308c5fb8381010d01c6079809f00e2484c0038c3481e70fa48f9832d006a169c042871f01e604ee1f4855b0af21ba424a819f24e103ce0038b5a813f484c003809f097a3092064c075008a003400380852682032407983e9243a084461640f3a426308c61784c1027a1cb44028bf68193011403a9341001a001c06483e9243a2d5c5ac82f08193484c61184bd185d027e0038c3680eb0214000800d008a32c404f9221087613ec5ba8b77100e07bc65f8047897a32a2022c00d000e0f9c03a8045008e30c480b8113024a04bc6b38e231c7e04d422684c50c85011e0238045019238ba023c04500ea003400387810b9e308c80b81251ab204d422688290dd5011603a800d04d2001c0228f9d0116011c6208e23098a0e0408d80870a45011e0458f9d000e30d43c080071849011603a800d04d2001c02980670b4e021406480f3008a310480b83c7024a35d4711813907020b6c023404580ea00342e78045234a405c1e382470fee4ba4039804103ee076a022c00d00ea03cc0648035000e30442e28c3f078a14b485684e9081a011461340f384d2001c26280f30276469480b83c7048e1fdc9748e2300e601041c081f705423ac209dc007098a30e4079c5cf01e6469480b922108760f1c123811309d21034974920700821cbc75840f38f0215b41f380f3181e171461440f3806a0f1429690ad0a0a13dc2068415029a2d4c5aa8bf50c1a04941984075801a32c4042800101e6073409d843b082a131413480bd1c460e0425e91dd170a01d4635413b800e2f643c08bcc81e7027c262805301e5044609a924f21d643ea079c0bd04d202141328e23070212f48ee843b082a10744a880751add02f63c08ca8813f001c5e8400d80b20034909809e801b016400681a480e30214108400d80b2001c02983e7098a01c460c8dfb202e15b40898125001a352a038c07101e6022e8d2922108760f1c0e18eed00e501c6232805301e6405c910843b078e049420684151dda02f405692e91be601cc0388041145207a4781825d0116) (ReplayFast.packedGroup 6 0x4009801501c203cc03881290106007c04484c5016636040a38c508167046c2628001049a03a45ff8fcf0a56052c6b4408987d2124c1c08001188635dc5dc8bbb0852039c08a81770e8a1c94800918d061239b402c8e40803f0e0400080d50162007c0a180e9011235ea041c013002a038407980710252000404180b51cc213141f491a5048e03a48f980011ad207346a44083802a004c079807102520e04000808502c2027c06a80b1120e23fc26c870b121e1a24727407181c200d4092808300e2038401a8125010602cc009812f070203cc00a8001010a02c40a1810d0892053462880891ced0536000870308da312c3d687490a55052e09c87428287000462180891cd104be00a812980023892059c0b301c1007e0008bff003e312a079cedd01c1022607384c1027a022485e817c81c3005404340d58002388c6c0801f1ced02d60008e4e816313042628e68813f04d409e8d7a802b004c1468085002a027c058814d051a0e8c26786b703121dcc7c5839d05c60c4c18f870f016a102c28e40b5851a3f0430c8caf04ca19e2058c0470251027e009809f002a1fbc06a8329025e102c351845f01ce015477588c9016246147ee81a31c46389c2ed8968813f00541f58013051a02140a18329029a02d42cd814b08be067c079896507d6166c0a584930d4648044b6933701c2027c326896a833f0f1c2a3414d87d60e8c07d89730d6e133c0d784b0816b050c05a80150926004c0a6819e825f04bc1b3419f88be3b74351896d01e625944b4809f0bb6388c3438c40813f314c04f8c44829b00d42678273025e4af428940b5802a0fac009828d202e4a9c09787ef0d46117c1d1896d029a0fe44b284c9098a15647398e6f09d6259c15880b4829b0054009828d0fde0e8c22f9017025e1a8c2a3896d0fde25a42bf82b106ba02d44b789670d9e161c7314143802a004c14680d50fde0e8a06ac143002a004c0a5845f01a9052e2678272828713cc00a4129874625cc3be40f38992131462240d5865203060988c5911c5005606a8e550286004c00a80c101e63b7406a8e1f049a48040944143820e0302094c38101ce47fc02f87290e4e1d7c7bb82a90a561764732410787d60192079c01301aa030400a83eb01e6041c03281b31c61041e02a8e471f9e070a079cedd018103560608035002a039c02a8013051a0214260813d07ca1cfc04490ab0e621ccc08987251eee4af40be838108be400470a80d51c42387407981431ab503568fb8e208183030400a80550355030600980d51c3e0e0400a80c1008e33247e78cb48183004c04281610726015414688ff1fd6030206ac0150026039c260813d01121ccc7bb869502f9005606a91f1186e035400a91f100263b7461a8c250e0630e200ac0d5002a004c1468caf04ca041c0a692011826089c62381fd1225041e009828d002a099465780d51f06488421d8631081a10540838cd31c3e0fac72484c5033e06f45be8b7f1f463af417e41079986004c06a8f830295035600a810701aa04a461b41cd8d12046c0b6c40f0ed104a600a810701aa004c04284c1027a04a460a8e23186200ac3968bfd040a310408d90f8825304f42608015020e03540098085184a1c0c3968c35040a2fe206ac013010a405c95380d5022604bc09283a702c205b470f81cd098a04a437886b11211073671d8d73026a1e0a0b6c13d12161e0c2ec8e32820f0054009828d195e09940838bd5029b0a34042813d11f63f5c49883811799041e6618013020e052c70f8c8d196a332426283b6829732f43818ca8820f004c1468265195e02140238161020e323465a839309e22a6405a8a9c820f0a34260813d1536134c22f863a802b0fac032801481ab388c0099017025e04946b7801f1c8e0b3c733401599860fac032801500262f447c192210876103420a90f3020e03540cf41079992130409e80d51ad61cb465540d588c2019a00ac3eb002a019612b81a11ef20ccc0928242803f04d42dc4015838a007c0b680150226068431f80411962103c8768cbe802b007c0b68465010a068401d809d0c7e00548c88ef90e820194749401f803e32f41f5804701aa001e003847d066503560428161029a004a00fc085003e445c0a58c63022a2db200fccbd010a011c0b0803b01aa041c1f58013051a07341e58f350666114c22a911108421834141827f0ca6141c00f41cd810a05840a6c393029906f614683810d12046c5128a31037a28aa0e1cc411c7e1cfc73341b38e7e442c6f541ab80260a349008cc117a2039c100805f0e423a440d280890bb2334a0d2c8d325463bcc494419f898a318c08b924f0f461fa465f416d98c60e4c0afd0fd1961056625b9344829b33042ec890a81ab109c06a92e2829702140b0839311b5051e073817882733dcc34485390b2904762ec835882231d1c0bb40e98bbe1e943774077805e03d4191806a80eb242c47c829f11fd019e5ba8b771f4901161c08f188027011476e8c9b235e021c0228013008a0fac27f8077008a0fac03a808500ce1f7c96b851b02c20e4c66380e91982330c27585d7154a3b4c55140e98c9a330203ac04504a601d2060c0e7118501d602280751f0632c203ac07500ef2f448a180c080eb13cc022c001008a01dc03a8e0f194a47141678d5680eb01dc6fe804500ee326c074811100ea))) (q (ReplayFast.packedGroup 6 0xe40008c9b0bb2000c1138bd10402331c326933715a1000e009800d0002326c2ec8181205e331a000c039003612e4006800709ae326c66085d90002089c55e81fd23fe2f2a000c013007e006c00384d7007200341f584b919361b2c2328001010a176438f8bd104022af400186db18c615fc87990c5027e27bc06487188073006c009800d244210ec274840d193600e43a885c08073001c3f88cc68037004c900801307d60034003801b16fe2df46688cc9193e135401c8bd5040243cc3f88453084e10644889337044e27aa01cc3c71f35006e009800700722f4465e801307d6003400384d50036326c7d78419025a3bec6638409097e010c8ff82271245010e229806680730fac1e38f9b1979000e22583e515ce0504397873300b63dcc3d980030bbe127c2e380fe801b004c003800d08ca1fc490083eb0afe09c401c8ecf1ee213940f98244807348041f590f304e23b3c30383571e5a0aea006c013000e44543f892011c96394499b800c8027004c658401b8fe2001a009c007243e004c6618007222a32f465f8fe70f1a3b1c207868f1951004e0098bd11986001c00d803903ce323c1d38cbd19821fbc35190551686175c66340398036322465f8cbd0e1232a200dd115000d004e6618bd1000e03c41b98007010a068401880130c4e006c3f78cc1197a318c37284eb081e415422682f28037330465e81d919521b94275840f0d120bca009c0f10afe13540968047204a064c18688e702d1001e00380011b76027c021857307d62e6404180530a6a0224009803920f20664847822704b6119c8ad91372202168c27d830f01c24d7c306801b0df61bf420284072301010e0038db90086004c02990f30afe021404180390e3e01c40038db3172a36dc1e291790a5a42b42829359081a10d469f8db51b4219443d1868e816302c48794043800e36e4029801321e6159c0588089000e15fc02183eb1b2e362410085d92096092c394875f0e360a8c84b854a816315fc12b8fcb1ef204141bb409f800e014c9008db68113001c6038083a3e2014e0038da507d6014c19984490026096c233913709d219f40418089264a19fa044c46704b644dc31591a522b6159c1f583330afe2e640388007181236646e0802905e2466c27a8dbf1b1642141f284010b19020e029801308ce096c89b867d09d246942b383eb0666112403880070a6a020c20783b30f1a3b1c23784b7079a4592041cc090dfe3662029c0830026159c04481070036001c02980430cca3622044c56707d601c40038d991812370c88580651b15020e1f5800700264a9c80b833302263e0422484250106103c1d9878d1d8e0564238408380e2001c6d940719dba004a029c007180d007e22b82fc8037001c6cb401398ee001e0008013003e001c00d80e900e202cc30b907900a6020c05a84c5028e185c196800116ba2d7c09d40839aee2ffc6be8d6103ea355a029c00120f202c402980890106039c0bc8d7080e33b74059401b800e007c0798071003646bc0948001013e30cc72080e7098a05e204fc09f059e04d40008c431c56039c8c6811507020442079c0132426006a04fc0011aae0b3c707401b803e001c00d807180262044038401b8036000463682cf199d01c604f800700e2006a04fc00701e6007c04281610796000404f890081e70004003801f013e02140b080e9079a2402074c013242602ce0438007a68a004c07984cf000e185c26583eb0ae602cc9b0400781e6004c00383eb0ae60214074803505fa102c24a835d1652119c2b983eb17323cac4f240e980260fac2b980f3000e03a42ce812f094616fc250845b1d260f342aa810c81d3004c07983eb0ae603a409784a30b7e050e2a88e92825f0fac19940e981e603a4009410d81e6133c265801f20ca04c462c88e881e7004c7f09345002603cc30b803d065a021400f8161000e15cc1f58b99021a0e4c26c82fd0e3e181c9af86b30e02201c306890d1206101c2188904821b004c079861707d615cc7d784d313b2184419b40f3800e071200ac3d50b39001e00983eb0ae6007c00391f1254e043417e8ee5268a00548fc80b3894627949af85f50b3900561f5857305fa181c28c84d9051e4d7a003d2a7268a004c00380150fde0fac2b980f301661672074c3eb0ae602ce1ae89d8802b001c00983eb0ae6007c00a80b30792488421d841513b21acc23183328167004c003801f02620054953857307d600bc8488b9905fa181c9af86b30d72118c30e84052126031c074901b06ea1672003c0130ae60c341f5812f000e004c1f58573016604f61f587de825f007c0428161025e04d446d8115195104be00f8c62816702cc17e4129800235dc6b48fcf17fd04362b983eb05fa405c23e934481e717d41ae935e8143028417e40e987d615cc303935f0dfa4d12070c9d90c2244d206ac3eb0ae6286431b859c816711541f58573011a167423d9344811b276436282c905de3c5200fc013100a007a044c0011c560e040a14083800230ea038c00118761cfc72b401f810e007c4028012803f004c1b080710106007c08d91f1197e42ac5e8407180260d842b983eb05fa112400f8083002632fc08d8cb1027a13147dc80710f45020e009857307d60bf422b8cbc80e30f947488797011a127c13386a91439007e00988051951005626c93448027) (q (ReplayFast.packedGroup 6 0x1f443cc87250e9a3b1c3b081ad000a06c4154800b033a0e1c1bf805702ea039423b847105a20f3c3b185b30ed5044610783a71249014e8d780b2806f0134029817f0222052c077814d006e05646f981bd8236131433d414d80a646bc0dc40538222052c0778053029a4d5c110819e829b052c077804d0299014e0a580ef009a05340a580ef037a014c110c0670331014e0a580ef0002014c93c81da80a7052c02980ee837b04440a580ef033e014c0bb411182223e0482081b882ff07c401b81928223052c077804d022205360d7819300a7093408d8052822305fc077814b0b9e15b408d824d1e9a014c021811123fe121401c414b9dde04fa0a0c8ed1d9903be76e80ea809b46a40a083c7009a050407783c71db213a4856840d202e044c8d282471d2e1f347638eef029605a20a0c0551dba012c80b81131dde04948d78143081e05040b48d3f031e11341b64141898a103c0a090e50f561f3c0bf931d016505060e7807103b503be02a8141078e3b6427490ad081a405c08991a5048e15b40de8e970f9a3b1c83780ef029906f68d783c7234a091c26284831be5052e14d868908ee413425b91830295050676e804a80b7050411083c7037a045412584ed00b61ce20a0c141078a08860a191990229087e77781188433493c3d2935c842b1ea429941679dbe059a109c05b0f9508462758ecd0bb21d4a106c3f304de01ec750820d012e00643f24001800210b2107c00115bd08260008bee840f00045f84205800234c20fcc0011a4d07d60008d1483e7000467d41f180022f820f4c0011a65079e0008d1e83b7000467141d3800233920e7c00119c1072e0008ce6838b000468941c3800231520dec00117cd06e60008cfe836700045f441af80022f8a0d5c00116a1067e0008d0283330004680419380022f7a0c7c00119d906260008cf0830b00046744181800233f20bfc0011a3105e60008d1c82ef000468b4169800233ba0b2c0011a5105860008be482b30004687414d800234b20a5c00119ed051e0008bea828700046904141800234ba09fc00119e504ee0008d3a826b00045f6412d80023492094c00119f1047e0008d0c823b00046854119800233aa08ac0011a0904460008d06821b00045a740ff81fe273c577843f15d103fe07f89cd08722bb207fc4330862274a03bc64100ee0bea079c96112d610c44b140e981c225ec4c6843f119d0386070898108722332070c4330862235206ac017001e02fa026c04d01670004688404d973a02ca025c04b009a37f2059c1b91f9901360008c3521ba34aa025cc3501e602cc075804907da4c340258f7d1ebe0d4c018933f034209f41d78b7b04120c02025c5a70b9e0354025923101c1012e000828d24622e3c5c88d1b01fe0064026804b01d2405c1e5921d07fe25a41ec818d07461c34169810d044103a60008383070203a2086c369055e091207fc001202e044c68d83cb005a01bc03681f701c60ffc25b818b19ea0e04154875d02fd035607f80011a6a03546f691991c7903fe00080ff04ce3df469540ff800204346958049051a3df413e80ff1c5d04362e7856d1d961f443b082a303fa37a2079cc3501e6393207fc033078e3a6a079d213197903ae0008d2a81d334dc94d8cf481c3000462b40d5976a440a05ac22f004502ce05a80b281930fb47af810905f902d612391a5197902ce12380fd17a5029e2ea917c80731614146816b08ca1a8c1d183851ffa00e204fc45b0ce20bf2044cee109d64aaa043c5f3067902160008d3881074c747a5846c80e327c47a5931c80cf14ac7d48fe680b707ec01387250e9a1982029d31d0d120e0402187cd03ee1dec1668f6a8087173c98e8381249100e67f18e2680371fec0b2401387021a2408e40078bc225c2000c0011dde001a000c087268a006c0098001000e3a4c1f584d509ae0c3c83284d709a20fac2b983c501c23eb200dd3450002001c26b84d1002615cc2ce850107d6006a009c001000e04ac009800107d615cc00382fd00720c3c9a2862309aa134426b921525761d9402180c2807315cc1f582fd0b3a4d142b984d109ae195c2a782c88027001c90f934500020fac01c830f0ae60bf400384d509ae004c021c11f052d004e00380010072135426b857307d60bf40238013059214a41878b991e4e3c5c35080a1018617e40c280eb065e08fa01cd345002600042b9859d07d60bf400384d702860b22009c007243e4d1400083eb0ae6001c26a84d70026047c01c861b0b3900e6003800109ae0fac2b986370002001c009811f05ad004e000800709ae13541f58573002609e40c78039008616744be933b0185010e1f5857304f22e64029907125c2029c0f885bf09ba010a023c62d0ec9004e0008573000e011c2ce84d709aa0fac009933b0c66030a009c0010ae6001c023859d0072135c0788013044e016c89a83790526089c301405b800e000401c80f100260614023800700023acc50e8231047e135c2a182271c0e077403a8d7f028239d2009c001000e011c009405387d600ec2868a0f03961a3489b404789ae0fac2b9801a808715a42c480c28073135c26a83eb0ae603542fa935f134244d200dc9d90c22077a009c2591d6500060038eef000100369048ed315e1000e2268119250d0006000921f000d00066618013240232fc6608013001a) (ReplayFast.packedGroup 6 0xdc075811d022a0b9c04286c7025a04960c8800121ba010c26c8c7f01ce132409289f70daa1b744fa831f13bd04b6000803707da173409484d91322234c0da8437131504a600082e7032104960b580e7099213644f9411d806e047466380eb80020484075411f9d5e000208ec081198d0456000808506560fb408c807b05f62ecc00083ed023201ec042832b05f604543eb8b94822b00041f6811902d6045208cc001009e054c04941158002021419583ed00f63c4417d80010c82191c04280370d8e01cc86e804301ce132408a811917822efc2e689f316fe020426c41198d562eba08aca0113d2280c4fb86e115c62812083c10713fa271c2a089f8820f041c4e2853d1391041e29f854913f503ae1f684d907f902ce985800081633a94000408b8002118409a408580020fb413b8155012d01ce2b2800080cb00a40ae8ca9023631da031c19d0cd5018621789c080bf234c464829f118901660308000808b2d94215403780020fc49794021a43e31da009d33100010046314800180023f840e1400180023b740e1400181d6070c7778001002200840218037008a004c0c485d9098a3edc3918f730f92164c0bb4045806e0004010804303863bbc8d78045031e08440b440459d9a1e4439591af037a3edc6f9403780020044010804303863bbc8d781f503e606b40fc40218022070c77791c5004207cc0fc81850c963e0408e402183863e040e191a5048e405c08991c50022000429a8eef235e083c0228689004217640098037031d00862cb80210f9611343c5853303a501160bb81690332192c0ed40218b2e1f2c3e6878b1d8e14cc23984c5031100460008535038600d48d7802101160f1c11a91c525620044039838b05c218048f88ebe8043011400081c31dde46bc021808507d601640c785d902d20084032821f09da084c93f405980b2010c07384c5010a000402281c3235e37cc031872300be07fc05881b880c70fac7b9849d08d9016602180e70002011429a81c31dde46bc2ec82010349011600081c31dde46bc0fa81f3008a010c1008fb50e4e3ddc2958e22808b070c77781f3235e07d40008535006a46941e3843b24424ba471192b1082a28a41c080730782018c5828b0908722772000c001040900160fd81aa8003070c77791af000a041c0008045031e06240948181049613c4953874f008501160e191af01660004083824b008a04b40e68178808b070c1258045000a05940e681e6808b4a9c021910b0285000608381c3000a04540f48eef027e46bc05992a70086039c99a84b7235e06a41e2814d07d600d429684f709d206bc20e8415081a3bbc232824b03f6495c0228119257a01647d181590c42125c2df85530002285208cc4b7024a086c10c81da808b046c0224115820e070c0028eef235e0714094813b049613141f581150396045c0bc81390e8614ac8f98042822b4bb40e141078386001408a813b020e37b208ac1190a12045208cc0051dde047c1f592a70086067c0328118833f001408f8107033e06f40cc411f810a4cfc08f41e384e24d547b841d583be2c4a042c1c31dde3f840f480050086388c0f991af006a07d40ea81f901ce14ac3a187450e961c9480080850a1214b408e84e9004e07ec0f1920283ab07a40028fe103e6010c8d781f5039f019c71141b3a61a0c2c7444099813a024c04b85bd001e013c1638371212602620d8c215241d06be1e291ee83271904312865d05be295a0aec44b02b9053617382f704464b220a5d1f907da01ec13d809707fa47f425584e2826b15dc086c3ed05f9010e5e8810d1cf6010c60d410d808607c42b3814c80873f84777810d180e3b748e28bf90086131422681351f0230546078083182d04d60868f812662064a086cedd008604347f08c38821b309409a8eef180e3f8414683810d1206bc61593310366052c351810c829704d47f081af18560a340d4933103663bdc34483ed04963bbc60384c5029606c41e282270f0a2b040ea8083238a11345fc41b38b9e176475783c5189d06c6262868907020a340a583c5044e1e1458a8ad301f60d3c38681d513fe2d1c21f807082971a2408d814a835f092c77781cd180d04d61258eef180e06bc3448135039a30aa09ac14d07d63f840d4828d1dee48043c28135044e17640fe8ad2808706cc9988042835b08040d5d2691fcd06760ff82011b0505fe0ff82011bad058628e87bd0d49057625c9154829b0534002820682b30bf424a845b204d05367f082088297120c1e88474828f057491d40578d86057402b411187da1b62086c3a3162903be29f8549162103961bc81de809b15cc120828705920f54026405b845a1b2402bc379012d014e56a8ad10d9a2b4a026cab10b39010e0258c42806f073c32581b8802746bc0ac400b939627142d489c6800b03bc0a580370352014c125805b000a009c0fd804300263a5c3e587250e9a06c400591c0802713a42788ed902ed0016026810d035600140a5803700a6092c2e780ef0ada06bc7a6814703de01640e68160800b052c01b805301de01340028135002606ba002c585006e06a40a5805300b6039402b800481cb13a476c820e80af07ec013824b0b9e444c74b400580a6052c01b824b01de07ec0218027051a01340d4822700b6173c2b68585022242b476c840d09d23a5c3e387cb0f9a)))) (q (q (ReplayFast.packedGroup 6 0x211463b8f8100024cc401b800100b2047c01e83bb0066010c031822707da31dc7f08515008a018477f805b007a3f8477f8515000200dc55f8fe1007a0fb476e904702c2136423182fd032608cc3888c65012d01660008037023e00f41dd80330086018c11383ed18ee3f8428a804500c212dc77f84e900b2132c2678d3f001a0e8c99886a300ae2c4c7038dc71ba6373c6c98e270bb2080a030c9eb0c4a145c030812301822ad2022c001008a06d2019c00107da01241e3803300de487403940e19fea0002003c001006e487c1f681b5007a03fc070891d01b63c0c7798007119503860008037243e0fb40da803d077604ec06d8f031de608ac18d80e101e60a744c540ff8002487c1f681b5007a04e41dd80ff0277248448f842f086610c449188c51256135c55b40ff806e036c7ff8f031de603fa09cc037123a3ffc4994135806e3812096c0371bfd049601b8dfc818310cc55c40659fda000201fc001082e10441f6806507b900f68458037018200f47fc8013026a00fc56d812d2442082c06d8ef304162b6c092825d028a14dc91f412d85ba27bc7d540c1807a3e046604087806e0e8c22f80c0807b00dc0438e01000200dc059812d099e135c0439221044e004c09a83ed04160b7438687071f5a45ac17282e1007a4bb455f8df302c6025c11881a2807b000401b83ed016604b426b84cf2442089c009813504160b74043803d1f5a47448b582e10272107420a864109a62e6c79f8a570a8a043209cc00101aa02fc9378092825b00dc9108227002604d40969337041504b604380f9806e3802043c037025a48841138013026a02cc10580870af21a9c3838656810f00dc9108227008647fc09680f9002602cc09a820b266e135c0438db8826b0004949853100a23a2207cc037025a488402191ff044e00040b5804307da039c46280d301f20c940ee412d806e488402191ff044e04b46db80e7118a3eb47768cc0825b00040098e5d01660fb490f84d70db2394c4788e5e825300dc5ce406580020194240810c824b00047988b6523e9048e21e84371565006e01b801a820f0c9423540e580020fb40d940db800201440f28e88816f00dc3688cc0816300dc64e8df3023631c2030c9bf00c2270a044c0010d26039404b40878bb224a2042c0010af6021203ccfdb0001018e01b806280e7000401b92eb0066012406d922108760bdc0368e9b037602da01bc0011cf600dc0398cc2809f32fc6318c77026e042a01bc037243e46bc65f80b1006e0454044864d002646bc6628001006e013c08a80890162175c90f8013108a46bc03c86c7010e135425b856d07c61aac0838cbd0d061bcc404841f117a478445d40b18002013c8d788451981021e65f84bf132e1aac662404f806e01e4027407b9912093c654407980020fb43f1404f800200dc1f683fb009e0e5400090dd04de0aec10e83cc809f000401b828d06820fb403d8f4305f239ec058403780020fb41fe8001235e021c027807904de00da058c001051a0d041f6807b16ee0bea01bc001108a0a341a083ed028e2d9403d8037012e048c09980b121aa2d8c5bd8b6921fa2dca058c0011d120fb403d803705ce087415d8131251a0352043c04f23f200040278125016201e48d7803721ba318c6638cc1010e32f2085c10b18c5021e2e58086824b052c00040b1a35e3312027c04f235e32fa03cd1af009e4b5c65f404f800202c442291af19620ea40928c77026e113c03c83ed006e042c26087df198e083402783e31989013e0008493006e08340278cc50ad61aac4c34125a35e041a085cc7702be32f2083c03718c5013e00083ed006e09bc75080970032013c923824481630004137800109260fb401b90dd1d12025c02781c902c60aec15c82511df902268d78cc6810f1a0c021856d011231dc65884c70f561e9c3e7879f01ce163c3fa817a810b181c086408185ca432a032c4170dd900de000933100ca02c400c8037000201940428081261e044c77b80a9197902160008065020e02c400c90dd0086039c01bc00101020fb41fe84d7051a09d49878037023201cc042807b1cf609bc043805b16d23b9c17d82bb064605843884107800202c400c8065108a0fb403d853101020ff426b828d04ea00dc08c807321ba041c09284b504de021c11e80970572016c080837d1dce1c2c4dc89b1135e26ec085858b178d04969598000820f0004058801900ca21141f6807b0a6202041fe84d7051a09d49878037023201cc042826f010e048c02d8161024a0aec1be8ee70e1a041c5d18bc3172e2ed43b68bbc824b003c00b8851133e1c42091c00121ba0d3c25a82ba823b0ce41a6835106862bd2032d1af0002019404083ed0232437408e816b096a03e41cb8f40823b020463b811589ae02ca032c037235e32fc0008081261e04548d7800121ba010c65e8065196104560008149032d0206000803701020fb47a9801903c503ae26c80b281030204000803707da0ff407587d709b103ae00090dd07da04641fe834f024612d486982bb04620af2040c001010a00dc3638073023a03ac0918081197e04549168cc4822b000486e80431caa36e407382a51cc103ae000811d022a01cc01b80850d8e437402180eb025a049409484d92316334c35592d513ed0496000803701d6047408a82e7010a1b1c092412d8002) (q (ReplayFast.packedGroup 6 0x4c404188eb0183133c0434083a43e03cc01e91f900c6076c0fc815f057e03043268a5880e3487c62c80ff000e487c0388c731a7e31d4226840f06d901c60038ca9098a020c038844d081e318207cc0730092025207bc049005e02d404a40f5809200bc049809500df01bc49f804280ab01540a7406d80aa0532021c06d008501be037804280d701ac02140f181ee010a076c0ed0085037e07a8042819f085c021406980d2010a066c3cb0085032e0788042805b00b4021402f805e010a018c031008501260248042809b01349a2408d87ae0232043c16b010d032636581d4815f064c9af409f828200f2022c09d0089015e02b86d8807f02dc01f409b8c82041a04cc67d0239024606581e2808f11fc023407780e61f7a036c04900d901be024806e80d701240354063835a010a030c201007901760038ba480b70c6c0ad405380e6016c2c186730219011600b809b040900f605984b7007a03fc05991c500a601142678125089611340cb404581fe00d403f803d1dde004c05980530892043411b81e300e6057c26c859900ae011458981da80af027c02b405381fe3bac089803d004e00a48aa8124808b41a40d1403f894612ac1a28096802b0054067403d9dba03fa013c00702a500560a280b7037a08ec04b400d87be01cc8ba801507f9002e2bc810c800b06a40038073000a01240d5802f03a60c440058b77196207140068cc10386059466281c92332174c034820902a2330c18a857901920cd4654400b805e0124188807303a606ac0ce90171dde01fc048822f0466008c05783af021a02b4055926f00ee129406c40058016001c02180271dde47140028db31b4a368469f8fe1251236e2002c0271fc2001201bc1e703b9001602180270016001c009800503f638bc70e8e4d1c9e13c41c085cf00c5001602181fb035200f400285cf125200dc4694005800e001471a403d800e001471b40278086002c0038cb1197a009c0028c76804f002c65e800719622dd45bb804303f6009c039921f032232fc0ec8115198e022425d840f1fce251c3c687910cfa1e84395844700ba192437086cd008202540298a01127e024a005cedd001600ce0708c768017001c76e8cb116ea2ddc039800b001a010c0fd910b1f6a330c393851f1eee318c19f8cbf24be32a2006c3cb0389002e0038edd198207f40b581a900e6002c661851f18c600340a683cd137a0cfc65f935b026e2a42006c0730092074c3ef8cc70bba0e241fe88d303ea25a2005c007196246648858cc503fe010a003c01303323e040198043000e011401f800d00c203e40cc8fe100e6061409a85cb025a063c09b80e7007a469c55f81af02d63bfc0bf805b152a4d6c0054061a5da0662006c03f01fe00fc06f8099007a01140098fe1019a0eec0e5800702d601cc7c081ef0a2a3c042158061099e00340ed805702be2c4a030c03d0066011455f81af008605fc0304099807e02620ccc03f01fd046e262817680c7092c03182a8807f046c0228033008600fc8ff814d000e010c0b58ca901ce0e04462891b230a077208dc045006600fc0a6804323fe001c039819912360e0408d419982d6079c0ee92ee82370114019803f00863f840098e2301960d9201fc0330086046c1008007008a05ac073803f11a64a8c0cc8928807f001c019804301ce046c80087271eee00fc295803d0a1e1764711403f9f0232f401e850f1986001c019804301ce046c80087290e361c8c3e48201007a13a42ec854d0c9a083c01e850f09fa14442748b7716ea00fc80584890cfa08342cb420f89a6331a08dcf81008a083c01e850f000e00cc02184e919ae332c65684c5049a046c344852b0b2a1d0a107c0451dba330204cc04501f1000604c80008323064400041118222000202dc05b000100de01b8ef082ff00dc0bf405780ae0002086c10d000101360268000836b06d400040c981920002106c0370ff9082e01b838a841300dc85442078ac20002102c64f0001069e0d380008407164400041ffa14a00020fcc037070903ee01b80fa83eb00dc15541f3806e09220f8c037144d07a601b897c83cf0d7c00041e588d20002048c0910001078e01b8df283bb00dc7c541db806e381a069c0d30001074e9868000839b0d6c00041cb96ca00020e4d0e1000107167e6800083873d1c00041bda5ee00020ddcf43000106e680680008367433400041af806e3ffa0d6d231000106ae7be80008243048400041a5851200020cfc287000106767af8000833300dc7794095812a00020cbc0371aa10146028800083270fcc000418f806e35320c4c0371945061601b8e02830300dc6ce417b806e2daa0bcc037173d05de01b8c9c82d300dc6cc416584fa0002047c08f0001058e142800082c300dc1ce415f806e0e8a0adc0370749056601b839e82af00dc1324155850200020a9c0371be9054601b8224829f00dc1114049809200020a6c037044d052e01b8c82829300dc6c14097812e0002049c0930001051e7448000828b055c0004143829e000209fc15b000104ee0a88000827300dc64f4123806e329207fc037193503ce01b8c70818300dc65040b787e20002039c3ed0001018e01387590eb61d2c9294045908a0002003c0451dde001a02cc0371f0a326a003c0011d5e00cc02183c5016e00dc02283c50066001c64d40458002) (ReplayFast.packedGroup 6 0xd1c464807702bd02be035803d001a01dc7138e230bb6234a046c8c111ae08e404688c706a201dc03980e101122364057866308ca0bfc36981ec811b08e446b88c100e6038403b808d069a02be0af88c8811b022483488d914ba2352040c0e718ed01ae070806a80bb01740dd406b816603e42658073011a012403981d301260814972808105f2035c07c803500e6012407a802f039a0334105806a811b007c11d90d2809b00bc035401583e2020a006c811002a02bc03b81f902d6057c006800700e602f432f808d023e06cc0a3804d2526032448d80db0b920542064c96901de397a00ac0af02d60034172811f000e01cc0d98015040902be05e80af001a037403980e125ae01dc044815f0d5a3962006c0bd0d4e003432084f5019502be05e8035015e0034320857911e60432057c0af0166124c06f408d80e6032458981110d7e15cc097808d2261037e07084d302be01cc05e85790cae007c0648b1306f6080c08840af81663f840708465015d037635380bd81be02ca006c0bd00e600d400684d30d32299406e8306801b02cc00680df88f6002a006c035034e132c08880e102be2c4c0058bb30019037627a8f3e817b191405e80cb80e600d418340bd8c8a18242ba800d021902be64084d318f102160f3815a80cb00d403981d301ba024a02dc1e700b501660708036808701cc029813d03bd00de01b805900c604ac660921f006e045402c804903ca018c0398089008604ac065802f00d63b5c90f8cc70c9a03fc6628cbf0bba40c201bceef006e330a021c573010a02ba01bc043017a00f403280df006e1c240f140dfa43e3bbc09c406580e602f401e80490126050c07c803501be04a403240bd82d600d403980bd1f02008402480f901be024c0a18b7700c902f6021816b017a03947778021006f010c777804903ca1b9402181b11bda033401b40e59dde010c05e840f21fe1e34763920f01ca1b9205ec40f243e00d403980bd09e2092c87f878f0f9e415c72c84d700b2012407c802f019600dc03580cd03ee036c0a8820924ba06d41738323032a066c3b387da80b305ac02c40e582d604840f28021009102f690f8eef1919010e0b5804300b33bbc010404381f2012c0b18e4e806f00bc0658042804331dc01e802100b2169c01b8007022a014c2dd8cbf12f2331a053c1550276025a02cc037198a001c2dd8e92806f00a401a8b77197e039422584b91fce103c4a3878d0cfa3b1c02c8cc5034a067c103803705ca330c05e84d70ca9016665f80e51fce1e347638787005212e422589470cfa103c1d4807301d2330c08a811f06d602243538cc700b2157405340e9817a173c88784d7113103960708cbc81c700a4061c4c3128d00de08a812f023e4d1422482c9096e251c2a8867d226100d6059803501c2134c17484cb0c0a1b1416f815b0bf2196c2a18bb0806b038c01a80c3000e2c642fc82df006e02cc7f080e5243e135c0c5860b0cb603a2072c2df05da0a4446680e716cd00de0718007163200d406182eb05d20b7c07280b31f02015401b818d02c103965c28341000e2c6401a897f0bb6173c07180c3022603940148b7917122e2c0ae87ef16f903960038b70806b00d4071c049005e0c4201ac00716320b7c17682c50596039414880c5006a038c5bc40e59dde2de400380e3881e2dc2061c00716320bac16f82c500e6038c77790910186003c01d802f012601540c18b71006e103c5bc4037868225fc01b891e81c7001c58c82df05da0b1416580c3018e0a44017405180a205940a340df806203c406040d180524552067c0df0183033c03540b98092037c07240b780e6113487e811702664424024809281470c941484099862a070402a40719b8646646c5406185ca035c06883af00d606dc1054037853e258200ac0730a3d000e00a921f25ae02dc0018049012604cc008c0070215000e96b80110006041c65e40039d0a001c90f8c5918f231cc69f8c750582113400191550cfa1a1c30f84b7190231f4051913f0e290046003921f25ae04c462c8011006e26cc0738c791a7e31d4160844d081e455452284370882291c2018a4e806f4b5c003921f02623164008806714820184148813f140e01c401b8171099e2922038c13118b231e46398d3f18ea103c0018a4501720262030c007243e04c462c832506420c5c5278a13147601840388c7918e634fc63a8349000501c690f80370d96133c0df8a490702046a033c0fb010500de0af81f91481004696b921f18b204c4038801101f6057c01b8083099e019c07389b7098a1fbc6674067a43e1fbc63f4037a43e02dc024802f03a607740b0831b00d5004603880110092030401b800700cd03060e18c6c80cf012405b80930266487c0e18c7f21fa32e201bc0490386333a008d21f0262316401b801102ee32ac63c838101ce26d2008c071243e019c0088c7e806f487c0988327000e00dc0e58291062e019c6398d3f18ea02640014067807a001c90f813118b20304262806714aa0e046534037a43e038c0988c5902ee32ac01b8c7880e3487c0988c5900e205dc0258cab18f2039c01bc381006d020e18e8290806f487c05b88c1006e238a038c007243e04c462c80710106041c63e8c7318ea103c2bc810d23f2057c64086870706296c0238a5280cf019c884844d18bd041e262921f18b2))) (q (q (ReplayFast.packedGroup 6 0x124049802f01f200d400391f9023e01147f081e1004602c40f5800b26061d0407680b900d2026c493817880670024039800d0092024c0178027000e006c0b5837d03c600cc7f091f9023e011400593030e8203b405c8069141613e2019c07300360034024816b004e018c0198037000600bc02280230342001c711807b074e405449a4037801200bc07c8049006a001c039816b01ee055c04e80cf00a2007c0988c5900ca19042ff88e8806700bc0398eeb00fe3e0407b8051008a00c605580ad014a133c026815106460362006c01b007a0e0400680fd19510036004803101b6026400d816b004e00f41c08035000e00cc01b8fe106d6047c0058579001a01542ae85570b3a3cfc1908697008e42145044037803605ac01e8381006200cc29a80db0132001c7118ca9023e016c009855f2216012c2e78e18806701b47c0825900ae388a018c0010036009c01e838106fa0a4c01d803700ba24a401881630462024448c8e231fc247e4029892f0b8e174c656403180ba006c0b58027007a00ec01b837d052601cc29a806b00be05d40b9816f124613e403a84cf011e01140188033017602d2018c0010036009c01e838100ba0df4149803b006e14d4035805f046224640ba892306fe06fc0188707007d01ae000801b02d600f41c0807301a60a440518317006206fc019405d803600f41c081fb1952016e7c08dde80af001c6538081013e32b2019c0330079012e00089a3037e253201fc303125900ee01e8299053a24a201bc9a9007900ce48b829f129900c601e892b053e268a013c1f90037006c0138009000200dc014c0071c71009e08a801b8036009c7f080f2804f03cc00481e302d20604344803d004e00b47c0807f00fa0524123811302d9006e00d8da10166004c0188c771fc23e04014803b007e002400080332582371a01fc0011baa133c6e5403b8002374c2678dc880674c7483187ca805312dc00480291ba237143848d9080530024038844b005100c60048001002602cc25b80071b42369c6d88daf099e36a42258c77002e36b4344931d0f9a3b1c8e286e308e500a601480d1069a251a00fc02f0092033c0e6401b809201cc04980f918ee00b403f80f70466011417e84a5016500660248073012603e4016807f00fa08cc08182fc802f3f8463b400f800e3692006c2e705ee0152000c00f048e03f40078001048e00342bc85a0801b003c006801a802b0024075400d802e00540078247006a01cc02880a7001a190400f81bb06460742006c6cb003200040068b12802f00540078247000201cc365801700322c4c042805b0dad005e00a800f048e1b2c00b81a120d2075a00bc6cb00e6005c018803d0002003c3658019007e0a74259401580021b2c00c800d002a00c40e380330079007e3208319037500560078247002a3e3c00686cb003241a42a14015801a1b2c00c80010cb22c4a006c0730d96079c01d800d06360562006c00900e6079c365800f048e014401a8f8f0626021401b805c8003003c123800d003e00047718c76800300d4007824700a200340d08ee300e6000401e817b009203e40188093019e0eb2000c0090712003c123800d1dc6007c365801502be1a8c7e4800b0002041447140158012003c12386cb001a3b8c04340018012044c0398fc90016022c084906514160002006c00f048e03f4004800f048e003433e8057002a048c0a581770056103c025818902ce43fa025c00b0892030a00ac00900ae003c123800d003e19f436580770016112403c802b018631e466785d500960204035801511a501e60048c6f1916324c2648389081e038c2ea846f00c61eac37c8dec80ef006c0074057801e001c0f94043800e32c200fc6cb001e010c0048037243e091c003807303e60c3c78b8f1d2292079400f4043a43e048400f401980e60062019c0330085005e18f8084801f005c00786cb00e6079c0f480b303ce06340c381f501aa024a01fc03312d9005e00b800f243e01cc365808916260024007921f0d9601cc0448017006e009c08f8abb007e010e259892d053e25b201fc6cb243e01cc044803389661b9c367896e802f002403986cb002e188c3094017801e1b2c039921f007e150a007c009001e01cc365803300ee005c021830f0d42188c2a1404380ee1b2c00b80b3008600f4589811f09662aec02b829f0dce24b2021c0730092010c049407780121b2c075406b807a0e244b440578d9625b4367801712dd010e252808d01f100fe8ed8667012d00ce365815e803f002403986a31e4e15e4050400f803e003c49e401f80e61b2c00cc089002f01cc02b803f2689003e49b86cf0daa1b7449d89391d5224c2006c0790032070a004c03300d60034089800f1dba000c0938cbf18c63d6c3a187450e761c9400490c8801f001c76e8cb0801b0384035807700e64b5c02280d305220c5c1738035001a007c86984e70476031c0078094801b0384035807700e64b5c022800d01a60a441738035040a003c00c90930486139c086400d80ee01ac070807301a60a44192831705c23b74041800d02ae4b5c00b803b25ca01140218097212608cc11882fd08fe11e419d407780ee01ac0738032811b08cc08640339dba00ca00bc07308ae007c11b8233021e005c04a407780e60034046830f015e231c31780770d3d02be46080e1015e) (ReplayFast.packedGroup 4 0x438c6dd40218036002c7f3878d1eee001401e910b0a56016a00dc03d000a010c02c8021198a006c07385cf0006018404188d2803731dc021800b016e318a005c03b007a00147c0803f221600ca002c00b1fc2006c00280e7098a010c7f3878d0f223ddc3958051245604cc020802680373f840108c77022a006a00fc035003d011601a806e801301cc0224007800e0024027401180120042030c0730231017e039820480bb00d41d540018002076a02bc07303a501560008cdc8007000c4b4405380121362014c00100510146001817c8097001c71b4047800236f201fc009000e38ba01dc009197900ce0048de88063000464a402780e6024a00ec00119bd006e0038001197500360008b8c800b00240068059007a32f46d98ee501ce00146f4400d800e00247f08cb28017001c71a80091c9a002c0e7803c801701646dc4003803605ac0398027001a0124017809300c6000c8e28eeb00fe3e04030805101ee00c41024003803605ac0068033070201cc017804902f6002c01180030089002e00e800d005e00dc026800b007602fa005c009001a007401b804d01f207ac00d816b004e018c0198381001601cc024809303a600bc01a80070262040408c81b9269e0304062815713da121c345403b8c6a428a01bc02f01da02e2005c00900e6)) (q (ReplayFast.packedGroup 3 0x47e47f08cbf1fc2003400380a902b9001e00080030026002c08a91f91fc200940158b77000e322403080cf00120172006c001022a005a000c00b0006000401780150062003400f40018006000401680148003002c0b180010af2008405940018052000402a919900390086007802900b2008402940158016003c014805900fe005411980b300431294086401b8266003a009c00500ad003e00280268017000c07c40058092000e0078003007a002c01c8004801f000c014800300b2011a001c013007a001408a801b001e039c00185cf0095000e001806711a5006e00d8115000a3e0401e800b1fce1e3c3e780211b12) (ReplayFast.packedGroup 2 0x91f90006001c65f40038016000c0078005005a01fc1178eef00320ebc02f40078086001400580030036001c009803b00b200bc004802303d600340668b77006e01340088cc1198601840d8934f22c500360058003001e2ddc02240079fc200ec7f080430002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24007 : (runProg 6 (evenMask 217) (s24007,get4 s24007 0) p24007).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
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
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h35 h36 h38 h44 h72 h74 h85 h94 h99 h102 h104 h108 h120
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s24007 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3882,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1008,(R Z5053 u120 120),Z1008,Z1008⟩,⟨(R u57 Z2067 57),Z6779,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2939 121),(R (R Z7656 u35 35) u99 99),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z4532,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u85 Z1188 85),(R Z5183 u120 120),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2362,(R Z6945 u6 6),Z2362,Z2362⟩,Z3167⟩,⟨⟨Z647,(R (R (R Z4774 u8 8) u36 36) u72 72),Z647,Z647⟩,⟨(R u27 Z1396 27),Z5693,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2579,(R Z7084 u94 94),Z2579,Z2579⟩,Z3296⟩,⟨⟨Z806,(R (R Z4873 u8 8) u72 72),Z806,Z806⟩,⟨Z1620,(R Z6086 u6 6),Z1620,Z1620⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7395,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4020 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1035,Z5088,Z1035,Z1035⟩,⟨(R u44 Z2171 44),Z6827,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u57 Z2956 57),(R (R (R Z7701 u35 35) u94 94) u99 99),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4680 u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1222 u8 8),Z5282,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2409,(R Z6978 u6 6),Z2409,Z2409⟩,(R Z3207 u94 94)⟩,⟨⟨Z699,(R (R Z4791 u8 8) u72 72),Z699,Z699⟩,⟨(R u91 Z1428 91),(R (R Z5775 u36 36) u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2601,(R (R Z7128 u35 35) u99 99),Z2601,Z2601⟩,Z3351⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z4895 u8 8) u72 72),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1655 u94 94),Z6488,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2803 u102 102) u120 120),(R (R (R Z7435 u35 35) u94 94) u99 99),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3729⟩⟩,⟨⟨⟨Z88,(R Z4152 u36 36),Z88,Z88⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5127,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u44 Z2242 44),Z6871,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7757,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u74 Z507 74),(R (R Z4733 u8 8) u72 72),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5401,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2442 44),(R (R (R Z7005 u6 6) u35 35) u99 99),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3258⟩,⟨⟨Z739,(R (R Z4815 u8 8) u72 72),Z739,Z739⟩,⟨Z1509,(R Z5857 u120 120),Z1509,Z1509⟩,⟨Z2656,Z7308,Z2656,Z2656⟩,Z3469⟩,⟨⟨Z920,Z4944,Z920,Z920⟩,⟨Z1762,Z6684,Z1762,Z1762⟩,⟨(R Z2854 u120 120),Z7475,(R Z2854 u120 120),(R Z2854 u120 120)⟩,Z3787⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4348,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1137,(R Z5151 u36 36),Z1137,Z1137⟩,⟨(R u101 Z2322 101),(R Z6922 u6 6),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3105,(R (R Z7794 u35 35) u99 99),Z3105,Z3105⟩⟩,⟨⟨Z560,(R (R Z4754 u8 8) u72 72),Z560,Z560⟩,⟨(R u91 Z1379 91),Z5462,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u121 Z2523 121),Z7056,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3275⟩,⟨⟨Z772,(R (R Z4850 u8 8) u72 72),Z772,Z772⟩,⟨(R u27 Z1560 27),(R Z6032 u6 6),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2694 u120 120),(R Z7351 u94 94),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3551⟩,⟨⟨(R u27 Z954 27),(R Z5008 u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z6736,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨Z2881,(R Z7516 u94 94),Z2881,Z2881⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3888,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1018,Z5065,Z1018,Z1018⟩,⟨(R u121 Z2106 121),Z6787,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2943 121),Z7673,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z322 u8 8),Z4548,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1194,(R Z5188 u120 120),Z1194,Z1194⟩,⟨(R Z2376 u102 102),(R (R (R Z6950 u6 6) u35 35) u99 99),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3178⟩,⟨⟨Z660,(R (R Z4778 u8 8) u72 72),Z660,Z660⟩,⟨(R u27 Z1400 27),(R Z5714 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2583,Z7091,Z2583,Z2583⟩,Z3303⟩,⟨⟨Z815,(R (R Z4878 u8 8) u72 72),Z815,Z815⟩,⟨Z1626,(R Z6094 u6 6),Z1626,Z1626⟩,⟨Z2766,(R (R Z7402 u35 35) u99 99),Z2766,Z2766⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4035 u8 8) u72 72) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1039,Z5093,Z1039,Z1039⟩,⟨(R Z2219 u108 108),(R Z6835 u94 94),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2976 121),(R Z7719 u94 94),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z489 74),(R Z4696 u120 120),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R Z1227 u8 8),Z5361,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2416,(R (R (R (R Z6983 u6 6) u35 35) u94 94) u99 99),Z2416,Z2416⟩,Z3211⟩,⟨⟨Z706,(R (R (R Z4795 u8 8) u72 72) u120 120),Z706,Z706⟩,⟨(R Z1469 u21 21),Z5789,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2627,Z7135,Z2627,Z2627⟩,Z3357⟩,⟨⟨Z883,(R (R Z4901 u8 8) u72 72),Z883,Z883⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6588 u35 35) u99 99),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2811,Z7448,Z2811,Z2811⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4180,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1106,Z5131,Z1106,Z1106⟩,⟨Z2276,Z6875,Z2276,Z2276⟩,⟨Z3052,(R (R Z7782 u35 35) u99 99),Z3052,Z3052⟩⟩,⟨⟨(R u74 Z511 74),(R (R Z4740 u8 8) u72 72),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5408 u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2454 44),(R Z7022 u6 6),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3263⟩,⟨⟨Z752,(R (R Z4826 u8 8) u72 72),Z752,Z752⟩,⟨Z1513,(R Z5870 u120 120),Z1513,Z1513⟩,⟨Z2665,Z7318,Z2665,Z2665⟩,Z3475⟩,⟨⟨Z926,Z4949,Z926,Z926⟩,⟨Z1860,(R Z6716 u6 6),Z1860,Z1860⟩,⟨Z2858,Z7480,Z2858,Z2858⟩,Z3811⟩⟩,⟨⟨⟨Z187,Z4428,Z187,Z187⟩,⟨Z1158,(R Z5155 u36 36),Z1158,Z1158⟩,⟨Z2342,(R Z6928 u6 6),Z2342,Z2342⟩,⟨(R u121 Z3132 121),Z7835,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u44 Z584 44),(R (R Z4760 u8 8) u72 72),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u91 Z1383 91),Z5473,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2541,Z7065,Z2541,Z2541⟩,Z3280⟩,⟨⟨Z776,(R (R (R Z4855 u8 8) u72 72) u120 120),Z776,Z776⟩,⟨(R u91 Z1580 91),(R Z6044 u6 6),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2699 u120 120),Z7360,(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3568⟩,⟨⟨(R u91 Z971 91),Z5028,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6742,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u57 Z2923 57),(R (R Z7533 u35 35) u99 99),(R u57 Z2923 57),(R u57 Z2923 57)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3984 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1026,Z5072,Z1026,Z1026⟩,⟨Z2148,Z6800,Z2148,Z2148⟩,⟨(R u57 Z2947 57),Z7679,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R Z4608 u120 120),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1205,(R Z5198 u36 36),Z1205,Z1205⟩,⟨(R Z2381 u102 102),(R Z6956 u6 6),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3186⟩,⟨⟨(R Z670 u69 69),(R (R Z4783 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1404 27),Z5744,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2587,(R (R Z7109 u35 35) u99 99),Z2587,Z2587⟩,(R Z3312 u120 120)⟩,⟨⟨(R Z824 u72 72),(R (R (R Z4885 u8 8) u72 72) u120 120),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1641,Z6148,Z1641,Z1641⟩,⟨(R Z2776 u38 38),Z7409,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4048 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1070 85),Z5100,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u44 Z2226 44),Z6845,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2980 121),(R (R Z7736 u35 35) u99 99),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 Z497 74),(R Z4712 u120 120),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1238,(R Z5379 u36 36),Z1238,Z1238⟩,⟨Z2431,(R (R (R Z6992 u6 6) u35 35) u99 99),Z2431,Z2431⟩,Z3236⟩,⟨⟨(R Z721 u94 94),(R (R Z4802 u8 8) u72 72),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u85 Z1493 85),(R Z5847 u120 120),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2645 u99 99),(R (R Z7142 u35 35) u99 99),(R Z2645 u99 99),(R Z2645 u99 99)⟩,Z3385⟩,⟨⟨Z906,Z4907,Z906,Z906⟩,⟨Z1712,(R (R Z6598 u35 35) u99 99),Z1712,Z1712⟩,⟨Z2824,Z7452,Z2824,Z2824⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4244,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1122 85),Z5136,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z2304 101),Z6881,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3074,(R (R Z7786 u35 35) u99 99),Z3074,Z3074⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4746 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1330 u10 10),(R Z5412 u120 120),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u104 Z2470 104),(R Z7027 u6 6),(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3267⟩,⟨⟨Z758,(R (R Z4838 u8 8) u72 72),Z758,Z758⟩,⟨Z1519,Z5960,Z1519,Z1519⟩,⟨Z2676,Z7338,Z2676,Z2676⟩,Z3508⟩,⟨⟨Z931,Z4959,Z931,Z931⟩,⟨(R u37 Z1885 37),(R (R (R Z6722 u6 6) u35 35) u99 99),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2864,Z7486,Z2864,Z2864⟩,Z3817⟩⟩,⟨⟨⟨Z191,Z4460,Z191,Z191⟩,⟨(R u85 Z1178 85),Z5171,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z2351 u38 38),(R Z6934 u6 6),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3142 121),Z7840,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u74 Z602 74),(R (R (R Z4764 u8 8) u72 72) u120 120),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1388 91),Z5491,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2560,Z7072,Z2560,Z2560⟩,Z3284⟩,⟨⟨Z787,(R (R (R Z4860 u8 8) u36 36) u72 72),Z787,Z787⟩,⟨(R u91 Z1590 91),(R Z6062 u6 6),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u37 Z2714 37),(R (R Z7368 u35 35) u99 99),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3579⟩,⟨⟨(R u91 Z980 91),Z5037,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1999 101),Z6746,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2930 121),Z7558,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4000 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1031,Z5083,Z1031,Z1031⟩,⟨(R u74 Z2161 74),Z6819,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u57 Z2951 57),(R Z7695 u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z352 u69 69),(R Z4657 u120 120),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1212,(R Z5212 u36 36),Z1212,Z1212⟩,⟨Z2392,(R Z6972 u6 6),Z2392,Z2392⟩,Z3198⟩,⟨⟨Z681,(R (R Z4787 u8 8) u72 72),Z681,Z681⟩,⟨(R u91 Z1424 91),Z5751,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2591,(R (R (R Z7119 u35 35) u94 94) u99 99),Z2591,Z2591⟩,(R Z3316 u120 120)⟩,⟨⟨(R Z829 u72 72),(R (R Z4889 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1651,Z6362,Z1651,Z1651⟩,⟨Z2788,Z7428,Z2788,Z2788⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4108 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1079 85),Z5113,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u44 Z2233 44),(R (R Z6853 u35 35) u99 99),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7740 u35 35) u99 99),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u74 Z501 74),Z4724,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5390,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u44 Z2436 44),(R Z6999 u6 6),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3246⟩,⟨⟨Z729,(R (R Z4810 u8 8) u72 72),Z729,Z729⟩,⟨Z1504,(R Z5853 u120 120),Z1504,Z1504⟩,⟨Z2649,Z7167,Z2649,Z2649⟩,Z3441⟩,⟨⟨Z911,(R Z4917 u120 120),Z911,Z911⟩,⟨(R Z1737 u38 38),Z6666,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2847,(R (R Z7458 u35 35) u99 99),Z2847,Z2847⟩,Z3776⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4300 u120 120),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u85 Z1128 85),Z5145,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z2313 101),(R Z6917 u6 6),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3100,(R (R Z7790 u35 35) u99 99),Z3100,Z3100⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4750 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1355 u94 94),Z5432,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R Z2484 u108 108),(R Z7032 u6 6),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3271⟩,⟨⟨Z766,(R (R Z4846 u8 8) u72 72),Z766,Z766⟩,⟨Z1553,Z5992,Z1553,Z1553⟩,⟨Z2687,(R Z7343 u94 94),Z2687,Z2687⟩,Z3546⟩,⟨⟨Z935,Z4988,Z935,Z935⟩,⟨(R u101 Z1896 101),(R Z6728 u6 6),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2872,Z7507,Z2872,Z2872⟩,Z3829⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4480,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1183,Z5178,Z1183,Z1183⟩,⟨Z2356,(R Z6940 u6 6),Z2356,Z2356⟩,⟨(R u121 Z3150 121),Z7849,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4768 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1392 91),Z5606,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2571,Z7078,Z2571,Z2571⟩,Z3290⟩,⟨⟨(R Z799 u8 8),(R (R (R Z4867 u8 8) u36 36) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1597 91),(R Z6078 u6 6),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7389,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3599⟩,⟨⟨Z995,(R Z5047 u120 120),Z995,Z995⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),(R (R Z6770 u35 35) u99 99),(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,⟨(R u121 Z2934 121),Z7647,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1011,Z5055,Z1011,Z1011⟩,⟨(R u121 Z2093 121),Z6781,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2940 121),(R (R Z7657 u35 35) u99 99),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4536,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u85 Z1189 85),Z5184,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2367,(R Z6947 u6 6),Z2367,Z2367⟩,Z3172⟩,⟨⟨Z648,(R (R Z4775 u8 8) u72 72),Z648,Z648⟩,⟨(R u27 Z1397 27),Z5700,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2580,Z7085,Z2580,Z2580⟩,Z3297⟩,⟨⟨Z809,(R (R Z4874 u8 8) u72 72),Z809,Z809⟩,⟨Z1621,(R Z6088 u6 6),Z1621,Z1621⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7399,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3619⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4024 u8 8) u72 72),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1036,Z5090,Z1036,Z1036⟩,⟨(R Z2196 u35 35),(R Z6829 u94 94),(R Z2196 u35 35),(R Z2196 u35 35)⟩,⟨(R u121 Z2973 121),(R (R (R Z7702 u35 35) u94 94) u99 99),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4684,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1224 u8 8),(R Z5299 u120 120),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2411,(R Z6979 u6 6),Z2411,Z2411⟩,(R Z3208 u94 94)⟩,⟨⟨Z701,(R (R Z4792 u8 8) u72 72),Z701,Z701⟩,⟨(R u91 Z1429 91),(R Z5776 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2616,Z7132,Z2616,Z2616⟩,Z3352⟩,⟨⟨(R u65 Z866 65),(R (R (R Z4898 u8 8) u72 72) u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1656 u94 94),(R Z6520 u94 94),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2804 u102 102),(R Z7440 u94 94),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4156,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5128 u36 36),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6872,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7758,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u74 Z508 74),(R (R Z4734 u8 8) u72 72),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5403,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2447 44),(R (R (R Z7006 u6 6) u35 35) u99 99),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3259⟩,⟨⟨Z742,(R (R Z4819 u8 8) u72 72),Z742,Z742⟩,⟨Z1510,(R Z5858 u120 120),Z1510,Z1510⟩,⟨Z2658,(R Z7309 u94 94),Z2658,Z2658⟩,Z3470⟩,⟨⟨Z922,Z4945,Z922,Z922⟩,⟨(R Z1763 u102 102),Z6692,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2855 u120 120),Z7476,(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3794⟩⟩,⟨⟨⟨Z175,(R Z4356 u120 120),Z175,Z175⟩,⟨Z1140,(R Z5152 u36 36),Z1140,Z1140⟩,⟨Z2325,(R (R (R Z6923 u6 6) u35 35) u99 99),Z2325,Z2325⟩,⟨(R u57 Z3106 57),(R (R Z7795 u35 35) u99 99),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z565,(R (R Z4757 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1380 91),(R Z5467 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u121 Z2525 121),(R Z7057 u94 94),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3276⟩,⟨⟨Z773,(R (R Z4851 u8 8) u72 72),Z773,Z773⟩,⟨(R u27 Z1565 27),(R Z6038 u6 6),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2695 u120 120),Z7356,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3563⟩,⟨⟨(R u91 Z964 91),Z5021,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1972 37),(R Z6737 u94 94),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2884 u40 40),Z7525,(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3891,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1021,Z5066,Z1021,Z1021⟩,⟨Z2112,Z6790,Z2112,Z2112⟩,⟨(R u121 Z2944 121),Z7674,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4576 u36 36) u120 120),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1199,(R Z5189 u120 120),Z1199,Z1199⟩,⟨(R Z2377 u102 102),(R Z6953 u6 6),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3179⟩,⟨⟨(R Z665 u69 69),(R (R (R Z4780 u8 8) u72 72) u120 120),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1401 27),(R Z5734 u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2584,Z7092,Z2584,Z2584⟩,Z3306⟩,⟨⟨Z816,(R (R (R Z4879 u8 8) u72 72) u120 120),Z816,Z816⟩,⟨Z1627,(R Z6098 u6 6),Z1627,Z1627⟩,⟨Z2768,Z7405,Z2768,Z2768⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4036 u8 8) u72 72) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1040,Z5095,Z1040,Z1040⟩,⟨(R (R Z2220 u99 99) u108 108),(R (R Z6839 u35 35) u99 99),(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 Z2977 121),(R Z7721 u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z491 74),Z4700,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1228,(R Z5375 u36 36),Z1228,Z1228⟩,⟨Z2418,(R (R Z6986 u6 6) u94 94),Z2418,Z2418⟩,Z3219⟩,⟨⟨(R u74 Z708 74),(R (R Z4796 u8 8) u72 72),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1470,Z5793,Z1470,Z1470⟩,⟨(R Z2641 u99 99),(R (R Z7139 u35 35) u99 99),(R Z2641 u99 99),(R Z2641 u99 99)⟩,Z3359⟩,⟨⟨Z898,(R (R Z4902 u8 8) u72 72),Z898,Z898⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6592 u35 35) u99 99),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2813,Z7449,Z2813,Z2813⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4184,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1108,Z5132,Z1108,Z1108⟩,⟨(R u37 Z2278 37),Z6876,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u44 Z3066 44),(R (R Z7783 u35 35) u99 99),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u27 Z518 27),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5409,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u104 Z2463 104),(R Z7023 u6 6),(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3264⟩,⟨⟨Z753,(R (R Z4827 u8 8) u72 72),Z753,Z753⟩,⟨Z1515,(R Z5871 u120 120),Z1515,Z1515⟩,⟨(R Z2670 u36 36),Z7333,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3489⟩,⟨⟨Z927,Z4951,Z927,Z927⟩,⟨(R u104 Z1863 104),(R Z6717 u6 6),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2860,Z7481,Z2860,Z2860⟩,Z3813⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4448,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u85 Z1175 85),Z5159,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2345,(R Z6929 u6 6),Z2345,Z2345⟩,⟨(R u121 Z3136 121),Z7837,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u74 Z592 74),(R (R Z4761 u8 8) u72 72),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1384 91),Z5474,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2553,Z7068,Z2553,Z2553⟩,Z3281⟩,⟨⟨Z777,(R (R Z4856 u8 8) u72 72),Z777,Z777⟩,⟨(R u91 Z1584 91),(R Z6056 u6 6),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2700,(R (R Z7364 u35 35) u99 99),Z2700,Z2700⟩,Z3572⟩,⟨⟨(R u91 Z973 91),Z5029,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6743,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u57 Z2926 57),(R (R Z7534 u35 35) u99 99),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3988 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1027,Z5076,Z1027,Z1027⟩,⟨(R u74 Z2150 74),Z6801,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z2948 57),Z7683,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z4616,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1206,Z5199,Z1206,Z1206⟩,⟨Z2382,(R Z6957 u6 6),Z2382,Z2382⟩,Z3187⟩,⟨⟨Z671,(R (R Z4784 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1421 91),(R Z5747 u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2588,Z7114,Z2588,Z2588⟩,Z3313⟩,⟨⟨(R Z825 u72 72),(R (R Z4886 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1642,Z6248,Z1642,Z1642⟩,⟨(R Z2777 u38 38),Z7410,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4056,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1072 85),Z5101,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u44 Z2227 44),Z6846,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2981 121),(R (R Z7737 u35 35) u99 99),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u74 Z498 74),(R Z4716 u120 120),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1248 u72 72),Z5382,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2432,(R Z6995 u6 6),Z2432,Z2432⟩,Z3239⟩,⟨⟨Z724,(R (R (R Z4803 u8 8) u36 36) u72 72),Z724,Z724⟩,⟨(R Z1496 u94 94),(R Z5849 u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2646 u99 99),(R (R Z7143 u35 35) u99 99),(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3386⟩,⟨⟨Z907,Z4909,Z907,Z907⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6600 u35 35) u99 99),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2827,(R (R Z7455 u35 35) u99 99),Z2827,Z2827⟩,Z3754⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4272,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u85 Z1124 85),Z5139,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z2307 101),Z6882,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3093,(R (R Z7787 u35 35) u99 99),Z3093,Z3093⟩⟩,⟨⟨(R u91 Z546 91),(R (R (R Z4747 u8 8) u72 72) u120 120),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1331 u10 10),(R Z5413 u120 120),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u104 Z2475 104),(R Z7028 u6 6),(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3268⟩,⟨⟨Z761,(R (R Z4840 u8 8) u72 72),Z761,Z761⟩,⟨Z1520,(R Z5986 u94 94),Z1520,Z1520⟩,⟨Z2677,Z7339,Z2677,Z2677⟩,Z3509⟩,⟨⟨Z932,Z4963,Z932,Z932⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6725 u6 6),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2866,Z7487,Z2866,Z2866⟩,Z3818⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4464,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1180,Z5175,Z1180,Z1180⟩,⟨(R Z2353 u38 38),(R (R Z6935 u6 6) u94 94),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3143 121),Z7841,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u74 Z603 74),(R (R Z4765 u8 8) u72 72),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1389 91),(R (R Z5547 u36 36) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2563,(R (R Z7073 u35 35) u99 99),Z2563,Z2563⟩,Z3285⟩,⟨⟨Z789,(R (R (R Z4863 u8 8) u36 36) u72 72),Z789,Z789⟩,⟨(R u91 Z1591 91),(R Z6064 u6 6),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 Z2729 101),Z7383,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3589⟩,⟨⟨(R u91 Z982 91),(R Z5038 u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z2000 101),Z6767,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2931 121),(R (R (R Z7634 u35 35) u94 94) u99 99),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4004 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1032,(R Z5084 u120 120),Z1032,Z1032⟩,⟨(R u74 Z2162 74),(R (R Z6820 u35 35) u99 99),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 Z2952 57),(R Z7696 u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4660 u120 120),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1214,Z5215,Z1214,Z1214⟩,⟨Z2401,(R (R (R Z6973 u6 6) u35 35) u99 99),Z2401,Z2401⟩,Z3201⟩,⟨⟨Z687,(R (R Z4788 u8 8) u72 72),Z687,Z687⟩,⟨(R u91 Z1425 91),(R (R Z5757 u36 36) u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2592,(R Z7122 u94 94),Z2592,Z2592⟩,Z3326⟩,⟨⟨Z830,(R (R (R Z4890 u8 8) u72 72) u120 120),Z830,Z830⟩,⟨Z1652,(R (R Z6458 u35 35) u99 99),Z1652,Z1652⟩,⟨Z2797,Z7430,Z2797,Z2797⟩,Z3670⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4112,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u85 Z1083 85),Z5115,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u44 Z2235 44),(R (R Z6854 u35 35) u99 99),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7754,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u74 Z502 74),Z4727,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5394,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2438,(R Z7000 u6 6),Z2438,Z2438⟩,Z3247⟩,⟨⟨Z732,(R (R Z4811 u8 8) u72 72),Z732,Z732⟩,⟨Z1505,Z5854,Z1505,Z1505⟩,⟨Z2651,Z7168,Z2651,Z2651⟩,Z3443⟩,⟨⟨Z913,Z4919,Z913,Z913⟩,⟨Z1752,Z6668,Z1752,Z1752⟩,⟨Z2850,(R (R Z7459 u35 35) u99 99),Z2850,Z2850⟩,Z3780⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4304,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 Z1131 85),Z5146,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z2316 101),(R Z6918 u6 6),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3101 u108 108),(R (R Z7791 u35 35) u99 99),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4751 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1371 27),Z5441,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u57 Z2490 57),(R Z7033 u6 6),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3272⟩,⟨⟨Z768,(R (R Z4847 u8 8) u72 72),Z768,Z768⟩,⟨(R u27 Z1554 27),(R (R Z5996 u35 35) u99 99),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2688,(R (R (R Z7344 u35 35) u94 94) u99 99),Z2688,Z2688⟩,Z3547⟩,⟨⟨Z936,(R Z4998 u120 120),Z936,Z936⟩,⟨(R u101 Z1898 101),(R Z6729 u6 6),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2874,Z7509,Z2874,Z2874⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z4500 u120 120),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1184,Z5180,Z1184,Z1184⟩,⟨Z2358,(R Z6942 u6 6),Z2358,Z2358⟩,Z3155⟩,⟨⟨Z621,(R (R Z4769 u8 8) u72 72),Z621,Z621⟩,⟨(R u91 Z1393 91),Z5661,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2573,Z7079,Z2573,Z2573⟩,Z3291⟩,⟨⟨(R Z801 u8 8),(R (R Z4868 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1598 91),(R Z6080 u6 6),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 Z2738 101),Z7390,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3602⟩,⟨⟨Z1001,Z5048,Z1001,Z1001⟩,⟨(R (R u104 (R (R Z2060 u72 72) u102 102) 104) u120 120),Z6773,(R (R u104 (R (R Z2060 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2060 u72 72) u102 102) 104) u120 120)⟩,⟨(R u121 Z2935 121),Z7649,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3884,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1014,Z5056,Z1014,Z1014⟩,⟨(R u121 Z2096 121),(R Z6782 u94 94),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2941 121),(R (R Z7658 u35 35) u99 99),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z300,(R Z4540 u120 120),Z300,Z300⟩,⟨(R u85 Z1190 85),Z5186,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2368,(R (R Z6948 u6 6) u94 94),Z2368,Z2368⟩,Z3173⟩,⟨⟨Z654,(R (R Z4776 u8 8) u72 72),Z654,Z654⟩,⟨(R u27 Z1398 27),(R Z5709 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2581,(R (R Z7086 u35 35) u99 99),Z2581,Z2581⟩,Z3300⟩,⟨⟨Z810,(R (R Z4875 u8 8) u72 72),Z810,Z810⟩,⟨Z1622,(R Z6090 u6 6),Z1622,Z1622⟩,⟨Z2753,(R Z7400 u94 94),Z2753,Z2753⟩,Z3620⟩⟩,⟨⟨⟨Z35,(R (R Z4028 u8 8) u72 72),Z35,Z35⟩,⟨Z1037,Z5091,Z1037,Z1037⟩,⟨Z2209,(R (R (R Z6830 u35 35) u94 94) u99 99),Z2209,Z2209⟩,⟨(R u121 Z2974 121),(R (R (R Z7703 u35 35) u94 94) u99 99),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z486 74),Z4688,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R Z1225 u8 8),(R Z5307 u120 120),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2412,(R Z6980 u6 6),Z2412,Z2412⟩,(R Z3209 u94 94)⟩,⟨⟨(R u74 Z702 74),(R (R Z4793 u8 8) u72 72),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1430 91),(R (R Z5783 u36 36) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2618 u35 35),Z7133,(R Z2618 u35 35),(R Z2618 u35 35)⟩,Z3353⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1657,(R (R Z6536 u35 35) u99 99),Z1657,Z1657⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R Z7444 u35 35) u99 99),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3743⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4160,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5129,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u44 (R Z2247 u36 36) 44),Z6873,(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7759,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u74 Z509 74),(R (R Z4735 u8 8) u72 72),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5404 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2448 44),(R (R (R Z7007 u6 6) u35 35) u99 99),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3260⟩,⟨⟨Z744,(R (R (R Z4822 u8 8) u72 72) u120 120),Z744,Z744⟩,⟨Z1511,(R Z5863 u120 120),Z1511,Z1511⟩,⟨Z2660,Z7314,Z2660,Z2660⟩,Z3471⟩,⟨⟨Z924,Z4947,Z924,Z924⟩,⟨(R u104 Z1856 104),Z6696,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2856 u120 120),Z7477,(R Z2856 u120 120),(R Z2856 u120 120)⟩,Z3799⟩⟩,⟨⟨⟨Z176,Z4364,Z176,Z176⟩,⟨(R Z1147 u94 94),(R (R Z5153 u36 36) u120 120),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2329,(R Z6926 u6 6),Z2329,Z2329⟩,⟨(R u57 Z3112 57),Z7833,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z570,(R (R (R Z4758 u8 8) u36 36) u72 72),Z570,Z570⟩,⟨(R u91 Z1381 91),(R (R Z5469 u36 36) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 Z2529 121),Z7058,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3277⟩,⟨⟨Z774,(R (R Z4852 u8 8) u72 72),Z774,Z774⟩,⟨(R u27 Z1566 27),(R Z6040 u6 6),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2696 u120 120),Z7357,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3564⟩,⟨⟨(R u91 Z967 91),Z5022,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1973 37),Z6738,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2885 u40 40),Z7526,(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3976 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1022,Z5067,Z1022,Z1022⟩,⟨Z2117,Z6794,Z2117,Z2117⟩,⟨(R u121 Z2945 121),Z7675,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z324 u8 8),(R Z4584 u36 36),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1201,Z5190,Z1201,Z1201⟩,⟨(R Z2379 u102 102),(R Z6954 u6 6),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3180⟩,⟨⟨(R Z666 u69 69),(R (R Z4781 u8 8) u72 72),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1402 27),Z5735,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2585,Z7093,Z2585,Z2585⟩,Z3309⟩,⟨⟨Z819,(R (R Z4880 u8 8) u72 72),Z819,Z819⟩,⟨Z1628,(R Z6100 u6 6),Z1628,Z1628⟩,⟨Z2771,Z7407,Z2771,Z2771⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4040 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1041,(R Z5098 u120 120),Z1041,Z1041⟩,⟨(R (R Z2221 u99 99) u108 108),Z6842,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u121 Z2978 121),(R Z7728 u94 94),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 Z492 74),Z4704,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1229,(R Z5376 u36 36),Z1229,Z1229⟩,⟨Z2429,(R (R Z6988 u6 6) u94 94),Z2429,Z2429⟩,Z3233⟩,⟨⟨(R u74 Z710 74),(R (R Z4797 u8 8) u72 72),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R Z1473 u21 21),Z5799,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2642,(R (R Z7140 u35 35) u99 99),Z2642,Z2642⟩,Z3382⟩,⟨⟨Z904,(R (R Z4903 u8 8) u72 72),Z904,Z904⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6594 u35 35) u99 99),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2815,Z7450,Z2815,Z2815⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4224,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1110,(R Z5134 u120 120),Z1110,Z1110⟩,⟨(R u37 Z2285 37),Z6878,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u44 Z3069 44),(R (R Z7784 u35 35) u99 99),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4742 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1307,Z5410,Z1307,Z1307⟩,⟨Z2464,(R Z7024 u6 6),Z2464,Z2464⟩,Z3265⟩,⟨⟨Z754,(R (R (R Z4834 u8 8) u72 72) u120 120),Z754,Z754⟩,⟨Z1516,(R Z5956 u6 6),Z1516,Z1516⟩,⟨(R Z2673 u36 36),(R (R Z7334 u35 35) u99 99),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3491⟩,⟨⟨Z929,Z4957,Z929,Z929⟩,⟨(R (R Z1868 u99 99) u108 108),(R (R Z6720 u6 6) u94 94),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2861,Z7483,Z2861,Z2861⟩,Z3814⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4452,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u85 Z1176 85),Z5163,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2348,(R Z6930 u6 6),Z2348,Z2348⟩,⟨(R u121 Z3137 121),Z7838,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u74 Z593 74),(R (R Z4762 u8 8) u72 72),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1385 91),Z5478,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2554,Z7070,Z2554,Z2554⟩,Z3282⟩,⟨⟨Z781,(R (R Z4857 u8 8) u72 72),Z781,Z781⟩,⟨(R u91 Z1585 91),(R (R Z6058 u6 6) u94 94),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u37 Z2703 37),(R (R Z7365 u35 35) u99 99),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3574⟩,⟨⟨(R u91 Z977 91),Z5033,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6744,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u57 Z2927 57),(R (R Z7535 u35 35) u99 99),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3992 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1028,(R Z5078 u36 36),Z1028,Z1028⟩,⟨(R u74 Z2152 74),Z6803,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u57 Z2949 57),(R (R (R Z7688 u35 35) u94 94) u99 99),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z4632,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1208,(R Z5204 u120 120),Z1208,Z1208⟩,⟨Z2388,(R Z6958 u6 6),Z2388,Z2388⟩,Z3192⟩,⟨⟨Z674,(R (R Z4785 u8 8) u72 72),Z674,Z674⟩,⟨(R u91 Z1422 91),(R Z5748 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2589,Z7115,Z2589,Z2589⟩,(R Z3314 u120 120)⟩,⟨⟨(R Z827 u72 72),(R (R Z4887 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1649,(R (R Z6316 u35 35) u99 99),Z1649,Z1649⟩,⟨(R Z2778 u38 38),Z7424,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3663⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4092,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u85 Z1073 85),Z5103,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u44 Z2229 44),(R (R Z6850 u35 35) u99 99),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2982 121),(R (R Z7738 u35 35) u99 99),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 Z499 74),(R Z4720 u120 120),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R Z1249 u120 120),Z5383,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2433,(R Z6996 u6 6),Z2433,Z2433⟩,Z3241⟩,⟨⟨Z726,(R (R Z4807 u8 8) u72 72),Z726,Z726⟩,⟨Z1501,Z5851,Z1501,Z1501⟩,⟨Z2647,Z7159,Z2647,Z2647⟩,Z3388⟩,⟨⟨Z909,Z4910,Z909,Z909⟩,⟨(R (R Z1734 u36 36) u38 38),Z6660,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2829,(R (R Z7456 u35 35) u99 99),Z2829,Z2829⟩,Z3756⟩⟩,⟨⟨⟨Z141,Z4292,Z141,Z141⟩,⟨(R u85 Z1125 85),Z5141,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z2310 101),(R (R (R Z6892 u6 6) u35 35) u99 99),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3096,(R (R Z7788 u35 35) u99 99),Z3096,Z3096⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4748 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u74 Z1347 74),(R Z5414 u120 120),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u104 Z2476 104),(R Z7030 u6 6),(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3269⟩,⟨⟨Z764,(R (R Z4842 u8 8) u72 72),Z764,Z764⟩,⟨Z1521,(R Z5988 u94 94),Z1521,Z1521⟩,⟨Z2681,Z7340,Z2681,Z2681⟩,Z3512⟩,⟨⟨Z933,Z4972,Z933,Z933⟩,⟨(R u101 Z1894 101),(R Z6726 u6 6),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2868,Z7488,Z2868,Z2868⟩,Z3823⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4468,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1181,Z5176,Z1181,Z1181⟩,⟨(R Z2354 u38 38),(R Z6936 u6 6),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3144 121),Z7845,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u74 Z605 74),(R (R Z4766 u8 8) u72 72),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1390 91),Z5587,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2568,Z7076,Z2568,Z2568⟩,Z3288⟩,⟨⟨Z796,(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),Z796,Z796⟩,⟨(R u91 Z1592 91),(R (R (R Z6066 u6 6) u35 35) u99 99),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 Z2732 101),Z7385,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3591⟩,⟨⟨Z985,Z5039,Z985,Z985⟩,⟨(R u104 Z2042 104),(R Z6768 u94 94),(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨(R u121 Z2932 121),(R (R Z7643 u35 35) u99 99),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4008 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1033,Z5085,Z1033,Z1033⟩,⟨(R u74 Z2163 74),Z6823,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u57 Z2953 57),(R (R (R Z7699 u35 35) u94 94) u99 99),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4668,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1216,Z5216,Z1216,Z1216⟩,⟨Z2403,(R Z6976 u6 6),Z2403,Z2403⟩,Z3205⟩,⟨⟨(R Z694 u10 10),(R (R (R Z4789 u8 8) u36 36) u72 72),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u91 Z1426 91),(R Z5758 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2593,(R Z7124 u94 94),Z2593,Z2593⟩,Z3339⟩,⟨⟨(R u1 Z833 1),(R (R Z4891 u8 8) u72 72),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R Z1653 u94 94),(R (R Z6460 u35 35) u99 99),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7431,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3719⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4140,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5116,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u44 Z2236 44),Z6869,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7755,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u74 Z504 74),Z4731,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z5399 u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2439,(R (R (R Z7003 u6 6) u35 35) u99 99),Z2439,Z2439⟩,Z3251⟩,⟨⟨Z733,(R (R Z4812 u8 8) u72 72),Z733,Z733⟩,⟨Z1507,Z5855,Z1507,Z1507⟩,⟨Z2652,Z7297,Z2652,Z2652⟩,Z3446⟩,⟨⟨Z914,(R Z4942 u36 36),Z914,Z914⟩,⟨(R Z1760 u102 102),Z6676,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2852,(R (R Z7460 u35 35) u99 99),Z2852,Z2852⟩,Z3784⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4308,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1133,(R Z5149 u36 36),Z1133,Z1133⟩,⟨(R u101 Z2317 101),(R Z6920 u6 6),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3102 u108 108),(R (R Z7792 u35 35) u99 99),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4752 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1377 27),Z5443,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u121 Z2516 121),(R Z7035 u6 6),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3273⟩,⟨⟨Z770,(R (R Z4848 u8 8) u72 72),Z770,Z770⟩,⟨(R u27 Z1558 27),Z6022,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2689,(R Z7347 u94 94),Z2689,Z2689⟩,Z3548⟩,⟨⟨(R u27 Z941 27),(R Z5002 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1899 101),(R Z6730 u6 6),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2877,(R Z7512 u94 94),Z2877,Z2877⟩,Z3833⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z4512,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u85 Z1186 85),Z5181,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2359,(R Z6943 u6 6),Z2359,Z2359⟩,Z3158⟩,⟨⟨Z640,(R (R Z4770 u8 8) u72 72),Z640,Z640⟩,⟨Z1394,Z5675,Z1394,Z1394⟩,⟨Z2577,Z7080,Z2577,Z2577⟩,Z3293⟩,⟨⟨(R Z802 u8 8),(R (R Z4869 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1606,(R Z6082 u6 6),Z1606,Z1606⟩,⟨(R u101 Z2740 101),Z7393,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3613⟩,⟨⟨Z1002,(R Z5051 u120 120),Z1002,Z1002⟩,⟨(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u120 120),Z6776,(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u120 120)⟩,⟨(R u121 Z2936 121),(R (R Z7654 u35 35) u99 99),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3886,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1016,Z5061,Z1016,Z1016⟩,⟨(R u121 Z2102 121),(R (R Z6784 u35 35) u99 99),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2942 121),(R (R Z7659 u35 35) u99 99),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z321 u8 8),Z4544,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1193,(R Z5187 u120 120),Z1193,Z1193⟩,⟨Z2374,(R Z6949 u6 6),Z2374,Z2374⟩,Z3174⟩,⟨⟨Z656,(R (R Z4777 u8 8) u72 72),Z656,Z656⟩,⟨(R u27 Z1399 27),(R (R Z5713 u36 36) u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2582,Z7090,Z2582,Z2582⟩,Z3302⟩,⟨⟨Z813,(R (R Z4876 u8 8) u72 72),Z813,Z813⟩,⟨Z1623,(R Z6092 u6 6),Z1623,Z1623⟩,⟨Z2764,Z7401,Z2764,Z2764⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4032 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1038,(R Z5092 u36 36),Z1038,Z1038⟩,⟨(R (R Z2217 u99 99) u108 108),(R Z6833 u94 94),(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u121 Z2975 121),(R (R (R Z7704 u35 35) u94 94) u99 99),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z488 74),Z4692,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R Z1226 u8 8),Z5354,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2414,(R (R Z6982 u6 6) u94 94),Z2414,Z2414⟩,(R Z3210 u94 94)⟩,⟨⟨(R u74 Z704 74),(R (R Z4794 u8 8) u72 72),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1447,(R (R Z5785 u36 36) u120 120),Z1447,Z1447⟩,⟨Z2621,Z7134,Z2621,Z2621⟩,Z3355⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1658 u94 94),Z6554,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2806,Z7447,Z2806,Z2806⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4164,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1095,Z5130,Z1095,Z1095⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6874,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7760,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u74 Z510 74),(R (R Z4738 u8 8) u72 72),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5405,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2451,(R (R (R Z7008 u6 6) u35 35) u99 99),Z2451,Z2451⟩,Z3262⟩,⟨⟨Z751,(R (R Z4824 u8 8) u72 72),Z751,Z751⟩,⟨Z1512,(R Z5869 u120 120),Z1512,Z1512⟩,⟨Z2662,Z7317,Z2662,Z2662⟩,Z3472⟩,⟨⟨Z925,(R Z4948 u120 120),Z925,Z925⟩,⟨(R u104 Z1857 104),Z6704,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2857 u120 120),Z7478,(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z3810⟩⟩,⟨⟨⟨Z181,(R Z4408 u120 120),Z181,Z181⟩,⟨Z1148,(R Z5154 u36 36),Z1148,Z1148⟩,⟨Z2341,(R Z6927 u6 6),Z2341,Z2341⟩,⟨(R u57 Z3118 57),Z7834,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4759 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1382 91),(R Z5470 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2537,Z7064,Z2537,Z2537⟩,Z3279⟩,⟨⟨Z775,(R (R Z4853 u8 8) u72 72),Z775,Z775⟩,⟨(R u27 Z1571 27),(R Z6042 u6 6),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2698 u120 120),Z7359,(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3566⟩,⟨⟨(R u91 Z970 91),Z5026,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1974 37),(R (R Z6739 u35 35) u99 99),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2915 57),Z7528,(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3980 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1025,Z5071,Z1025,Z1025⟩,⟨(R u44 Z2128 44),(R Z6795 u94 94),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2946,Z7676,Z2946,Z2946⟩⟩,⟨⟨Z343,(R Z4588 u36 36),Z343,Z343⟩,⟨Z1202,Z5192,Z1202,Z1202⟩,⟨(R Z2380 u102 102),(R Z6955 u6 6),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3181⟩,⟨⟨(R Z669 u69 69),(R (R Z4782 u8 8) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1403 27),Z5737,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2586,Z7108,Z2586,Z2586⟩,(R Z3311 u120 120)⟩,⟨⟨Z822,(R (R Z4882 u8 8) u72 72),Z822,Z822⟩,⟨Z1640,Z6146,Z1640,Z1640⟩,⟨(R Z2774 u38 38),Z7408,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3639⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4044 u8 8) u72 72),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u85 Z1069 85),Z5099,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u44 Z2224 44),Z6843,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2979 121),(R (R Z7735 u35 35) u99 99),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u74 Z496 74),Z4708,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1232,(R (R Z5378 u36 36) u120 120),Z1232,Z1232⟩,⟨Z2430,(R (R Z6989 u6 6) u94 94),Z2430,Z2430⟩,Z3234⟩,⟨⟨(R u74 Z715 74),(R (R Z4798 u8 8) u72 72),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u85 Z1487 85),Z5820,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2644 u99 99),(R (R Z7141 u35 35) u99 99),(R Z2644 u99 99),(R Z2644 u99 99)⟩,Z3384⟩,⟨⟨Z905,Z4906,Z905,Z905⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6596 u35 35) u99 99),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2817,Z7451,Z2817,Z2817⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4240 u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1113,Z5135,Z1113,Z1113⟩,⟨(R u37 Z2291 37),Z6879,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u44 Z3072 44),(R (R Z7785 u35 35) u99 99),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4743 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1329,Z5411,Z1329,Z1329⟩,⟨(R u104 Z2469 104),(R Z7025 u6 6),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3266⟩,⟨⟨Z755,(R (R Z4836 u8 8) u72 72),Z755,Z755⟩,⟨Z1518,Z5958,Z1518,Z1518⟩,⟨Z2675,Z7337,Z2675,Z2675⟩,Z3495⟩,⟨⟨Z930,Z4958,Z930,Z930⟩,⟨(R u37 Z1879 37),(R Z6721 u6 6),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2863,Z7485,Z2863,Z2863⟩,Z3816⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z4456 u120 120),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u85 Z1177 85),Z5165,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2350 u38 38),(R Z6932 u6 6),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3138 121),Z7839,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z596,(R (R Z4763 u8 8) u72 72),Z596,Z596⟩,⟨(R u91 Z1387 91),Z5485,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2557,(R Z7071 u94 94),Z2557,Z2557⟩,Z3283⟩,⟨⟨Z783,(R (R Z4858 u8 8) u72 72),Z783,Z783⟩,⟨(R u91 Z1586 91),(R (R Z6060 u6 6) u94 94),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u37 Z2712 37),(R (R Z7367 u35 35) u99 99),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3575⟩,⟨⟨(R u91 Z979 91),Z5035,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1998 101),Z6745,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2929 57),Z7554,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3996 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1029,Z5082,Z1029,Z1029⟩,⟨Z2160,Z6804,Z2160,Z2160⟩,⟨(R u57 Z2950 57),(R Z7691 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),(R Z4636 u120 120),(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1210,Z5211,Z1210,Z1210⟩,⟨Z2389,(R (R Z6971 u6 6) u94 94),Z2389,Z2389⟩,Z3195⟩,⟨⟨Z675,(R (R Z4786 u8 8) u72 72),Z675,Z675⟩,⟨(R u91 Z1423 91),Z5750,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2590,(R Z7118 u94 94),Z2590,Z2590⟩,(R Z3315 u120 120)⟩,⟨⟨(R Z828 u72 72),(R (R Z4888 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1650,Z6336,Z1650,Z1650⟩,⟨(R Z2779 u38 38),(R (R Z7425 u35 35) u99 99),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4104,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1077 85),(R Z5105 u36 36),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u44 Z2230 44),(R (R Z6851 u35 35) u99 99),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2998,(R (R Z7739 u35 35) u99 99),Z2998,Z2998⟩⟩,⟨⟨(R u74 Z500 74),Z4723,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5387,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2435,(R Z6998 u6 6),Z2435,Z2435⟩,Z3245⟩,⟨⟨Z728,(R (R (R Z4809 u8 8) u72 72) u120 120),Z728,Z728⟩,⟨Z1502,Z5852,Z1502,Z1502⟩,⟨Z2648,Z7162,Z2648,Z2648⟩,Z3390⟩,⟨⟨Z910,Z4914,Z910,Z910⟩,⟨(R (R Z1735 u36 36) u38 38),Z6663,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2830,(R (R Z7457 u35 35) u99 99),Z2830,Z2830⟩,Z3775⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4296,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 Z1127 85),(R Z5144 u120 120),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z2311 101),(R Z6895 u6 6),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3099 u108 108),(R (R Z7789 u35 35) u99 99),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4749 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u74 Z1353 74),Z5431,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u104 Z2481 104),(R Z7031 u6 6),(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3270⟩,⟨⟨Z765,(R (R (R Z4845 u8 8) u72 72) u120 120),Z765,Z765⟩,⟨Z1526,Z5990,Z1526,Z1526⟩,⟨Z2683,Z7341,Z2683,Z2683⟩,Z3545⟩,⟨⟨Z934,(R Z4987 u120 120),Z934,Z934⟩,⟨(R u101 Z1895 101),(R Z6727 u6 6),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2870,(R (R Z7503 u35 35) u99 99),Z2870,Z2870⟩,Z3828⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4472,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1182,Z5177,Z1182,Z1182⟩,⟨(R Z2355 u38 38),(R (R (R Z6937 u6 6) u35 35) u99 99),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3149 121),Z7846,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z608,(R (R Z4767 u8 8) u72 72),Z608,Z608⟩,⟨(R u91 Z1391 91),Z5596,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2570,Z7077,Z2570,Z2570⟩,Z3289⟩,⟨⟨(R Z798 u8 8),(R (R (R Z4865 u8 8) u36 36) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1596 91),(R (R (R Z6068 u6 6) u35 35) u99 99),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 Z2734 101),Z7386,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3596⟩,⟨⟨Z989,Z5041,Z989,Z989⟩,⟨(R (R u104 (R Z2058 u102 102) 104) u120 120),Z6769,(R (R u104 (R Z2058 u102 102) 104) u120 120),(R (R u104 (R Z2058 u102 102) 104) u120 120)⟩,⟨(R u121 Z2933 121),Z7646,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4016 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1034,Z5086,Z1034,Z1034⟩,⟨(R Z2164 u108 108),Z6826,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2954 57),(R (R (R Z7700 u35 35) u94 94) u99 99),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4676,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1219,(R Z5270 u36 36),Z1219,Z1219⟩,⟨Z2406,(R Z6977 u6 6),Z2406,Z2406⟩,(R Z3206 u94 94)⟩,⟨⟨(R u74 Z698 74),(R (R Z4790 u8 8) u72 72),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1427 91),(R Z5774 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2594,(R Z7126 u94 94),Z2594,Z2594⟩,Z3341⟩,⟨⟨(R u65 Z859 65),(R (R (R Z4894 u8 8) u72 72) u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1654 u94 94),Z6480,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z7434 u94 94),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4148,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5125,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u44 Z2239 44),Z6870,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7756,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u74 Z506 74),Z4732,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5400,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2441 44),(R (R (R Z7004 u6 6) u35 35) u99 99),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3252⟩,⟨⟨Z737,(R (R Z4814 u8 8) u72 72),Z737,Z737⟩,⟨Z1508,Z5856,Z1508,Z1508⟩,⟨Z2654,(R (R Z7298 u35 35) u99 99),Z2654,Z2654⟩,Z3458⟩,⟨⟨Z918,Z4943,Z918,Z918⟩,⟨(R Z1761 u102 102),Z6680,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2853 u120 120),Z7474,(R Z2853 u120 120),(R Z2853 u120 120)⟩,Z3786⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4312,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1134,(R Z5150 u36 36),Z1134,Z1134⟩,⟨(R u101 Z2320 101),(R (R Z6921 u6 6) u94 94),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3103 u108 108),(R (R Z7793 u35 35) u99 99),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4753 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1378 91),Z5452,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u121 Z2519 121),(R Z7036 u6 6),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3274⟩,⟨⟨Z771,(R (R (R Z4849 u8 8) u36 36) u72 72),Z771,Z771⟩,⟨(R u27 Z1559 27),Z6024,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2693,(R Z7349 u94 94),Z2693,Z2693⟩,Z3550⟩,⟨⟨(R u27 Z945 27),Z5005,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1901 101),Z6734,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2880 u40 40),(R (R (R Z7513 u35 35) u94 94) u99 99),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3835⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z4516 u36 36),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u85 Z1187 85),Z5182,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2361,(R Z6944 u6 6),Z2361,Z2361⟩,Z3160⟩,⟨⟨Z644,(R (R Z4773 u8 8) u72 72),Z644,Z644⟩,⟨(R u27 Z1395 27),Z5677,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2578,Z7083,Z2578,Z2578⟩,Z3294⟩,⟨⟨(R Z803 u8 8),(R (R (R Z4872 u8 8) u72 72) u120 120),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1614,(R Z6084 u6 6),Z1614,Z1614⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7394,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3614⟩,⟨⟨Z1005,(R Z5052 u120 120),Z1005,Z1005⟩,⟨(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120),Z6777,(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120)⟩,⟨(R u121 Z2937 121),(R (R Z7655 u35 35) u99 99),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24007 ok24007)
