import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s37668 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326211) (lf 1044959921408114758) (lf 90117)) (node (lf 2214846479) (lf 98962757812231) (lf 6789149504627947126816) (lf 2214846479)) (node (lf 94905178124558541550665770) (lf 9371927861033094037534) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8523571279) (lf 138546787303508) (lf 8523571279) (lf 8523571279))) (node (node (lf 1253521) (lf 3309873) (lf 7969786150348663422988) (lf 1253521)) (node (lf 15503581351) (lf 138547525812310) (lf 990895283926171696) (lf 15503581351)) (node (lf 55531042054213) (lf 9372080991117006307372) (lf 55531042054213) (lf 55531042054213)) (node (lf 1117024664621220008) (lf 1144052852273938532) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 2214731789) (lf 3375461) (lf 7674638246268285353998) (lf 2214731789)) (node (lf 8707709976289488486540) (lf 837768490630152220) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12248998395249496195084) (lf 981883680853753908) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1974385) (lf 972858890016981012) (lf 1974385) (lf 1974385))) (node (node (lf 3825410069) (lf 102263641554972) (lf 990906277163565076) (lf 3825410069)) (node (lf 1466515) (lf 1144040757645852700) (lf 1466515) (lf 1466515)) (node (lf 5704933443) (lf 1035940071327039564) (lf 5704933443) (lf 5704933443)) (node (lf 8523800663) (lf 1022431475628900388) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1597573) (lf 3326221) (lf 6493893502061884063756) (lf 1597573)) (node (lf 720663361889681550) (lf 1080966174076698682) (lf 990895282852429856) (lf 720663361889681550)) (node (lf 33539064438813) (lf 783720898934194220) (lf 33539064438813) (lf 33539064438813)) (node (lf 1859779) (lf 1144040757645852756) (lf 1859779) (lf 1859779))) (node (node (lf 10403029131) (lf 3522875) (lf 7969930265536739541004) (lf 10403029131)) (node (lf 15637749927) (lf 139646903238756) (lf 120958896029756) (lf 15637749927)) (node (lf 98531217821735768159698950) (lf 927837186387722286) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958091) (lf 1022401787203895308) (lf 1958091) (lf 1958091))) (node (node (lf 1204243) (lf 3441003) (lf 7969669061156398088212) (lf 1204243)) (node (lf 91277957943849737030778894) (lf 981886979388424220) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8117504253868195217548) (lf 9150620987438333214772) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16174948529) (lf 1130517865746268182) (lf 16174948529) (lf 16174948529))) (node (node (lf 1269787) (lf 774706006252159006) (lf 990879889018322966) (lf 1269787)) (node (lf 103916265447589) (lf 783713202352799774) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973401671) (lf 1117004865827799116) (lf 5973401671) (lf 5973401671)) (node (lf 16712130777) (lf 1022424879364341808) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 1155205) (lf 3293463) (lf 7969660049559096819724) (lf 1155205)) (node (lf 2617548835) (lf 113255469662213) (lf 1044956070567280672) (lf 2617548835)) (node (lf 16980091053) (lf 9150503889449974857772) (lf 16980091053) (lf 16980091053)) (node (lf 131407143297191) (lf 138546787418198) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000834017446539126980612) (lf 3227975) (lf 5903633721598635327502) (lf 81000834017446539126980612)) (node (lf 12550774955) (lf 1144050653250650119) (lf 8560262142076933308496) (lf 12550774955)) (node (lf 5973352521) (lf 1135002771931185198) (lf 5973352521) (lf 5973352521)) (node (lf 8389501005) (lf 1044959917515800588) (lf 8389501005) (lf 8389501005))) (node (node (lf 1220629) (lf 3252619) (lf 7674566191972782178324) (lf 1220629)) (node (lf 62125695688745) (lf 1035941170838618140) (lf 62125695688745) (lf 62125695688745)) (node (lf 113813078204559) (lf 102261292957754) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007251) (lf 1022425977399590938) (lf 2007251) (lf 2007251))) (node (node (lf 120409073901723) (lf 918828890909671468) (lf 6493974574551758274586) (lf 120409073901723)) (node (lf 16577405095) (lf 7600977379558972555294) (lf 16577405095) (lf 16577405095)) (node (lf 16644776136) (lf 1144027563506171982) (lf 16644776136) (lf 16644776136)) (node (lf 2072827) (lf 1044959920468590648) (lf 2072827) (lf 2072827)))) (node (node (node (lf 204805) (lf 3309861) (lf 6493974566855176880140) (lf 204805)) (node (lf 6641602578041397330052) (lf 138547391594580) (lf 936838887815757860) (lf 6641602578041397330052)) (node (lf 1515697) (lf 1116987273641639980) (lf 1515697) (lf 1515697)) (node (lf 62129454227497) (lf 9150621008329054142554) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 113810124972175) (lf 3490133) (lf 6493974567954688507918) (lf 113810124972175)) (node (lf 90673421238057828838834188) (lf 1035922479140667420) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107553867) (lf 7527109350565335220276) (lf 6107553867) (lf 6107553867)) (node (lf 7449927759) (lf 1022435872199081998) (lf 7449927759) (lf 7449927759))) (node (node (lf 1237015) (lf 3359103) (lf 828743699457835028) (lf 1237015)) (node (lf 11879686289) (lf 136347495612444) (lf 11879686289) (lf 11879686289)) (node (lf 114912858317001) (lf 1116994970223149114) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121131093) (lf 1022425977802244128) (lf 8121131093) (lf 8121131093))) (node (node (lf 33537319477269) (lf 95666437799982) (lf 7969840201240773361690) (lf 33537319477269)) (node (lf 11511308765289616048152) (lf 86867190644766) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14832845004) (lf 1144027563506303054) (lf 14832845004) (lf 14832845004)) (node (lf 8523735103) (lf 124808529051710) (lf 8523735103) (lf 8523735103))))) (node (node (node (node (lf 155655) (lf 3383707) (lf 138003474939984) (lf 155655)) (node (lf 2080595991) (lf 1144013270325116980) (lf 7674638256163890004000) (lf 2080595991)) (node (lf 94905178124557991190806554) (lf 1134993975838277662) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8523472927) (lf 1080983764853276756) (lf 8523472927) (lf 8523472927))) (node (node (lf 1646745) (lf 3522869) (lf 7674674273965792755724) (lf 1646745)) (node (lf 3288670247) (lf 139647037456470) (lf 8560226095687728234544) (lf 3288670247)) (node (lf 97926681115941660810297348) (lf 9297969756748374245422) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 892971) (lf 9298276032309361573990) (lf 892971) (lf 892971))) (node (node (lf 5436088337) (lf 3506533) (lf 990895281644470286) (lf 5436088337)) (node (lf 26941189349415) (lf 98961818288156) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510062301387) (lf 981883680853770292) (lf 121510062301387) (lf 121510062301387)) (node (lf 13577312605488510795824) (lf 138003474448404) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5973155865) (lf 8926298140) (lf 5903651740395191353366) (lf 5973155865)) (node (lf 31339638579221) (lf 1135043453861691420) (lf 31339638579221) (lf 31339638579221)) (node (lf 14698569875) (lf 1144026463994544204) (lf 14698569875) (lf 14698569875)) (node (lf 17114783975) (lf 124809335046180) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1204363) (lf 3260687) (lf 7305550241306580729868) (lf 1204363)) (node (lf 87971601760398) (lf 927853682350473292) (lf 972865486348337184) (lf 87971601760398)) (node (lf 68723570810925) (lf 810742496698466348) (lf 68723570810925) (lf 68723570810925)) (node (lf 107598678076773038304280644) (lf 1135043453861691476) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11476787339) (lf 3162431) (lf 5534689832924518449166) (lf 11476787339)) (node (lf 12416589993) (lf 1117019160351539302) (lf 8560226102284798001212) (lf 12416589993)) (node (lf 8486430125394151096454) (lf 9298086850338686091310) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056395) (lf 1022413881831981068) (lf 2056395) (lf 2056395))) (node (node (lf 1812127763) (lf 3375473) (lf 6936669407425293664276) (lf 1812127763)) (node (lf 131403519221903) (lf 1135009369000722460) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898083468) (lf 9372026952319524274228) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958547) (lf 1044959918186889238) (lf 958547) (lf 958547))) (node (node (lf 32437539397643) (lf 86870344777758) (lf 6936768487716607623190) (lf 32437539397643)) (node (lf 134702591025317) (lf 6862999530218191224862) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839052823) (lf 9298239989218691383372) (lf 5839052823) (lf 5839052823)) (node (lf 16712114393) (lf 936845487771353136) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 122887) (lf 3391773) (lf 675616914080448524) (lf 122887)) (node (lf 11476983971) (lf 113258623959118) (lf 7674638258362913259556) (lf 11476983971)) (node (lf 69823216705583) (lf 8855364991469339918380) (lf 69823216705583) (lf 69823216705583)) (node (lf 1908841) (lf 1135033558256894038) (lf 1908841) (lf 1908841))) (node (node (lf 112711552868493) (lf 3244363) (lf 6936651389728249266190) (lf 112711552868493)) (node (lf 11745452171) (lf 783713199668314140) (lf 11745452171) (lf 11745452171)) (node (lf 14027399367) (lf 9371927869829187059758) (lf 14027399367) (lf 14027399367)) (node (lf 16175177933) (lf 1022405085873045518) (lf 16175177933) (lf 16175177933))) (node (node (lf 46732801155093) (lf 3449251) (lf 6936714443421567451156) (lf 46732801155093)) (node (lf 11215841098488869093392) (lf 1144027563506122780) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1071971074416656526) (lf 102261292974138) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2023635) (lf 124809334964250) (lf 2023635) (lf 2023635))) (node (node (lf 981871590588432522) (lf 981879285692973100) (lf 7305631313796454940698) (lf 981871590588432522)) (node (lf 101167016493206) (lf 8486421095098641645598) (lf 101167016493206) (lf 101167016493206)) (node (lf 136354006106264) (lf 1080977167783477326) (lf 136354006106264) (lf 136354006106264)) (node (lf 2072701) (lf 891816086956720188) (lf 2072701) (lf 2072701)))) (node (node (node (lf 335897) (lf 3260711) (lf 7969714092754625363980) (lf 335897)) (node (lf 810742502202318980) (lf 119855693643862) (lf 7969930278730879074340) (lf 810742502202318980)) (node (lf 4765294659) (lf 9371927868729675431980) (lf 4765294659) (lf 4765294659)) (node (lf 108807751456828358694338600) (lf 9298239996915272777818) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 113811198697611) (lf 3391835) (lf 7305631307199385174030) (lf 113811198697611)) (node (lf 95119232770189) (lf 1144008871808172060) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698520779) (lf 8855274923874838855732) (lf 14698520779) (lf 14698520779)) (node (lf 7449731119) (lf 1022401787740766228) (lf 7449731119) (lf 7449731119))) (node (node (lf 10256777031044749778950) (lf 3473791) (lf 8560117993903508357140) (lf 10256777031044749778950)) (node (lf 8855234388183685070992) (lf 1080983764853276700) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 132505178595473) (lf 9298239979323086733370) (lf 132505178595473) (lf 132505178595473)) (node (lf 8389566517) (lf 124809335013408) (lf 8389566517) (lf 8389566517))) (node (node (lf 10478020867438799962124) (lf 1080959577006932014) (lf 990900780007997466) (lf 10478020867438799962124)) (node (lf 1515673) (lf 1134993975838146590) (lf 1515673) (lf 1515673)) (node (lf 745559) (lf 9371981930616901648462) (lf 745559) (lf 745559)) (node (lf 2089209) (lf 15235514430) (lf 2089209) (lf 2089209))))) (node (node (node (node (lf 286731) (lf 3260681) (lf 124809335472216) (lf 286731)) (node (lf 34636696838159) (lf 927843786745823290) (lf 828750296527601696) (lf 34636696838159)) (node (lf 1126003273486450842) (lf 9371981904228622581790) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 5973352481) (lf 126450683117652) (lf 5973352481) (lf 5973352481))) (node (node (lf 1006739467) (lf 3277113) (lf 7969840193544191967244) (lf 1006739467)) (node (lf 3825541157) (lf 126452763508836) (lf 7674692312553558081592) (lf 3825541157)) (node (lf 112163408068740) (lf 837765193974366254) (lf 112163408068740) (lf 112163408068740)) (node (lf 614443) (lf 9372063014101892137072) (lf 614443) (lf 614443))) (node (node (lf 11879456911) (lf 3424615) (lf 990900779202691086) (lf 11879456911)) (node (lf 34637904994319) (lf 1080962874132037660) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912724033677) (lf 1135006070466068532) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194289) (lf 1022407285433204758) (lf 16175194289) (lf 16175194289))) (node (node (lf 14563877015) (lf 136348368306204) (lf 6125039690877872898070) (lf 14563877015)) (node (lf 31339638464533) (lf 6862963501421172195358) (lf 31339638464533) (lf 31339638464533)) (node (lf 46734814781461) (lf 1080976068271849548) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440295513) (lf 1022425978204897318) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 1597587) (lf 3227925) (lf 5682263784414951669772) (lf 1597587)) (node (lf 2214846481) (lf 981896877879017548) (lf 990899680899006496) (lf 2214846481)) (node (lf 11658900734476825231388) (lf 7527109346167288709164) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 57731273252903) (lf 1035947767908483158) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7453250302387237781643) (lf 3178821) (lf 6789068429939049660430) (lf 7453250302387237781643)) (node (lf 1400875) (lf 1135039056419192944) (lf 120960775290942) (lf 1400875)) (node (lf 1646665) (lf 95664223191086) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 124803965501452) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 3482023) (lf 7969687075554907602964) (lf 12013707411)) (node (lf 1071953480082866342) (lf 1080976068271767580) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 5436465167) (lf 9371864826031473524794) (lf 5436465167) (lf 5436465167)) (node (lf 974899) (lf 1022408385213284378) (lf 974899) (lf 974899))) (node (node (lf 50031738707979) (lf 1080950780913909790) (lf 846759197478977558) (lf 50031738707979)) (node (lf 9002857885867424759972) (lf 9150395795362336374814) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426882133) (lf 9372081008709192351820) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712016057) (lf 1044959919931719728) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1171591) (lf 3178785) (lf 6936669403027247153164) (lf 1171591)) (node (lf 55528894308389) (lf 1144027563976278094) (lf 828752495550857252) (lf 55528894308389)) (node (lf 1432213954964602910) (lf 981879282807242796) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 57731273498665) (lf 1144046255204073558) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 918828891447050372) (lf 3457357) (lf 8559964868217642598414) (lf 918828891447050372)) (node (lf 1417261) (lf 86868129726492) (lf 1417261) (lf 1417261)) (node (lf 14564270277) (lf 1144009971320258606) (lf 14564270277) (lf 14564270277)) (node (lf 15906480301) (lf 1022418280012775438) (lf 15906480301) (lf 15906480301))) (node (node (lf 83418980840614172431630340) (lf 3219847) (lf 990882087907393556) (lf 83418980840614172431630340)) (node (lf 11216124826914660876304) (lf 131948912214044) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5436465229) (lf 1135009369000951866) (lf 5436465229) (lf 5436465229)) (node (lf 2056371) (lf 1022408385615937568) (lf 2056371) (lf 2056371))) (node (node (lf 8043618172539877081226) (lf 1135001673023848492) (lf 990882088310046746) (lf 8043618172539877081226)) (node (lf 135252279607446) (lf 927828390294700062) (lf 135252279607446) (lf 135252279607446)) (node (lf 121510733439131) (lf 8855419053356566134862) (lf 121510733439131) (lf 121510733439131)) (node (lf 1711436586065690684) (lf 1022435875286089788) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 1187975) (lf 3391789) (lf 738667308863750156) (lf 1187975)) (node (lf 10847144904496058220550) (lf 126452763508822) (lf 8560081975002093977638) (lf 10847144904496058220550)) (node (lf 14161584323) (lf 1135001672419672108) (lf 14161584323) (lf 14161584323)) (node (lf 132506789404841) (lf 1080990361923141732) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7600842263877932630150) (lf 3318163) (lf 8560009904213916385294) (lf 7600842263877932630150)) (node (lf 130304007577765) (lf 95663283355676) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893197963) (lf 9371864822732938641460) (lf 13893197963) (lf 13893197963)) (node (lf 16175194287) (lf 1022418280415428628) (lf 16175194287) (lf 16175194287))) (node (node (lf 10671546515) (lf 86870344319004) (lf 990895282047123476) (lf 10671546515)) (node (lf 3959840787) (lf 126450683117596) (lf 3959840787) (lf 3959840787)) (node (lf 941365585509941392) (lf 9372080998813587701818) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16712114357) (lf 1022413883442593828) (lf 16712114357) (lf 16712114357))) (node (node (lf 18144022454295) (lf 837768495663366196) (lf 6125057710773940551712) (lf 18144022454295)) (node (lf 12416622761) (lf 1035914782559617054) (lf 12416622761) (lf 12416622761)) (node (lf 712783) (lf 9298276019115222040654) (lf 712783) (lf 712783)) (node (lf 2072817) (lf 1022431477776384068) (lf 2072817) (lf 2072817))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195149) (lf 127558584336488) (lf 77978150488493595035746308)) (node (lf 88521357615255) (lf 102260353220615) (lf 8560118000500578123808) (lf 88521357615255)) (node (lf 1548349) (lf 9298275992726942973982) (lf 1548349) (lf 1548349)) (node (lf 843875) (lf 139646433263700) (lf 843875) (lf 843875))) (node (node (lf 1812062219) (lf 3391803) (lf 120955674804236) (lf 1812062219)) (node (lf 7046897705) (lf 131948912345095) (lf 7969930289725995352120) (lf 7046897705)) (node (lf 98530627489893313900199942) (lf 918829987132964910) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941707) (lf 127558583541864) (lf 1941707) (lf 1941707))) (node (node (lf 14026940557) (lf 3309929) (lf 5903633724897170210836) (lf 14026940557)) (node (lf 91276186993368266130636814) (lf 918836583665713180) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306960629957) (lf 1080962874132430900) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057660081) (lf 1022420479572934678) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12416458905) (lf 139646432673797) (lf 720658407912374294) (lf 12416458905)) (node (lf 93091568025198314593337364) (lf 6641611579735509680158) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308436063486623764) (lf 9150566957436944203852) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 13872496543863466033208) (lf 1022418282294476848) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 106501) (lf 3162391) (lf 6493920523659648335884) (lf 106501)) (node (lf 10805829785) (lf 1135019265209892940) (lf 990906277968871456) (lf 10805829785)) (node (lf 103916399665325) (lf 9371783753541599313964) (lf 103916399665325) (lf 103916399665325)) (node (lf 108203214755541699262988326) (lf 1144034160575987798) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 42333143965709) (lf 3293509) (lf 7674512145478718750734) (lf 42333143965709)) (node (lf 3959775267) (lf 1144046255808168048) (lf 990910678431367236) (lf 3959775267)) (node (lf 7047028807) (lf 95664223207470) (lf 7047028807) (lf 7047028807)) (node (lf 7584194605) (lf 1022435872064864268) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161207443) (lf 3424627) (lf 6493974571253223391252) (lf 14161207443)) (node (lf 1071952929991475342) (lf 113255335444508) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114912858300559) (lf 9150512904345811009594) (lf 114912858300559) (lf 114912858300559)) (node (lf 111830139851395718072385586) (lf 1022420479841370138) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102815008776339) (lf 783720902088310828) (lf 7969840199041750106134) (lf 102815008776339)) (node (lf 9002857885867424645268) (lf 837756397881344030) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526426865737) (lf 1035941170838667342) (lf 66526426865737) (lf 66526426865737)) (node (lf 1024123) (lf 1022424879901212728) (lf 1024123) (lf 1024123)))) (node (node (node (lf 57349) (lf 3178789) (lf 7969687071156861091852) (lf 57349)) (node (lf 88255274414891845003001860) (lf 8926298196) (lf 846766894060372004) (lf 88255274414891845003001860)) (node (lf 12685025441) (lf 981879282807259180) (lf 12685025441) (lf 12685025441)) (node (lf 66527500755017) (lf 1035947767908565082) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81604190059559036492267526) (lf 3375445) (lf 693632412101591054) (lf 81604190059559036492267526)) (node (lf 33538124849165) (lf 837764092583575580) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638143177) (lf 9372026949020989390894) (lf 15638143177) (lf 15638143177)) (node (lf 8523751535) (lf 1022424877082640398) (lf 8523751535) (lf 8523751535))) (node (node (lf 83572884127876) (lf 3441021) (lf 6936768486617095995412) (lf 83572884127876)) (node (lf 11879702673) (lf 119852807929884) (lf 11879702673) (lf 11879702673)) (node (lf 7583965261) (lf 9298140900131284402234) (lf 7583965261) (lf 7583965261)) (node (lf 9224480056518695862450) (lf 1022420480244023328) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 15944730714125) (lf 837765197128482862) (lf 990888685379911706) (lf 15944730714125)) (node (lf 1405154423310975000) (lf 8855364983772758523934) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1126020867820175514) (lf 1035941170838798414) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 16980353213) (lf 1044938474623098940) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1187973) (lf 3457327) (lf 747674508118507532) (lf 1187973)) (node (lf 11745435815) (lf 136348502523990) (lf 8560118009296671146032) (lf 11745435815)) (node (lf 8338874188302428700867) (lf 9371981911925203976236) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1117024664621465768) (lf 1135039055815114852) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1140973581) (lf 3473761) (lf 7305658328797149446158) (lf 1140973581)) (node (lf 130304812884133) (lf 1080959575597105180) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388921869) (lf 9150512901047276126260) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718415) (lf 124804502372372) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214797335) (lf 98964972404764) (lf 120956211675156) (lf 2214797335)) (node (lf 12148170915) (lf 139646433263644) (lf 12148170915) (lf 12148170915)) (node (lf 1080978823225868432) (lf 9150512914241415659596) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8523817079) (lf 124805576114212) (lf 8523817079) (lf 8523817079))) (node (node (lf 18144022421519) (lf 98964972683316) (lf 738678303980027936) (lf 18144022421519)) (node (lf 1531963) (lf 1144001175227121694) (lf 1531963) (lf 1531963)) (node (lf 647199) (lf 6711590996) (lf 647199) (lf 647199)) (node (lf 3195139) (lf 1044959921273897028) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 1022435876628267088) (lf 155653)) (node (lf 4228128799) (lf 1080962875541815348) (lf 8560036935707285307424) (lf 4228128799)) (node (lf 94905178124558541550665754) (lf 1035914782559731742) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8523538511) (lf 139646433149012) (lf 8523538511) (lf 8523538511))) (node (node (lf 1384593) (lf 3162419) (lf 990888684440387596) (lf 1384593)) (node (lf 8486285992611741450374) (lf 139646433148933) (lf 8560136023695180660784) (lf 8486285992611741450374)) (node (lf 55531042086981) (lf 6862999539014284247086) (lf 55531042086981) (lf 55531042086981)) (node (lf 909421) (lf 9150666050922397696102) (lf 909421) (lf 909421))) (node (node (lf 3288473613) (lf 3391845) (lf 7674674275065304383502) (lf 3288473613)) (node (lf 8707709974640019669132) (lf 918833285130780700) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124497688531386380) (lf 98962758074420) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129454063665) (lf 1022435872601735188) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5972893717) (lf 112159112134684) (lf 990910675210141716) (lf 5972893717)) (node (lf 12550824099) (lf 1117024657037197340) (lf 12550824099) (lf 12550824099)) (node (lf 5704933395) (lf 1080976068271833164) (lf 5704933395) (lf 5704933395)) (node (lf 7986798679) (lf 936838890701586468) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1138823) (lf 3162383) (lf 6789041407241773760524) (lf 1138823)) (node (lf 720663361889681550) (lf 1116994971095728186) (lf 882793492458749984) (lf 720663361889681550)) (node (lf 68723570860077) (lf 783720899873718316) (lf 68723570860077) (lf 68723570860077)) (node (lf 1859747) (lf 1117024657037197396) (lf 1859747) (lf 1859747))) (node (node (lf 11476770955) (lf 3195197) (lf 990906276626694156) (lf 11476770955)) (node (lf 11879653541) (lf 139646433263623) (lf 1044938474622795836) (lf 11879653541)) (node (lf 127007486189767) (lf 927837186521940014) (lf 127007486189767) (lf 127007486189767)) (node (lf 1958059) (lf 1022405085738827788) (lf 1958059) (lf 1958059))) (node (node (lf 1543675923) (lf 3457387) (lf 990874391325884436) (lf 1543675923)) (node (lf 97318524510351) (lf 102261292744732) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707800064226900869260) (lf 9371981916323250487348) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8892402629997261095088) (lf 1022435872735952918) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 32437673631771) (lf 810734803271188510) (lf 8560009908611962896406) (lf 32437673631771)) (node (lf 103916265447573) (lf 8486285987109820284958) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973401623) (lf 1144026463994675276) (lf 5973401623) (lf 5973401623)) (node (lf 136905775456473) (lf 1022425978875985968) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1220741) (lf 3326231) (lf 990873291277369356) (lf 1220741)) (node (lf 11208532131) (lf 113258623844430) (lf 6789194542823244169252) (lf 11208532131)) (node (lf 139100905971885) (lf 9298077842039919706156) (lf 139100905971885) (lf 139100905971885)) (node (lf 9076870068535266394310) (lf 139646433263702) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81000834017453136398098436) (lf 3260743) (lf 6124994650483552600078) (lf 81000834017453136398098436)) (node (lf 11611234443) (lf 1144050653854679160) (lf 1044956074325377112) (lf 11611234443)) (node (lf 7047094345) (lf 1144009971320143918) (lf 7047094345) (lf 7047094345)) (node (lf 8389500973) (lf 1022398488803180558) (lf 8389500973) (lf 8389500973))) (node (node (lf 46731190509587) (lf 3375481) (lf 7969714097152671875092) (lf 46731190509587)) (node (lf 62125695688721) (lf 1080977167783411740) (lf 62125695688721) (lf 62125695688721)) (node (lf 1071971074416656582) (lf 1116994970223018042) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2007219) (lf 1022431474957811738) (lf 2007219) (lf 2007219))) (node (node (lf 120409073868947) (lf 927836090164428844) (lf 6936696432321592819738) (lf 120409073868947)) (node (lf 16577405079) (lf 918821191174160414) (lf 16577405079) (lf 16577405079)) (node (lf 14564262040) (lf 981897974504931406) (lf 14564262040) (lf 14564262040)) (node (lf 2089211) (lf 103360737296444) (lf 2089211) (lf 2089211)))) (node (node (node (lf 204817) (lf 3162407) (lf 6936696424625011425292) (lf 204817)) (node (lf 774711505958748292) (lf 139646903238740) (lf 1044925280483262500) (lf 774711505958748292)) (node (lf 1515681) (lf 1135001672419557420) (lf 1515681) (lf 1515681)) (node (lf 66527500738633) (lf 9298194960918998990938) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 113811198713999) (lf 3424599) (lf 6789122473134578204686) (lf 113811198713999)) (node (lf 97318390292645) (lf 1080958476085461020) (lf 97318390292645) (lf 97318390292645)) (node (lf 99739700883462732043010058) (lf 7600896326860307644468) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449927727) (lf 124809334865934) (lf 7449927727) (lf 7449927727))) (node (node (lf 10256524826167014998022) (lf 3383707) (lf 7674674278363839266836) (lf 10256524826167014998022)) (node (lf 16174686381) (lf 138546787303452) (lf 16174686381) (lf 16174686381)) (node (lf 132505178595533) (lf 1144016568390025274) (lf 132505178595533) (lf 132505178595533)) (node (lf 8121131061) (lf 1022431475360464928) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537319477261) (lf 95666572017710) (lf 990895282449776666) (lf 33537319477261)) (node (lf 1515701) (lf 981871586225848350) (lf 1515701) (lf 1515701)) (node (lf 16913244378) (lf 8855473096552094679118) (lf 16913244378) (lf 16913244378)) (node (lf 14093884496544902529086) (lf 138002668585022) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 286727) (lf 3178761) (lf 1044959922079203408) (lf 286727)) (node (lf 34636696870927) (lf 1144013269854748679) (lf 7969786161343779700768) (lf 34636696870927)) (node (lf 103916399648923) (lf 1144001175227236382) (lf 103916399648923) (lf 103916399648923)) (node (lf 729169) (lf 1117012562409111636) (lf 729169) (lf 729169))) (node (node (lf 1646761) (lf 3178809) (lf 990893082486964236) (lf 1646761)) (node (lf 3825541159) (lf 119855693725786) (lf 990910677089189936) (lf 3825541159)) (node (lf 112713432342723) (lf 9371756733043346669614) (lf 112713432342723) (lf 112713432342723)) (node (lf 909387) (lf 9372063008604333998182) (lf 909387) (lf 909387))) (node (node (lf 5436219409) (lf 3539301) (lf 120955809021966) (lf 5436219409)) (node (lf 26941189349391) (lf 981883680853491740) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912724082829) (lf 1035926877187522612) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312605488242360368) (lf 1044959918052671508) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10268893333) (lf 126452897726492) (lf 693636810148102166) (lf 10268893333)) (node (lf 29140480991253) (lf 1144050653250650140) (lf 29140480991253) (lf 29140480991253)) (node (lf 119860928987282) (lf 981896874993303628) (lf 119860928987282) (lf 119860928987282)) (node (lf 2089207) (lf 1044959919126413348) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1335435) (lf 3293455) (lf 7674485122781442850828) (lf 1335435)) (node (lf 87421510402190) (lf 112159112200268) (lf 120957016981536) (lf 87421510402190)) (node (lf 68723570810909) (lf 8855247897879028072492) (lf 68723570810909) (lf 68723570810909)) (node (lf 107598678076773038304280612) (lf 1144050653250650196) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13624270987) (lf 3277119) (lf 5903624714399380570126) (lf 13624270987)) (node (lf 15637815465) (lf 1144040757645852677) (lf 990910677894496316) (lf 15637815465)) (node (lf 1035937878814244998) (lf 9371873826633658515502) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056363) (lf 1022418279878557708) (lf 2056363) (lf 2056363))) (node (node (lf 3422773267) (lf 3408241) (lf 693635710636474388) (lf 3422773267)) (node (lf 96218744414351) (lf 1144016568389681180) (lf 96218744414351) (lf 96218744414351)) (node (lf 1695823) (lf 9372062981116543303732) (lf 1695823) (lf 1695823)) (node (lf 958515) (lf 1022405086678351898) (lf 958515) (lf 958515))) (node (node (lf 50031738724379) (lf 86870478995486) (lf 792716001950433302) (lf 50031738724379)) (node (lf 103915996881045) (lf 7527082316872943042590) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511405016791359471638) (lf 9372026965513663807564) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 136905641238745) (lf 1022435874480783408) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 188423) (lf 3440925) (lf 990874390789013516) (lf 188423)) (node (lf 12013887651) (lf 1080977169192976462) (lf 7969786163542802956324) (lf 12013887651)) (node (lf 69823216705567) (lf 9150512896649229615148) (lf 69823216705567) (lf 69823216705567)) (node (lf 62129454243941) (lf 1144040757645852758) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 774698310208405636) (lf 3375437) (lf 675618013592076302) (lf 774698310208405636)) (node (lf 12550758563) (lf 837756396002066460) (lf 12550758563) (lf 12550758563)) (node (lf 14564270279) (lf 1035923578652753966) (lf 14564270279) (lf 14564270279)) (node (lf 16175177901) (lf 1022407284896333838) (lf 16175177901) (lf 16175177901))) (node (node (lf 46732801187861) (lf 3473785) (lf 738671706910261268) (lf 46732801187861)) (node (lf 91882494582086001678942224) (lf 5772050460) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1071971074416623758) (lf 1035930175722405946) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2023603) (lf 138003474497562) (lf 2023603) (lf 2023603))) (node (node (lf 981886983952621714) (lf 94566926286892) (lf 7674566195271317061658) (lf 981886983952621714)) (node (lf 135252279705766) (lf 8855355976573503766558) (lf 135252279705766) (lf 135252279705766)) (node (lf 136354006106264) (lf 1117005965339312206) (lf 136354006106264) (lf 136354006106264)) (node (lf 1711436586065756268) (lf 936852083230507068) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 598041) (lf 3309863) (lf 990879888347234316) (lf 598041)) (node (lf 1368103) (lf 119855827861590) (lf 990906278237306916) (lf 1368103)) (node (lf 5033730115) (lf 1035922479141126188) (lf 5033730115) (lf 5033730115)) (node (lf 108807751488355205353373736) (lf 9372026973210245202010) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 113811198828687) (lf 3440987) (lf 7674566188674247294990) (lf 113811198828687)) (node (lf 103915460059277) (lf 918829986595848220) (lf 103915460059277) (lf 103915460059277)) (node (lf 13758980235) (lf 9297996781644673400884) (lf 13758980235) (lf 13758980235)) (node (lf 16175194343) (lf 1022405086275698708) (lf 16175194343) (lf 16175194343))) (node (node (lf 10256777031044682629126) (lf 3506559) (lf 846758097967349780) (lf 10256777031044682629126)) (node (lf 1466419) (lf 1117012562409111580) (lf 1466419) (lf 1466419)) (node (lf 132505178579145) (lf 9372026955618059157562) (lf 132505178579145) (lf 132505178579145)) (node (lf 7852564565) (lf 138003474546720) (lf 7852564565) (lf 7852564565))) (node (node (lf 10478020865789331144716) (lf 1116988374025961518) (lf 7969930273233320935450) (lf 10478020865789331144716)) (node (lf 2039993) (lf 1144001175227105310) (lf 2039993) (lf 2039993)) (node (lf 745551) (lf 9150666037728258162766) (lf 745551) (lf 745551)) (node (lf 2089201) (lf 16846127166) (lf 2089201) (lf 2089201))))) (node (node (node (node (lf 286739) (lf 3293449) (lf 120960775577688) (lf 286739)) (node (lf 2080563215) (lf 102263507550266) (lf 7674674284960909033504) (lf 2080563215)) (node (lf 1126003273486385306) (lf 9150666011339979096094) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 193519952724000) (lf 131948912345172) (lf 193519952724000) (lf 193519952724000))) (node (node (lf 1812045835) (lf 3309881) (lf 990895281510252556) (lf 1812045835)) (node (lf 7046766629) (lf 126452897726564) (lf 990895284463042616) (lf 7046766629)) (node (lf 112163609419908) (lf 837765194913890350) (lf 112163609419908) (lf 112163609419908)) (node (lf 109412288176133264657432618) (lf 9372081028500401651824) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14026940559) (lf 3457383) (lf 7969930266636251168782) (lf 14026940559)) (node (lf 61027123601455) (lf 1116991671687872540) (lf 61027123601455) (lf 61027123601455)) (node (lf 130306960662733) (lf 1144013269855027252) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507191877809) (lf 1022408384944848918) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805780629) (lf 136348502523932) (lf 6493974572352735019030) (lf 10805780629)) (node (lf 33538661720085) (lf 774706003098042398) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972254741) (lf 1117004865827684428) (lf 48933972254741) (lf 48933972254741)) (node (lf 66527500640313) (lf 1022431475763118118) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1597603) (lf 3277077) (lf 5903624713299868942348) (lf 1597603)) (node (lf 2214830105) (lf 112159112331340) (lf 7674737335355692335136) (lf 2214830105)) (node (lf 12685107381) (lf 837764094462738476) (lf 12685107381) (lf 12685107381)) (node (lf 108203214782563847118798918) (lf 1080983764853276758) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1155085) (lf 3195205) (lf 6936642382528994508814) (lf 1155085)) (node (lf 3154485291) (lf 1144046255204073477) (lf 7674737355146901635140) (lf 3154485291)) (node (lf 4899528773) (lf 1116988373153251374) (lf 4899528773) (lf 4899528773)) (node (lf 7584194661) (lf 1022424876948422668) (lf 7584194661) (lf 7584194661))) (node (node (lf 14161191059) (lf 3539313) (lf 990876590349172756) (lf 14161191059)) (node (lf 8781442908838841073806) (lf 1117004865827602460) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5302181903) (lf 927843783591706682) (lf 5302181903) (lf 5302181903)) (node (lf 811091) (lf 1022413882771505178) (lf 811091) (lf 811091))) (node (node (lf 85232590831888008332066826) (lf 1144001175697211422) (lf 7231970436092025864214) (lf 85232590831888008332066826)) (node (lf 9002857885867424759956) (lf 9297969747952281223198) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120901719) (lf 113255469711438) (lf 8120901719) (lf 8120901719)) (node (lf 16711884985) (lf 846777891659677752) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 1237127) (lf 3211553) (lf 693631312589963276) (lf 1237127)) (node (lf 55528894341157) (lf 1144027564110495822) (lf 7674674287159932289060) (lf 55528894341157)) (node (lf 12685090993) (lf 94564711563308) (lf 12685090993) (lf 12685090993)) (node (lf 66528037642343) (lf 1135043453861691478) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 918828891648401540) (lf 3490125) (lf 5903651735997144842254) (lf 918828891648401540)) (node (lf 33538393350181) (lf 1080950779503951900) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638012101) (lf 9150620984139798331438) (lf 15638012101) (lf 15638012101)) (node (lf 1135039063399170220) (lf 846754801915494414) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 83418980840616371656237060) (lf 3375485) (lf 8560027921910960783380) (lf 83418980840616371656237060)) (node (lf 11879702701) (lf 136347495596060) (lf 11879702701) (lf 11879702701)) (node (lf 62127843434573) (lf 1144016568389910586) (lf 62127843434573) (lf 62127843434573)) (node (lf 1859795) (lf 1022413883174158368) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236565) (lf 1144008872278605868) (lf 6494001596149522546714) (lf 18143888236565)) (node (lf 135251876954262) (lf 927828390428917790) (lf 135251876954262) (lf 135251876954262)) (node (lf 121510733373595) (lf 9150566958536455831630) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980549821) (lf 120958896332860) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1253511) (lf 3440941) (lf 7674584201973245181964) (lf 1253511)) (node (lf 10847144907794660253702) (lf 126452897726550) (lf 8560118003799113007142) (lf 10847144907794660253702)) (node (lf 13624729795) (lf 1144008871808630828) (lf 13624729795) (lf 13624729795)) (node (lf 136904835915977) (lf 1117019159478976612) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7600842271574581174406) (lf 3375457) (lf 7674584203072756809742) (lf 7600842271574581174406)) (node (lf 103915728511117) (lf 981880382318559260) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698504387) (lf 927840485056823348) (lf 14698504387) (lf 14698504387)) (node (lf 17114718439) (lf 846758100450377748) (lf 17114718439) (lf 17114718439))) (node (node (lf 711652314142883974) (lf 94567060045852) (lf 8560136008302017871892) (lf 711652314142883974)) (node (lf 11289668610479358230546) (lf 131948912345116) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 8855378520966094717072) (lf 927853679062138956) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16980549813) (lf 1022418281489170468) (lf 16980549813) (lf 16980549813))) (node (node (lf 18144022454287) (lf 918833288956182580) (lf 6493992592248802672672) (lf 18144022454287)) (node (lf 16711622837) (lf 1080950779504410654) (lf 16711622837) (lf 16711622837)) (node (lf 1040471) (lf 9372062995410194464846) (lf 1040471) (lf 1040471)) (node (lf 2040049) (lf 1130517868833275972) (lf 2040049) (lf 2040049))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 5460875833932270125068) (lf 1138821)) (node (lf 88521357615247) (lf 102263641784378) (lf 846764695037116448) (lf 88521357615247)) (node (lf 33539064504365) (lf 9372062969021915398174) (lf 33539064504365) (lf 33539064504365)) (node (lf 811075) (lf 1080990361923141716) (lf 811075) (lf 811075))) (node (node (lf 2885902347) (lf 3440955) (lf 1044912086343729164) (lf 2885902347)) (node (lf 11342766245) (lf 136348368306276) (lf 882808885621538876) (lf 11342766245)) (node (lf 98531217785703672605851654) (lf 918829987267182638) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941675) (lf 1022395190134030348) (lf 1941675) (lf 1941675))) (node (node (lf 11879587985) (lf 3342697) (lf 6789077440436839301140) (lf 11879587985)) (node (lf 91277957943850287122169894) (lf 927843783054671900) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121509793800333) (lf 1116991671688265780) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175145169) (lf 1022424877619511318) (lf 16175145169) (lf 16175145169))) (node (node (lf 14563942553) (lf 139646903238684) (lf 7305631311597431685142) (lf 14563942553)) (node (lf 93091568025196665124454420) (lf 6862972508620426952734) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308434414017740820) (lf 9371927886321861476428) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 113643491687329514818043960) (lf 846773493613166640) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 172037) (lf 3211543) (lf 6936642381429482881036) (lf 172037)) (node (lf 10805829777) (lf 1144026464464650316) (lf 8560226086891635212320) (lf 10805829777)) (node (lf 139100906021037) (lf 7600977387255553949740) (lf 139100906021037) (lf 139100906021037)) (node (lf 108203214782563297027211302) (lf 126450683117654) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 42334217805837) (lf 3342661) (lf 7969660050658608447502) (lf 42334217805837)) (node (lf 3959775243) (lf 1135043454465704056) (lf 8560262135479863541828) (lf 3959775243)) (node (lf 5436416069) (lf 1035923578652639278) (lf 5436416069) (lf 5436416069)) (node (lf 8389501029) (lf 120955675107340) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013756563) (lf 3473779) (lf 6789122476433113088020) (lf 12013756563)) (node (lf 1450033) (lf 113255469662236) (lf 1450033) (lf 1450033)) (node (lf 131405666967751) (lf 9298086856935755857978) (lf 131405666967751) (lf 131405666967751)) (node (lf 2023669) (lf 124804905025562) (lf 2023669) (lf 2023669))) (node (node (lf 120407194820755) (lf 810742499852582956) (lf 990895282181341206) (lf 120407194820755)) (node (lf 12416606375) (lf 837756398820868126) (lf 12416606375) (lf 12416606375)) (node (lf 66526426865689) (lf 1080977167783460942) (lf 66526426865689) (lf 66526426865689)) (node (lf 1040507) (lf 1022431476971077688) (lf 1040507) (lf 1040507)))) (node (node (node (lf 139271) (lf 3195173) (lf 990876589812301836) (lf 139271)) (node (lf 88255274414894044227608580) (lf 126452763508820) (lf 7674692301558441803812) (lf 88255274414894044227608580)) (node (lf 1548465) (lf 94564711579692) (lf 1548465) (lf 1548465)) (node (lf 66527500754985) (lf 1080983764853358682) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 81605370651179753903570950) (lf 3391829) (lf 990876589946519566) (lf 81605370651179753903570950)) (node (lf 90673421238059478307651620) (lf 927836086473162780) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663051) (lf 9298276001523035996206) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 1022425976594284558) (lf 7584211023) (lf 7584211023))) (node (node (lf 810731505810817156) (lf 3473789) (lf 792714902438805524) (lf 810731505810817156)) (node (lf 16174686383) (lf 6711590940) (lf 16174686383) (lf 16174686383)) (node (lf 7583965257) (lf 9371927876426256826426) (lf 7583965257) (lf 7583965257)) (node (lf 2007157) (lf 124805307678752) (lf 2007157) (lf 2007157))) (node (node (lf 33537051025429) (lf 918829990421299246) (lf 990893083426488346) (lf 33537051025429)) (node (lf 1405189058262892568) (lf 9150512888952648220702) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 9224362949183415074970) (lf 1080977167783592014) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9335178535360133824700) (lf 1044959920737026108) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1253509) (lf 3211569) (lf 6936768482219049484300) (lf 1253509)) (node (lf 15503532199) (lf 138546787303429) (lf 846773491130138672) (lf 15503532199)) (node (lf 1613893) (lf 9372026947921477763116) (lf 1613893) (lf 1613893)) (node (lf 1080992019110232232) (lf 1144046255204073572) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 2214731791) (lf 3490145) (lf 7674593210272011567118) (lf 2214731791)) (node (lf 6936768500368374268044) (lf 1116988373152940060) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 42336231399437) (lf 9298086853637220974644) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718383) (lf 1022424877485293588) (lf 17114718383) (lf 17114718383))) (node (node (lf 3825410071) (lf 98959536390151) (lf 1044916484390240276) (lf 3825410071)) (node (lf 12148170899) (lf 1080990361923141660) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 9371873843126332932172) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 1022424878559035428) (lf 8121147495) (lf 8121147495))) (node (node (lf 34636831121431) (lf 98965106901044) (lf 7969732118148251156512) (lf 34636831121431)) (node (lf 34638710399027) (lf 981871586896986142) (lf 34638710399027) (lf 34638710399027)) (node (lf 1040415) (lf 126450683002964) (lf 1040415) (lf 1040415)) (node (lf 3227907) (lf 1022431477910601798) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 1130522267685158992) (lf 548869)) (node (lf 17044242358287) (lf 1116991672560844852) (lf 6789194540624220913696) (lf 17044242358287)) (node (lf 94905178124558541550600218) (lf 1080950779504525342) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5839118367) (lf 119853479051348) (lf 5839118367) (lf 5839118367))) (node (node (lf 1646737) (lf 3424565) (lf 8560081960708442816524) (lf 1646737)) (node (lf 1384489) (lf 139646903238742) (lf 7969930285327948841008) (lf 1384489)) (node (lf 97926090784102505085681668) (lf 810743596210094126) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 893027) (lf 9298240003512342544486) (lf 893027) (lf 893027))) (node (node (lf 5435957261) (lf 3424613) (lf 846754799432466446) (lf 5435957261)) (node (lf 8707709976289488437388) (lf 927840484519739420) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249124496039062568972) (lf 1116991671688134708) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13577312605488510992464) (lf 120956211978260) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3825475609) (lf 112155286536199) (lf 8560262109091584475156) (lf 3825475609)) (node (lf 12550824083) (lf 1135039055815114780) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 1117004865827668044) (lf 6107619411) (lf 6107619411)) (node (lf 16712130791) (lf 1130517866685792292) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1204359) (lf 3211535) (lf 6936615359831718608908) (lf 1204359)) (node (lf 87971601793174) (lf 1135009369605242938) (lf 891800691847708704) (lf 87971601793174)) (node (lf 68723570860061) (lf 9150368781461153497132) (lf 68723570860061) (lf 68723570860061)) (node (lf 57731139018789) (lf 1135039055815114836) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13624254603) (lf 3244349) (lf 990910674673270796) (lf 13624254603)) (node (lf 12416524453) (lf 139647037456484) (lf 7969930291925018607676) (lf 12416524453)) (node (lf 127007486173379) (lf 8486430111093989425198) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859787) (lf 1022407284762116108) (lf 1859787) (lf 1859787))) (node (node (lf 1812111379) (lf 3539307) (lf 5903651739295679725588) (lf 1812111379)) (node (lf 97318524477583) (lf 1080966172666970140) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132620) (lf 9150666023434607001652) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974965) (lf 124809334931478) (lf 974965) (lf 974965))) (node (node (lf 50029859676187) (lf 837756401035460638) (lf 6789140491931134230550) (lf 50029859676187)) (node (lf 134702859493557) (lf 9297942726354516951070) (lf 134702859493557) (lf 134702859493557)) (node (lf 48934106488855) (lf 9150621000632472748108) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775325369) (lf 936845486160740400) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1351813) (lf 3162395) (lf 5903633720499123699724) (lf 1351813)) (node (lf 11476967587) (lf 113255469662215) (lf 6936768495413189017636) (lf 11476967587)) (node (lf 1135011022429913260) (lf 9371864818334892130348) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9076870068535266394278) (lf 1080990361923141718) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 95117487743115) (lf 3293511) (lf 6493929531958414721038) (lf 95117487743115)) (node (lf 11745452195) (lf 1144052852743716988) (lf 11745452195) (lf 11745452195)) (node (lf 7047159881) (lf 981880382990008366) (lf 7047159881) (lf 7047159881)) (node (lf 7315497005) (lf 1022399588314824718) (lf 7315497005) (lf 7315497005))) (node (node (lf 29139004497941) (lf 3408249) (lf 990879888884105236) (lf 29139004497941)) (node (lf 62125695672361) (lf 1117005965339246620) (lf 62125695672361) (lf 62125695672361)) (node (lf 936862535504150670) (lf 1144016568389894202) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2056439) (lf 972862188551864346) (lf 2056439) (lf 2056439))) (node (node (lf 120409073868939) (lf 94566926155820) (lf 720660606935629850) (lf 120409073868939)) (node (lf 12013854871) (lf 8043699237328807100446) (lf 12013854871) (lf 12013854871)) (node (lf 16644776088) (lf 113256409251918) (lf 16644776088) (lf 16644776088)) (node (lf 2056411) (lf 882808887701962812) (lf 2056411) (lf 2056411)))) (node (node (node (lf 335889) (lf 3211559) (lf 720652910354235404) (lf 335889)) (node (lf 810740302977712260) (lf 139646433132551) (lf 8560172045895129923620) (lf 810740302977712260)) (node (lf 1450145) (lf 1144008871808516140) (lf 1450145) (lf 1450145)) (node (lf 66527500738601) (lf 9371981937213971415130) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 96217938911371) (lf 3277145) (lf 6936696425724523053070) (lf 96217938911371)) (node (lf 97318390292621) (lf 1116987273641295900) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893214411) (lf 837768492375031860) (lf 13893214411) (lf 13893214411)) (node (lf 8523735119) (lf 138003474399246) (lf 8523735119) (lf 8523735119))) (node (node (lf 84023517438318590189256710) (lf 3408255) (lf 7969822183543728963604) (lf 84023517438318590189256710)) (node (lf 16174686377) (lf 139646433148956) (lf 16174686377) (lf 16174686377)) (node (lf 114912858316945) (lf 9371981919621785370682) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389566565) (lf 1022435873407041568) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537050976269) (lf 95666437914670) (lf 120956614328346) (lf 33537050976269)) (node (lf 16711622837) (lf 1035914782559600670) (lf 16711622837) (lf 16711622837)) (node (lf 138553297944780) (lf 9150621001731984375886) (lf 138553297944780) (lf 138553297944780)) (node (lf 140204511772910) (lf 118753900298302) (lf 140204511772910) (lf 140204511772910))))) (node (node (node (node (lf 548871) (lf 3211529) (lf 1130531063778312272) (lf 548871)) (node (lf 2080595983) (lf 1144013270459334708) (lf 990888685782564896) (lf 2080595983)) (node (lf 103916399583387) (lf 9150620975343705309214) (lf 103916399583387) (lf 103916399583387)) (node (lf 729121) (lf 1135026961187029076) (lf 729121) (lf 729121))) (node (node (lf 7379454317793767374980) (lf 3211577) (lf 846753699920838668) (lf 7379454317793767374980)) (node (lf 7046766631) (lf 1080983766262743130) (lf 8560262124484747264048) (lf 7046766631)) (node (lf 918844288368394372) (lf 7600896323561772761134) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 909355) (lf 9372081023002843512934) (lf 909355) (lf 909355))) (node (node (lf 9731956877) (lf 3359079) (lf 7305793436785970806798) (lf 9731956877)) (node (lf 34637904994343) (lf 98962757812252) (lf 34637904994343) (lf 34637904994343)) (node (lf 121509793849485) (lf 1080962874132316212) (lf 121509793849485) (lf 121509793849485)) (node (lf 13577312604388730732592) (lf 1022401787874983958) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10805780631) (lf 131950321729564) (lf 990876590483390486) (lf 10805780631)) (node (lf 33538930286629) (lf 1144052852273938460) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972369477) (lf 112156897624140) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023655) (lf 846767996055027750) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597579) (lf 3178773) (lf 7969633027961332547596) (lf 1597579)) (node (lf 1318945) (lf 112159112216652) (lf 1044923081460006944) (lf 1318945)) (node (lf 68723570745373) (lf 9297969755648862617644) (lf 68723570745373) (lf 68723570745373)) (node (lf 107598678076771388835266596) (lf 1144052852273938516) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11476885643) (lf 3350935) (lf 6051198666989325418510) (lf 11476885643)) (node (lf 15637881001) (lf 1144040758115811430) (lf 972891874627551294) (lf 15637881001)) (node (lf 1035941177416278150) (lf 95663283666990) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1663147) (lf 846753702403866636) (lf 1663147) (lf 1663147))) (node (node (lf 10134659219) (lf 3441009) (lf 7305604288900155785236) (lf 10134659219)) (node (lf 131403384938639) (lf 927853678659469340) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465223) (lf 9372080995515052818484) (lf 5436465223) (lf 5436465223)) (node (lf 974947) (lf 1130491477735243802) (lf 974947) (lf 974947))) (node (node (lf 50031738740763) (lf 86870344892446) (lf 6936804516513626652694) (lf 50031738740763)) (node (lf 134702859460773) (lf 7600869293167915466782) (lf 134702859460773) (lf 134702859460773)) (node (lf 1777753) (lf 9298276018015710412876) (lf 1777753) (lf 1777753)) (node (lf 136905641107641) (lf 124809335144496) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 319495) (lf 3490077) (lf 5903651734897633214476) (lf 319495)) (node (lf 8338730055520019054755) (lf 1117005966212005966) (lf 990888686051000356) (lf 8338730055520019054755)) (node (lf 69823216607263) (lf 9371873825534146887724) (lf 69823216607263) (lf 69823216607263)) (node (lf 66527500755045) (lf 1117024657037197398) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 918813498284261508) (lf 3391821) (lf 7969669057857863204878) (lf 918813498284261508)) (node (lf 12550758539) (lf 927828389891653660) (lf 12550758539) (lf 12550758539)) (node (lf 15638012103) (lf 1080959575597547566) (lf 15638012103) (lf 15638012103)) (node (lf 16980484301) (lf 1022408384407977998) (lf 16980484301) (lf 16980484301))) (node (node (lf 83417800140907063963435012) (lf 3506553) (lf 7674584206371291693076) (lf 83417800140907063963435012)) (node (lf 11216124826914795126800) (lf 119852807913500) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1071970524325265550) (lf 1080966172667199546) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2056419) (lf 1044959918455324698) (lf 2056419) (lf 2056419))) (node (node (lf 981886983952621706) (lf 1080958477495304236) (lf 7969714100451206758426) (lf 981886983952621706)) (node (lf 135252279705750) (lf 9150503881753393463326) (lf 135252279705750) (lf 135252279705750)) (node (lf 1794139) (lf 1135020364117229646) (lf 1794139) (lf 1794139)) (node (lf 14020088513050675347516) (lf 1022431477239513148) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 598057) (lf 3326247) (lf 6493992581253686394892) (lf 598057)) (node (lf 10846892702916925472774) (lf 8926298198) (lf 6789194543922755797030) (lf 10846892702916925472774)) (node (lf 13356277955) (lf 1080958476085919788) (lf 13356277955) (lf 13356277955)) (node (lf 136905372803303) (lf 9372063002007264231514) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 6420178585566483398790) (lf 3473755) (lf 7969714093854136991758) (lf 6420178585566483398790)) (node (lf 103915728511141) (lf 927837185984806940) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893198019) (lf 9371783757939645825076) (lf 13893198019) (lf 13893198019)) (node (lf 17114734831) (lf 1022407285298987028) (lf 17114734831) (lf 17114734831))) (node (node (lf 10268893331) (lf 95666437472263) (lf 7674692292762348781588) (lf 10268893331)) (node (lf 3959857203) (lf 1135026961187029020) (lf 3959857203) (lf 3959857203)) (node (lf 132505178579089) (lf 9298276008120105762874) (lf 132505178579089) (lf 132505178579089)) (node (lf 7852564533) (lf 1044959918857977888) (lf 7852564533) (lf 7852564533))) (node (node (lf 10478020867438799912972) (lf 1135002772535476270) (lf 990906277566218266) (lf 10478020867438799912972)) (node (lf 16711622825) (lf 981871586225864734) (lf 16711622825) (lf 16711622825)) (node (lf 1040475) (lf 9298239990318203011150) (lf 1040475) (lf 1040475)) (node (lf 16980582641) (lf 127558583386174) (lf 16980582641) (lf 16980582641))))) (node (node (node (node (lf 548883) (lf 3326217) (lf 138003475005528) (lf 548883)) (node (lf 4228112407) (lf 102260353220613) (lf 7969822190140798730272) (lf 4228112407)) (node (lf 9224218816401005428890) (lf 9298239963929923944478) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1859683) (lf 136347495727188) (lf 1859683) (lf 1859683))) (node (node (lf 2885787659) (lf 3326265) (lf 8560136003903971360780) (lf 2885787659)) (node (lf 3825606697) (lf 131948912345093) (lf 8560136028093227171896) (lf 3825606697)) (node (lf 1630279) (lf 9297996778346138517550) (lf 1630279) (lf 1630279)) (node (lf 1958125) (lf 9372081032898448162936) (lf 1958125) (lf 1958125))) (node (node (lf 10805715085) (lf 3178857) (lf 990906276760911886) (lf 10805715085)) (node (lf 34637770743823) (lf 1135006070465789980) (lf 34637770743823) (lf 34637770743823)) (node (lf 121510062301325) (lf 9371927873127721943092) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175177937) (lf 1022413882503069718) (lf 16175177937) (lf 16175177937))) (node (node (lf 12416393365) (lf 138547391594524) (lf 6789122477532624715798) (lf 12416393365)) (node (lf 64324987297813) (lf 9297933719155262193694) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308436063486623812) (lf 1135019264605601868) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 13872496543863466164312) (lf 124809335062566) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 7158066364012550996100) (lf 3293461) (lf 6051198665889813790732) (lf 7158066364012550996100)) (node (lf 2214830097) (lf 1080976069681348684) (lf 990900780410650656) (lf 2214830097)) (node (lf 12685107373) (lf 9150422824656682041388) (lf 12685107373) (lf 12685107373)) (node (lf 108203214782563847118798886) (lf 1117012562409111638) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 15944059559947) (lf 3227973) (lf 666610814337318926) (lf 15944059559947)) (node (lf 3959791659) (lf 1144046255673950320) (lf 7969930296323065118788) (lf 3959791659)) (node (lf 5436416071) (lf 1144009971320127534) (lf 5436416071) (lf 5436416071)) (node (lf 8389533805) (lf 1022425976460066828) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403111059) (lf 3359091) (lf 6051252713483388846100) (lf 10403111059)) (node (lf 1071953480082866318) (lf 1135019264605519900) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 100949364581849158054887438) (lf 8486430117691059191866) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 811059) (lf 1022418280818081818) (lf 811059) (lf 811059))) (node (node (lf 85232590957989897477251090) (lf 1144001175226662919) (lf 7305757412386998288406) (lf 85232590957989897477251090)) (node (lf 9002839869819446395028) (lf 9371756724247253647390) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120901717) (lf 981897974504915022) (lf 8120901717) (lf 8120901717)) (node (lf 136904835801273) (lf 1022420481854636088) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1368199) (lf 3244321) (lf 7305604284502109274124) (lf 1368199)) (node (lf 88253503491431971867082756) (lf 8926183508) (lf 990893084097576996) (lf 88253503491431971867082756)) (node (lf 12685090977) (lf 1116987273641623596) (lf 12685090977) (lf 12685090977)) (node (lf 62129454243913) (lf 1144050653250650198) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1171471) (lf 3457359) (lf 6125012664882062114830) (lf 1171471)) (node (lf 26941055082509) (lf 1144001175226662940) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564335817) (lf 9371981913024715604014) (lf 14564335817) (lf 14564335817)) (node (lf 1957999) (lf 1022420479036063758) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190675) (lf 3391869) (lf 747678906165018644) (lf 99516071190675)) (node (lf 132503030849709) (lf 138546787287068) (lf 132503030849709) (lf 132503030849709)) (node (lf 7583965263) (lf 981886980059775034) (lf 7583965263) (lf 7583965263)) (node (lf 1859763) (lf 1022418281220735008) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236557) (lf 1144008872412823596) (lf 747682204699901978) (lf 18143888236557)) (node (lf 1515577) (lf 8043708244528061857822) (lf 1515577) (lf 1515577)) (node (lf 1126020867820241098) (lf 9298140911126400680014) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 16980484317) (lf 124809335242812) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1384583) (lf 3457325) (lf 7969732107153134878732) (lf 1384583)) (node (lf 10847144907794593103878) (lf 131950321729622) (lf 6936804530807277813808) (lf 10847144907794593103878)) (node (lf 14161600707) (lf 8855473077860397006892) (lf 14161600707) (lf 14161600707)) (node (lf 136904835915945) (lf 1135033558256894052) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7600842271574514024582) (lf 3408225) (lf 6789149494732342476814) (lf 7600842271574514024582)) (node (lf 130304007577741) (lf 95664222879772) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698504331) (lf 8486430114392524308532) (lf 14698504331) (lf 14698504331)) (node (lf 16040911055) (lf 1022420479438716948) (lf 16040911055) (lf 16040911055))) (node (node (lf 1253401) (lf 95666437472284) (lf 936830091722735636) (lf 1253401)) (node (lf 1482931) (lf 136347495727132) (lf 1482931) (lf 1482931)) (node (lf 1080978823360118928) (lf 927853679196356684) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 138555110105268) (lf 846766896543399972) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 34636831121435) (lf 927840488210939956) (lf 6789140497428692369440) (lf 34636831121435)) (node (lf 16711622825) (lf 1116979577060245534) (lf 16711622825) (lf 16711622825)) (node (lf 712735) (lf 9372081009808703979598) (lf 712735) (lf 712735)) (node (lf 139654890193136) (lf 1022435875822960708) (lf 139654890193136) (lf 139654890193136))))) (node (node (node (node (lf 1204357) (lf 3260685) (lf 5903597691702104670220) (lf 1204357)) (node (lf 88521357582479) (lf 981886982274367546) (lf 7674692299359418548256) (lf 88521357582479)) (node (lf 33539064504349) (lf 9372080983420424912926) (lf 33539064504349) (lf 33539064504349)) (node (lf 811043) (lf 1117019159478976596) (lf 811043) (lf 811043))) (node (node (lf 5033385995) (lf 3473723) (lf 7305793435686459179020) (lf 5033385995)) (node (lf 11879653543) (lf 138547391594596) (lf 936852081955291196) (lf 11879653543)) (node (lf 98531217821732469624815622) (lf 918829988206706734) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958115) (lf 1022398488668962828) (lf 1958115) (lf 1958115))) (node (node (lf 14027071633) (lf 3359083) (lf 6936651393026784149524) (lf 14027071633)) (node (lf 91277957880799342247591950) (lf 102260219002908) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130306960629901) (lf 1144013269855141940) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175145137) (lf 1022425977131155478) (lf 16175145137) (lf 16175145137))) (node (node (lf 14564139161) (lf 139646432673799) (lf 7674566193072293806102) (lf 14564139161)) (node (lf 93091568025198314593222676) (lf 7527055295275178770462) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544308436063486509076) (lf 1035940071327170636) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 13872496542763149099064) (lf 1022420481317765168) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 303109) (lf 3227927) (lf 666609714825691148) (lf 303109)) (node (lf 88521290481808) (lf 1144026464598868044) (lf 990910676015448096) (lf 88521290481808)) (node (lf 12685058221) (lf 918828887755554860) (lf 12685058221) (lf 12685058221)) (node (lf 131407277777063) (lf 131948912345174) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 80999653353768227677749252) (lf 3162439) (lf 990873291411587086) (lf 80999653353768227677749252)) (node (lf 11745468587) (lf 1144050653250650117) (lf 990906280519008326) (lf 11745468587)) (node (lf 5973286981) (lf 1080959575597432878) (lf 5973286981) (lf 5973286981)) (node (lf 7315693645) (lf 124809334849548) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161240211) (lf 3506547) (lf 6936696429023057936404) (lf 14161240211)) (node (lf 26941189365801) (lf 981897974504865820) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912858267791) (lf 9371873833230728282170) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056437) (lf 137999044558874) (lf 2056437) (lf 2056437))) (node (node (lf 102815008776331) (lf 810742494416699399) (lf 8560136009401529499670) (lf 102815008776331)) (node (lf 12416606359) (lf 9297996769550045495326) (lf 12416606359) (lf 12416606359)) (node (lf 8120901705) (lf 1117005965339295822) (lf 8120901705) (lf 8120901705)) (node (lf 1007707) (lf 1022435875017654328) (lf 1007707) (lf 1007707)))) (node (node (node (lf 204807) (lf 3227941) (lf 6051252709085342334988) (lf 204807)) (node (lf 99517413499043) (lf 131950321729620) (lf 7969840206738331500580) (lf 99517413499043)) (node (lf 1548449) (lf 1035922479141011500) (lf 1548449) (lf 1548449)) (node (lf 66528037642341) (lf 1117012562409193562) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81605370723245044590043142) (lf 3424597) (lf 6051252710184853962766) (lf 81605370723245044590043142)) (node (lf 90673421184014633310388236) (lf 94563771711516) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5302231115) (lf 9372062977818008420398) (lf 5302231115) (lf 5302231115)) (node (lf 7584210991) (lf 936826794463068174) (lf 7584210991) (lf 7584210991))) (node (node (lf 98966046916740) (lf 3506557) (lf 7674638249566820237332) (lf 98966046916740)) (node (lf 11879686313) (lf 126450683002908) (lf 11879686313) (lf 11879686313)) (node (lf 7583965201) (lf 1035930175722520634) (lf 7583965201) (lf 7583965201)) (node (lf 8389599349) (lf 137999447212064) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537051025421) (lf 927837189676056622) (lf 846761396502233114) (lf 33537051025421)) (node (lf 11511308765289616048152) (lf 9298086841542593069086) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1126020317460381850) (lf 1117005965339426894) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2089087) (lf 124807723647038) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1384581) (lf 3244337) (lf 792710504392294412) (lf 1384581)) (node (lf 11745419427) (lf 138547391594582) (lf 7231970450385677025328) (lf 11745419427)) (node (lf 55531042021443) (lf 9298276000423524368428) (lf 55531042021443) (lf 55531042021443)) (node (lf 1117020816129196200) (lf 1135043453861691492) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 3288473615) (lf 3514795) (lf 6936768483318561112078) (lf 3288473615)) (node (lf 8707709976289488486564) (lf 1135002771930857500) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388872717) (lf 9371873829932193398836) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040714415) (lf 936830092997951508) (lf 16040714415) (lf 16040714415))) (node (node (lf 5972893719) (lf 98965106622492) (lf 990899680093700116) (lf 5972893719)) (node (lf 1532083) (lf 1117019159478976540) (lf 1532083) (lf 1532083)) (node (lf 5839167571) (lf 112155958083660) (lf 5839167571) (lf 5839167571)) (node (lf 8121147479) (lf 1022425978070679588) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214846487) (lf 981883683739484212) (lf 990882088712699936) (lf 2214846487)) (node (lf 34638710399003) (lf 8855419026968287068190) (lf 34638710399003) (lf 34638710399003)) (node (lf 6107619407) (lf 131948912230484) (lf 6107619407) (lf 6107619407)) (node (lf 3260675) (lf 1022435875957178438) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 124809335406672) (lf 90119)) (node (lf 34636696870935) (lf 1135006071070359604) (lf 792721499508572192) (lf 34636696870935)) (node (lf 94905178115550791936065562) (lf 1116979577060360222) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8523538463) (lf 1035947767908483156) (lf 8523538463) (lf 8523538463))) (node (node (lf 1384601) (lf 3473717) (lf 6936804511016068513804) (lf 1384601)) (node (lf 2751782949) (lf 139646433148935) (lf 990906279042613296) (lf 2751782949)) (node (lf 97926681079912863791333380) (lf 8855247898978539700270) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 893003) (lf 9372026979807314968678) (lf 893003) (lf 893003))) (node (node (lf 3288604689) (lf 3457381) (lf 7674692289463813898254) (lf 3288604689)) (node (lf 1433647) (lf 98961684070428) (lf 1433647) (lf 1433647)) (node (lf 12249124497688531337228) (lf 1144013269855010868) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 13577312605488510992432) (lf 124809334915092) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5972959257) (lf 9060401180) (lf 1044956069761974292) (lf 5972959257)) (node (lf 1482805) (lf 1144046255204073500) (lf 1482805) (lf 1482805)) (node (lf 14698569923) (lf 1135019264605585484) (lf 14698569923) (lf 14698569923)) (node (lf 2040055) (lf 1022435873675477028) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1335431) (lf 3244303) (lf 639588117061419020) (lf 1335431)) (node (lf 87971601793166) (lf 1144016568860000314) (lf 936836688792502304) (lf 87971601793166)) (node (lf 33538661785629) (lf 6862999537914772619308) (lf 33538661785629) (lf 33538661785629)) (node (lf 64328208785445) (lf 1144046255204073556) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 10403045515) (lf 3277117) (lf 1044956069225103372) (lf 10403045515)) (node (lf 15637749925) (lf 1080990363332509798) (lf 990906279847919676) (lf 15637749925)) (node (lf 927851487757353094) (lf 9150512897748741242926) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1859755) (lf 1022408384273760268) (lf 1859755) (lf 1859755))) (node (node (lf 3422724115) (lf 3285391) (lf 6493947549655459119124) (lf 3422724115)) (node (lf 131403519221927) (lf 1116994970222805020) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854107422429315212) (lf 9298239976024551850036) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958563) (lf 138003474464790) (lf 958563) (lf 958563))) (node (node (lf 32437539397651) (lf 927828393717252126) (lf 6936714444521079078934) (lf 32437539397651)) (node (lf 101716973625493) (lf 9371729702649489375262) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839151175) (lf 9371981929517390020684) (lf 5839151175) (lf 5839151175)) (node (lf 16712114409) (lf 1022431476434206768) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 1613957) (lf 3277083) (lf 6936651388628737638412) (lf 1613957)) (node (lf 12013838499) (lf 113258758062158) (lf 792723698531827748) (lf 12013838499)) (node (lf 34638576082975) (lf 927836087010312236) (lf 34638576082975) (lf 34638576082975)) (node (lf 9076870067985174806694) (lf 1117019159478976598) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552835723) (lf 3342663) (lf 6789077437138304417806) (lf 112711552835723)) (node (lf 12550791339) (lf 1144052852877934716) (lf 12550791339) (lf 12550791339)) (node (lf 13490512069) (lf 9150566940944269787182) (lf 13490512069) (lf 13490512069)) (node (lf 16980517101) (lf 1022401787338113038) (lf 16980517101) (lf 16980517101))) (node (node (lf 46731190542357) (lf 3424633) (lf 6493992585651732906004) (lf 46731190542357)) (node (lf 62125695672337) (lf 1135020364117164060) (lf 62125695672337) (lf 62125695672337)) (node (lf 8781587041621250719886) (lf 981886979388653626) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023651) (lf 1022435873004388378) (lf 2023651) (lf 2023651))) (node (node (lf 837756402512576650) (lf 94566926172204) (lf 7231844337501482516506) (lf 837756402512576650)) (node (lf 16577257623) (lf 918821192113684510) (lf 16577257623) (lf 16577257623)) (node (lf 136354006106264) (lf 1035941170838683726) (lf 136354006106264) (lf 136354006106264)) (node (lf 2056379) (lf 1022424880169648188) (lf 2056379) (lf 2056379)))) (node (node (node (lf 598033) (lf 3227943) (lf 7674566187574735667212) (lf 598033)) (node (lf 810742502000967812) (lf 139647037456468) (lf 7674737337554715590692) (lf 810742502000967812)) (node (lf 103366442483872) (lf 9150566939844758159404) (lf 103366442483872) (lf 103366442483872)) (node (lf 108807456308923179341512744) (lf 9150666044325327929434) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 113810124955787) (lf 3359067) (lf 720654009865863182) (lf 113810124955787)) (node (lf 103915460059301) (lf 1135001672419213340) (lf 103915460059301) (lf 103915460059301)) (node (lf 13758980291) (lf 837768492509249588) (lf 13758980291) (lf 13758980291)) (node (lf 8523735087) (lf 1044959917650018318) (lf 8523735087) (lf 8523735087))) (node (node (lf 10256777027746147745798) (lf 3441023) (lf 990893083023835156) (lf 10256777027746147745798)) (node (lf 16174686353) (lf 119853479051292) (lf 16174686353) (lf 16174686353)) (node (lf 132505178595529) (lf 9150666026733141884986) (lf 132505178595529) (lf 132505178595529)) (node (lf 8389566549) (lf 120957017284640) (lf 8389566549) (lf 8389566549))) (node (node (lf 10478020867438799962132) (lf 1035923580733145134) (lf 990899680496353306) (lf 10478020867438799962132)) (node (lf 1515689) (lf 1116979577060229150) (lf 1515689) (lf 1515689)) (node (lf 16913244364) (lf 9298194954321929224270) (lf 16913244364) (lf 16913244364)) (node (lf 2089213) (lf 124809065988158) (lf 2089213) (lf 2089213))))) (node (node (node (node (lf 155659) (lf 3227913) (lf 120960775381080) (lf 155659)) (node (lf 4228112411) (lf 918836587491065914) (lf 6936804522011184791584) (lf 4228112411)) (node (lf 1126003273486450858) (lf 9298194927933650157598) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 663585) (lf 1144034160575987796) (lf 663585) (lf 663585))) (node (node (lf 1138699) (lf 3227961) (lf 7674692288364302270476) (lf 1138699)) (node (lf 3288670245) (lf 1144034161046044762) (lf 846777889176649784) (lf 3288670245)) (node (lf 109964384813188) (lf 837765193840148526) (lf 109964384813188) (lf 109964384813188)) (node (lf 811051) (lf 9298276037806919712880) (lf 811051) (lf 811051))) (node (node (lf 10805715087) (lf 3408231) (lf 7674728318260832927758) (lf 10805715087)) (node (lf 26941189316623) (lf 1035926877187244060) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301381) (lf 1116991671688151092) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175194321) (lf 1022405086409916438) (lf 16175194321) (lf 16175194321))) (node (node (lf 12416393367) (lf 131950455947292) (lf 6051252714582900473878) (lf 12416393367)) (node (lf 33538930286613) (lf 6641602572536254922782) (lf 33538930286613) (lf 33538930286613)) (node (lf 48933972369429) (lf 1035940071327055948) (lf 48933972369429) (lf 48933972369429)) (node (lf 2039929) (lf 1022424878693253158) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335443) (lf 3195157) (lf 990869992742436876) (lf 1335443)) (node (lf 2214846493) (lf 112159246434380) (lf 7969876233336327274528) (lf 2214846493)) (node (lf 11658617006051033448476) (lf 9371756731943835041836) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1892455) (lf 119853479051350) (lf 1892455) (lf 1892455))) (node (node (lf 13624369291) (lf 3547567) (lf 6124985643284297842702) (lf 13624369291)) (node (lf 8560118009301034123428) (lf 1144040757645852679) (lf 120960238354494) (lf 8560118009301034123428)) (node (lf 1035941177349128326) (lf 981880382318870574) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9224444023323630321834) (lf 1022420478901846028) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10403094675) (lf 3457393) (lf 7674539170375017906196) (lf 10403094675)) (node (lf 792729753094504590) (lf 112155958018076) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 44535523106831) (lf 918836584336949306) (lf 44535523106831) (lf 44535523106831)) (node (lf 974931) (lf 1022407285701640218) (lf 974931) (lf 974931))) (node (node (lf 50031738707987) (lf 1035914782559158279) (lf 828744798969462806) (lf 50031738707987)) (node (lf 6936804533563976614036) (lf 810734800117071902) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973401685) (lf 9372062994310682837068) (lf 5973401685) (lf 5973401685)) (node (lf 16712016089) (lf 138003474677808) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 581639) (lf 3522845) (lf 6493947545257412608012) (lf 581639)) (node (lf 1351717) (lf 1135020364721520718) (lf 8560081973902582349860) (lf 1351717)) (node (lf 1432213954964701214) (lf 94563772039212) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 57731273498697) (lf 1135039055815114838) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7527046280383705464964) (lf 3440973) (lf 990874390923231246) (lf 7527046280383705464964)) (node (lf 6862972516324592599178) (lf 86867190202396) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027399365) (lf 1116988373153382446) (lf 14027399365) (lf 14027399365)) (node (lf 16980484269) (lf 1022413881966198798) (lf 16980484269) (lf 16980484269))) (node (node (lf 83418980732527781374738436) (lf 3187075) (lf 7969732111551181389844) (lf 83418980732527781374738436)) (node (lf 11216124826914795094032) (lf 6711574556) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1712209) (lf 1116994970223034426) (lf 1712209) (lf 1712209)) (node (lf 2056403) (lf 1022407286104293408) (lf 2056403) (lf 2056403))) (node (node (lf 981886983751221386) (lf 1116987274514333740) (lf 990879889286758426) (lf 981886983751221386)) (node (lf 1107986675349635222) (lf 9371864810638310735902) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 12765696388194831515674) (lf 1144027563506188366) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1711436586065756220) (lf 972880880249536572) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 79791760605869320014184452) (lf 3375405) (lf 6936714439023520940044) (lf 79791760605869320014184452)) (node (lf 88859811084653856798556166) (lf 9060515926) (lf 6936768496512700645414) (lf 88859811084653856798556166)) (node (lf 13624713411) (lf 1116987273641754668) (lf 13624713411) (lf 13624713411)) (node (lf 132506789404873) (lf 9372081016405773746266) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7600770206283894702214) (lf 3539291) (lf 990879888481452046) (lf 7600770206283894702214)) (node (lf 97318390243469) (lf 95663149137948) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698537163) (lf 918833285802065972) (lf 14698537163) (lf 14698537163)) (node (lf 16175194319) (lf 1022413882368851988) (lf 16175194319) (lf 16175194319))) (node (node (lf 10671562903) (lf 138547391594503) (lf 7969840197942238478356) (lf 10671562903)) (node (lf 3959840803) (lf 1144034160575987740) (lf 3959840803) (lf 3959840803)) (node (lf 1080978823360118984) (lf 9372062984415078187066) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 7852433461) (lf 1022408385884373028) (lf 7852433461) (lf 7852433461))) (node (node (lf 1302559) (lf 1144009971790233646) (lf 990910675612794906) (lf 1302559)) (node (lf 16711622809) (lf 86868130185246) (lf 16711622809) (lf 16711622809)) (node (lf 745503) (lf 9372026966613175435342) (lf 745503) (lf 745503)) (node (lf 2072825) (lf 1022425980218163268) (lf 2072825) (lf 2072825))))) (node (node (node (node (lf 548899) (lf 3178765) (lf 1044959922616074328) (lf 548899)) (node (lf 4228112399) (lf 102263507566650) (lf 990893083829141536) (lf 4228112399)) (node (lf 1126002723126591642) (lf 9372026940224896368670) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 827491) (lf 138546787418196) (lf 827491) (lf 827491))) (node (node (lf 5033271307) (lf 3359035) (lf 936825693676224524) (lf 5033271307)) (node (lf 7046832169) (lf 131950321729636) (lf 972878680487870520) (lf 7046832169)) (node (lf 56630687948871) (lf 9371783754641110941742) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941731) (lf 138001326563388) (lf 1941731) (lf 1941731))) (node (node (lf 11879456909) (lf 3260777) (lf 990910674807488526) (lf 11879456909)) (node (lf 34637770711055) (lf 1144013269854748700) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323533) (lf 1035926877187637300) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177905) (lf 846759199962005526) (lf 16175177905) (lf 16175177905))) (node (node (lf 14563877013) (lf 138547525812252) (lf 6936696430122569564182) (lf 14563877013)) (node (lf 93091568025198314593337380) (lf 9371720695450234617886) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544182333624451366932) (lf 1144026463994560588) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 13872496543863466164280) (lf 1044959919260631078) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1089541) (lf 3326229) (lf 6124985642184786214924) (lf 1089541)) (node (lf 10625473221738958618640) (lf 1117004866700378188) (lf 7969930276531855818784) (lf 10625473221738958618640)) (node (lf 16980091067) (lf 9297996777246626889772) (lf 16980091067) (lf 16980091067)) (node (lf 108202919607636519910162470) (lf 1135026961187029078) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 42334217674763) (lf 3260741) (lf 7231790287708884205582) (lf 42334217674763)) (node (lf 3959808043) (lf 1144046255204073479) (lf 8560226106682844512324) (lf 3959808043)) (node (lf 5973286983) (lf 981880382318886958) (lf 5973286983) (lf 5973286983)) (node (lf 7584194637) (lf 1022431474018287628) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013723795) (lf 3391859) (lf 6125039689778361270292) (lf 12013723795)) (node (lf 1071953480082833550) (lf 1144026463994478620) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 114912858300615) (lf 8855364999165921312826) (lf 114912858300615) (lf 114912858300615)) (node (lf 679987) (lf 846761398985261082) (lf 679987) (lf 679987))) (node (node (lf 85232590957989897477251082) (lf 1144001175831429150) (lf 7674692293861860409366) (lf 85232590957989897477251082)) (node (lf 9002857884217955877012) (lf 7527109338470707314718) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973385241) (lf 113256409235534) (lf 5973385241) (lf 5973385241)) (node (lf 9187586568371679461560) (lf 124806918291512) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1630343) (lf 3277089) (lf 7674539165976971395084) (lf 1630343)) (node (lf 88255274378863047984037892) (lf 119855693643860) (lf 8560118002699601379364) (lf 88255274378863047984037892)) (node (lf 1548473) (lf 1144008871808499756) (lf 1548473) (lf 1548473)) (node (lf 62129454243881) (lf 1144052852273938518) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 43433863553039) (lf 3244369) (lf 6493947546356924235790) (lf 43433863553039)) (node (lf 33538393350157) (lf 810742494416699420) (lf 33538393350157) (lf 33538393350157)) (node (lf 15638077641) (lf 9150666020136072118318) (lf 15638077641) (lf 15638077641)) (node (lf 7584211047) (lf 124804099719182) (lf 7584211047) (lf 7584211047))) (node (node (lf 810731505810817156) (lf 3416479) (lf 6789194534027151147028) (lf 810731505810817156)) (node (lf 11879702697) (lf 139646433132572) (lf 11879702697) (lf 11879702697)) (node (lf 5436465169) (lf 9150566947541339553850) (lf 5436465169) (lf 5436465169)) (node (lf 1728691) (lf 846764697520144416) (lf 1728691) (lf 1728691))) (node (node (lf 33537319477275) (lf 810743599364210734) (lf 990883187821690906) (lf 33537319477275)) (node (lf 66524279119897) (lf 8486430102297896402974) (lf 66524279119897) (lf 66524279119897)) (node (lf 1126020867820241050) (lf 9371927887421373104206) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 16980484285) (lf 138003474776124) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1646727) (lf 3522861) (lf 990882087370522636) (lf 1646727)) (node (lf 11342766243) (lf 136348368306262) (lf 990893084902883376) (lf 11342766243)) (node (lf 14161633475) (lf 9150620983040286703660) (lf 14161633475) (lf 14161633475)) (node (lf 1117024664621465800) (lf 1144040757645852772) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1187857) (lf 3440993) (lf 6936723447322287325198) (lf 1187857)) (node (lf 103915460010125) (lf 1035923578652311580) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 8855364995867386429492) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 81370504740884) (lf 16040911023) (lf 16040911023))) (node (node (lf 1677910037) (lf 95666571690012) (lf 972858889278570516) (lf 1677910037)) (node (lf 12550840499) (lf 138546787418140) (lf 12550840499) (lf 12550840499)) (node (lf 1080978823360086160) (lf 927853680135880780) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2023543) (lf 1022420480512458788) (lf 2023543) (lf 2023543))) (node (node (lf 2214846491) (lf 98964972666932) (lf 6936714450018637217824) (lf 2214846491)) (node (lf 16711622809) (lf 1134993975838162974) (lf 16711622809) (lf 16711622809)) (node (lf 1040463) (lf 119852807929940) (lf 1040463) (lf 1040463)) (node (lf 3162371) (lf 124809335308356) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 6124958620587021942796) (lf 1335429)) (node (lf 87421577519247) (lf 102263507681338) (lf 7969840204539308245024) (lf 87421577519247)) (node (lf 68723570860085) (lf 783720898799976492) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892579) (lf 1135033558256894036) (lf 1892579) (lf 1892579))) (node (node (lf 9597722763) (lf 3506491) (lf 990899679556829196) (lf 9597722763)) (node (lf 12416524455) (lf 139646433263621) (lf 972880879511126076) (lf 12416524455)) (node (lf 98531217821735768226848774) (lf 9371864819434403758126) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2056431) (lf 1022399588180606988) (lf 2056431) (lf 2056431))) (node (node (lf 14027202705) (lf 3391851) (lf 675621312126959636) (lf 14027202705)) (node (lf 91277957943850287122137102) (lf 102260353220636) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854109071898132676) (lf 8855473082258443518004) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789224625) (lf 1022431474689376278) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7969822190145161576596) (lf 139647037456412) (lf 7969714098252183502870) (lf 7969822190145161576596)) (node (lf 103915996995749) (lf 783713202218582046) (lf 103915996995749) (lf 103915996995749)) (node (lf 48934106587207) (lf 1080976068271964236) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130793) (lf 96763667529776) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 565253) (lf 3277079) (lf 7674512144379207122956) (lf 565253)) (node (lf 1335331) (lf 113258623828046) (lf 8560262115688654241824) (lf 1335331)) (node (lf 16980091061) (lf 918828888695078956) (lf 16980091061) (lf 16980091061)) (node (lf 128108608413863) (lf 136347495727190) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81000833945388945089052676) (lf 3211591) (lf 5682272792713718054926) (lf 81000833945388945089052676)) (node (lf 11611234467) (lf 1144050653720461432) (lf 990910679236673616) (lf 11611234467)) (node (lf 7047028805) (lf 1116988373153267758) (lf 7047028805) (lf 7047028805)) (node (lf 7315693613) (lf 138003474382860) (lf 7315693613) (lf 7315693613))) (node (node (lf 7748434236364146507923) (lf 3539315) (lf 720657308400746516) (lf 7748434236364146507923)) (node (lf 62125695688749) (lf 113256409186332) (lf 62125695688749) (lf 62125695688749)) (node (lf 131405666967695) (lf 102260353433658) (lf 131405666967695) (lf 131405666967695)) (node (lf 2007267) (lf 1022424877887946778) (lf 2007267) (lf 2007267))) (node (node (lf 120407194820747) (lf 837764097616855084) (lf 120956345892886) (lf 120407194820747)) (node (lf 12416508055) (lf 9371783745845017919518) (lf 12416508055) (lf 12416508055)) (node (lf 103972048106303450790821912) (lf 1135020364117213262) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1007675) (lf 124809335210040) (lf 1007675) (lf 1007675)))) (node (node (node (lf 598023) (lf 3260709) (lf 6125039685380314759180) (lf 598023)) (node (lf 99517413531813) (lf 136347495596039) (lf 990895283120865316) (lf 99517413531813)) (node (lf 12416589985) (lf 1080958476085805100) (lf 12416589985) (lf 12416589985)) (node (lf 62129454227529) (lf 1144034160576069722) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 96217938927759) (lf 3473749) (lf 6125039686479826386958) (lf 96217938927759)) (node (lf 90673421238059478307651596) (lf 981879282806915100) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107537483) (lf 9372080992216517935150) (lf 6107537483) (lf 6107537483)) (node (lf 8523735143) (lf 1022431474152505358) (lf 8523735143) (lf 8523735143))) (node (node (lf 98966248267908) (lf 3539325) (lf 990888684977258516) (lf 98966248267908)) (node (lf 132503030833321) (lf 131948912230428) (lf 132503030833321) (lf 132503030833321)) (node (lf 101553901283135817486237712) (lf 1080966172667314234) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121131109) (lf 1022424878290599968) (lf 8121131109) (lf 8121131109))) (node (node (lf 18143888187405) (lf 95666437783598) (lf 7674692296060883664922) (lf 18143888187405)) (node (lf 1405189058262794264) (lf 9371873817837565493278) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 139103053766861) (lf 1135020364117344334) (lf 139103053766861) (lf 139103053766861)) (node (lf 8523800639) (lf 114355853721662) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 1646725) (lf 3260721) (lf 7674638245168773726220) (lf 1646725)) (node (lf 15503515811) (lf 138546787303431) (lf 7969840213335401267248) (lf 15503515811)) (node (lf 46734412161093) (lf 9372062976718496792620) (lf 46734412161093) (lf 46734412161093)) (node (lf 9150666052579047833768) (lf 1144050653250650212) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5435957263) (lf 3539297) (lf 792711603903922190) (lf 5435957263)) (node (lf 8707655931444491223180) (lf 1144009971319816220) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124497688531386436) (lf 98961818550324) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9372026984762097385646) (lf 1022431474555158548) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 2214797333) (lf 102263507337244) (lf 7674737328758622568468) (lf 2214797333)) (node (lf 1466531) (lf 1135033558256893980) (lf 1466531) (lf 1466531)) (node (lf 6107603027) (lf 112156897607756) (lf 6107603027) (lf 6107603027)) (node (lf 8523800679) (lf 936838889090973732) (lf 8523800679) (lf 8523800679))) (node (node (lf 34636831121423) (lf 98964972798004) (lf 6494001599448057430048) (lf 34636831121423)) (node (lf 34638576115739) (lf 9298140884738121613342) (lf 34638576115739) (lf 34638576115739)) (node (lf 8523571287) (lf 136347495612500) (lf 8523571287) (lf 8523571287)) (node (lf 3293443) (lf 124809335324742) (lf 3293443) (lf 3293443)))))))
set_option maxRecDepth 524288 in
private def p37668 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ee43e6535786c60b0417f4875926221d28e0c1d91e5544e68e0913903b241823e7c7b90f9d4b6615b92d8a54709ac19d831aa5371f344b0d35712c145ee8bd92a291ab24c446a517b8c4a4a6a84dd17b2136077c9165051912e418c0ec91c2912f074c0ef90509013202444b4907872e221e4838931110d506e020804506aa0af417f5419920a2524439540b8ee2502aa0bd0e3072242aaa05c043008a0dd4a05541584a63dda20bc323082d4ff603793fd018505260a4934ea8270fac1e554118dd61912a07c37d079550364988906a8170fac1da4fe388923f8aa04c6df0c65203e4a0880f00dd235e46b806ea80f1d9435d8617076a0ecc12784190c561f34a02c90512922562a01c18f011920e64a78838926f255c49b8738905f25444175401985e4ffe20f8c38a7fb4fa440653fb830a4d3a9fcc88111e220aa9fbc12302c94fce3e193f327eb17a42f585ed1b9d4fce3e287c327e34fc471c85f11bad4fc62f985f71b852066447887c836f06dc40c53ef89664d3a9f6c05300aa0f4a9f5c76d1273252449c87389047253c41153e992a220629f3c19b023602329f2c05300aa0f3a9f1c423083e26ea9f0c11d01194f7e2f68e2e91b323642cc53dd80de095c42d880c91af203c4a088d6a7b7014419c485d928221729eccaa1154a02329ebc113011907360ce808c8397073401481caa7ab0d9c1b2808ca7a70d549e8c6f106694f3e1e983cb026a063c0b953c38f8a17642eb86a127854f369df85db0d5e16242c382c3057e00d2471c94911c54f2e08f808c900b1efc0d58804914322bc45053c986a60cc29e3c3530669244e498891292c3258444b87e38f761f8c3988400a78b4bfc4a953c38e921f929b1c61926c54f0608880eea77f1a943a985daa77b0b1c9bc53bb892e18ca96fc7c7086e4b7a97dc6c501764bea9b0c37d26c14ee62b18546a76f134c04652cf8f8e4b2420a92cf07060e149c64845929e21129dac8571023204403752c98f8e1ab416582cd25914ece42a888f9282223a449c8f111254ec631f867ca75f05bc046492392461a4a9d6c6cb09de4e629d5c6f106614e263e3875707060e149c485dc92ab161c01a4803900625529d4c5530e11202640489530f994e9e16386aea74b03ac2a448e792c6239a97cc7c7038a13d497c87c7059a071420a48fb810a022411e4807900e23ea96bc7c725ad4d36037934d07c14b4e09a81c88b8b1f1c96945c18b8202242e253a38f8e105a9d0c7c703824b1a9cfc6a3273b1f1c33c539b8f8e1f929ccc6ef0d5d4e5e27884ed00694e563dd877f0dbe1f8a31dc6190c754e4e2729328a723187c3118282923b202448e8692a71f1a4c4a98963123923a64ab88e8a71b13d49c4538b815e070c9c4c4f300694e1e16092e0a70b13ac2738034a70700c40e45381815e11dc09e8034a6ff02cc17f537d8c9618d29bdc6210c4600d29bcc7c706fa105a9bbc95b11a324c446853758e0e4dce4aa895712554dc69688928a6531b44994536f8db24db63dd87e2a6d703ac9b4c2c706694d9e9ab896092232524488536585660cfc18d491f923e1a4a9b1c4970c754d86351869f081d4d7e1b182fca6bb1ad43e5c7b90f954d6e2a78704a6b3239c9abc96312a521e64988878a6ab03d40798029010205ca9a9c12d02b54d463c383eb0f6d4d3e1ef806f269b2244408c92710214d2e1c0875902720f329a4c46d09514d1e02a863d064e0a0a1dcc0450536090c13243af875e1d0c1dc40cb80820bcc0655345905e06de4a88852836b06dc00781b4a687040411b4131826604c43ac534186ee103a99fc6f101a6032c36480a505921aba99ec3750799055e02183750702055a99dc0430ee2057a962c78d258948ee91d923f098648da91dc4c5098248ea99cc4b7098248ca99bc043032a023299ac61f0c821aba999c24304c511ce02b847309ca129a998c055057a0afc141532fa44a12e4916532d853a0a6c17e532b898e132428f53298f8e0b0435753278dea139435751f185120a3c8f8532580aa0a7c0465323825e055a990c29507b14c7e097819502ad4c7615e86d1263713a435753198e3615e298bc057099a023298ac04126214c4e17b930aa62304bc1d38156a61f4c2c06686d105f94c3626b87b10e3619fa985c0410195216e4a8885a8003004400082550d7e096245ec94f1179201620387370b9d0fde129842710090fd61fa83f701194c2626b808ca60f070497b52e5825a0572467c7c525c92016241876b0176185c3168905100a21cc46792db0d221412982c0810b854c0e37e854ca60306ec0df8034a5ff258c44b52cba5963a1a97ec23902de08a22bac21f07a515be2b780850ae94bee2a884dd0a054be63ab85dca58f4b1c2ee52f78f8e0b0421a8412a5b71b1496d52d58c2e1db435f92d4a5eb0ddc1db52f391ce15fc241880911b21652978c7c509d2176a977c7c10d9a13a43ed87410bb54bb6213825325d7052c8a452e987e60eca973c37d0eb14b9627785d4a5c71da436184290f994b863e392df86fa103a96ec9651133255c44c52db81760b8296cc36d08014b5e1be82c7081d4b56129862ca5a70df4208491f92ae247a968c96312c14b3e2ed875708294b3605d81e8a59717cc72252c98bb64b1e2c3858900694b1630f86f70502191a33cc78b0fc919de33b808b0cf1) (ReplayFast.packedGroup 6 0x192432254c3858e5232a60c42b297f1da43e754bd914a20c40a654bb902a254a9dad3b5046d52e604580870b9552de3ae942ca5d31dc49744d698d5a0c02693c1150a4533a66748d27083a35a2674c42b084a33a2a5ac083010e08f2a59c085091952c6403894ca95f0f6440c8350a95b02042bc54ab86ee0ecaa54c2f90d5d521e2159486a94f20bc40554a58102172aa51c6fd0d5d52862be8594a93f115c3db549d8582103aa4dc2b5080d235e46e8905127216641c487988abf235c2af549992ca200c3e554978d761d943e55495815203d2a49c2c129195246051930aa91f097417e548d88664d02a45d40d0c51522632484950c85521e0a581e6a90b4d9c3e65483848e0982a40c14b0856166c3e6947f91c22572a3ec46d094d51ee3e693c5080551e60d19422a8ef22cc2435475826a05caa39c42b0f9951c63b3942ca8df1214456806ea8db24fca35c79528d323f44a15467814e03b2a32c8031289518e156867aa8c31d7c3268796a8bf2204406545d832a056aa2dc2c7081d516605380f4a8af2034440834ea8ab19349abc6bd26ad514e36187cca8a31fe4412544f8ee20ecaa26c8391001512e05380eea89304d40e3435986b20d5c046544786da1022966c22f25995116314943d8b2a2384484542d8d821f2aa11c2b7084a1f34a09d3c50809502608980f2a80f047411e53fd871216629fbc295269d4f3e155867aa79b0d841ae808ca7771d842da8794a6cb20344408350a6af120c31453558b661e5299fc11101e515163508544a62311b4255530f8b621e5296cc03927f94b1e3dc940692c71f149e6495780a251124a8c3812859201626f8804929f4fb49e7494980824cfa4a3c7c5258d2506020930e927f1e0c9dd493d8c3250f220bc7c7082d225e0f0889692771efc96c493580964fda498c619281124be3659422924f1b2c9ab492586fa504a491c6dd26c9245e0299354921b065498846398c3218e231bc6190c6d10163df84048c53185c314414d80760532319c6190c65095e01e825684b300f412c4255807a0952243c03f090d121601f8484891300fc24440c18072030205ec039017902fe01c80be818700e406141678096059a0b2c04b02c905ae025816a82d3012c0b441638096058a0a8c03b02a1036602480d881b7012406d40dd80920372137c04d04dd09c6026827084db01341364275809a09d20a9c03b02a5096e01e825a84e70134139414f8076053a24dc04f09351276027849c8933013c24c44a1809e128224fc04f093d18d630c863490e3255c438484992ae2122466c9571199236e4ab88da9207255c481481592c6205247ec96312191ff649387fc916f249c45b4869924e21a242fc92710bd2076493881c9187249c48b487f924e21fa414c9271051230649388c28ff725043fd48b5928222d2433c94110cd20f64a0883c9063250441848af92822302444c8af111121de4578876909f22bc42748e191fa2382469c8fd11a5213647e884c924324c4491491b926224ba482c949128d22164a4888491bb252446e48bb92922412456c8ad11752466456891a918f22b446348f191e22462440c8f1110121ae478886a90c323c443047f992a21fe2459c9511165228e4a888a286e7253c1b947f7929e1fda454c94f1151218e4a788628e7324fc39c48c9927a1ce2441c93b0e71205649a87388d272494349481392421a4a271c8c909c50dce441837280df2054037480d902601ba405c80d00dd2006405806e8033200400c47fd8ffa00623ffc7ff00311fee3fd80188ff31fe400c537d8dae18649be44018f7e1002204c7bf0811100e3df8402880f1efc20347d18f721f422e7c7bd0b9d18ae30b862a8c5b185c31643f78d8a0fda9e0c0512781504630f9410a85f158ca1753d3857a4f4a9a3c29d268d032e08b80caa6a7010c9a9534980ae4d229b5c6fd26d54d063e39340a6670a6c999531f80864c7a991c04326454c560ca9314a61b0ab4986428380aa0a0a255c057095512be02b84ae8953015c25444a780ae129a256c05709591f963e187e48cf31f0c33c4263808a098a2ecc7c50bb1175e3e285d68bbb1f142ee45d58f8a17522edc7c50bb54bbe2ef92ee81a3010406840cd80820332126c623049911e6310847882bb010c0ae415980860562078c05101e103d602880f48c8f187c32352e580864b920b9c05302e503ce02880f281db014407640ef80a203ba067c041019d034e02080d282b7010c0ad415f8086057a322c61f0c89190e30f864284c301141304269808a09a2132c04504c9099e0228266891b011c2464491808e1242247c047091d124e0238492881f1f1c20744118f8e1042209c7c7082510563e38414a5c71ee497147db8f821f6aa1dc0512875506e365941aa77f1f149df539180aa4e423fbc7f70031511607680a9288702ac357544180de0534417880ca87f12ac31084750eb150f636f8634a877044c29c80ab01dd50e635f825305b550de3bf87811c9150d62fb85f31b9950ce84c917903be48aaa18c1d303be416aa17c6ef09ca1522a16d3ed005e04d414183d2a857008c01281c887df1e1c1f7816f079920263dc8808a8530adca1054278f0e504aa10c4492841509602080450832508c9f189f1085226faa11c36306095086373929b8f724a6aa0fc181269d50763b286bb0f9b)) (q (ReplayFast.packedGroup 6 0x58beb09878b15fd58b63be85b32c571f2cb14d4650f29587e37c85eb15d92bbeb098aff15de1ddcb148afb0ef6587ab14d6130fd22bfab13d5f90e0958663f38afc95df584c57f8aef2c314e6eb09939b15fd2bbe5788aef15da13bc2ee81c10bea2b22577caf10b66584c57f8aef28da2bdcb12c7892b5551b636d86190ca651b2b11c6f90cf123f647e8952ac43256c48d8704ac3f56ac57b561d95da1be49cd561b8df21f92b0cc7e915f54e262ee84f52711585e3c392e6ac2b19743ca56138be62bc2b08c0a10825583e0e08410a64f187c99352e78f8e4b9ab06c2c1086a4b82b05c43d076158260e09562ac0f0a0c1e55605abc618aab01c81b017958060e085c4abff578c3ca55fd8f2a51a4319458f910a241449c83990b1e1e62afdc7972bf3241449655f7827a162aa95d52b26d957d631484ff2be7234c484438987122052af8c2a704d157ae3e1878b2b152bbe57795eaabdf1b6435b85590e092bbe57787ef15f957b615a840095df1d9c57755eb95f61d8457753718f1a1d62647c6d90ef219749b8936c983f1ad460f87d10f9610943b38c8eabbf577c4b44c1f8d6a307c20c87d0abd30ddc97a83b1032a056260fc6b50fa21f2c2168767270e307a481c9031255555eaab8966abcf197431595e30f2d579632e8628abc7240c4a2548ba916252a499c877126557863258628abbf246c38355dd8e921edaaedc78707ca4cf2aecc769083e1f329b8d3710e09575e3b387ca8f5715bc2bc81130a991e8e3d587a30eb1575609895bcaba703ec0f98236aba30e4412a55cf8f1a0dfc13f83caab9b04e409b8758ab97027c086930b019a55a4076959f89ca1bf4acf55c98dee0cc2ae3c02b021e087413e80ecab8b06440b9415182460542294c6950d42148a290c5290d321482ae1c51d0a1a1abaae0c14d07b256fe4498834ab7b064c0ac55bb865a567aadcc63104dd56de41c886302c609b40f7830701d956d601c8105100156ce0ef814eab6304940e9814eab5f0e9c0ad55ad8f6a136433e454b918e210a2a2c5450a9556ae37987e486972034440834aab531214410c8ad1041569e08f8578ab4b14542bc55a382c6004c1365571813255c4a9f55a1ab4216d42d98c4eab4331542d78c60ab3f1b44a6d53dd807a195432593dca6eb1ad49ba559d8972203aacdc3752ab956663c686f705021912acbc6990d5a0bf2acac6cf2af71dcc3ed450b8a16145c35743d1852200f4025817b10210f261e8874b07914cbe0c181230b4a059a912c4b1244a48b499784c3097e55ec913559384264662ac8c13b0eb1563e37a878d0c895636091814eab170dd43ac4247848e0992ac4c7a30b8d561e3fd881b0181207e035806700da09544308835103e55f60a6800f0179239603580670022004c472556b825e0562912d225245255ac25887af0b95239605e88e5029d55d609281d9029d55c6aba80c0a44b12f491184b7244a11b42609227096255c2ab9c0a1019955aeab59229097a488c25b922508da12c4246956b245212f491184c12ae555ae258956b2afa489c25a84bb244a488c98884a5091d561612c958384e2218c42c557f90c220d2abed57f2af9560641c8166aaff1ebc2e0557d896248b499784bf2af7488c2369570aaef024406d80bf2aeb4fa4412556b896255d49139577244612fc259922d244a12b4040956b0aed55e60408570aaef55d49138081096215c4aba9572aa230534a888164aae355c42465575896212d425d922528fa488aab9d2272ae3143c915556f870200d2ab6c71b0aed54eea9d8826aad719b42e0427390d609caab4c09f021a03ba3f1d2d125fe1f8a1e7c7550e8e0f3aab3d36d2acb4b74200556389de1772ab0c2a304c94dd69ba87caaabf0a94131555d8f0e0f2aaadc1f902f254fc0948827107a05929dbc047276d5566408806f107e231c0b380150931555e4828796aaab16bc70a55538bda32daaa8c76b0eda1d7c682554f8b5e5536952860f243d552e341936caa931e64aa3c81512855516a028628aa8704a40b1554181fa03ec904553f8132036aa9ec10901fe4382a9dc83d02c554e63c68646aa6f1b9c15b929aaa6b0904138553390c22032335c80d11e219aa790c5a31e4154c62c2857d1c1d54be906928b0c224a1aa96d52d1a561dbc715552d8ec21d8c68354818ed25202988c4c7262154ae4828966aa53090412a552785de098aa92cf0b07263e2a9efd3df1c85548e36187d0aa43065c0af551f8582104aa8ec19b0b86021411e551b8b5e052ca8cc57d0b31545e08a80d2aa2b1bd413f8646aa270534a88c82f1075543e23c8034aa1b02840e4550b910a0e62a84c5511b21541e1be83ccaa0b10dc2e255038eba1f3aa80c75b0f9d53fe21694fd8ece514aa6ac6bd29a9239640e88328a0b137c28245bf902223942df54fb8b6616bc71154f985020f4aa7bc6c10fa153d64a8828300560722a27c3e5289d53ce0a581eaa9e302040ac54ef82962e1aa76c2530eda18aaa75c41f1275513e1ba944ea9d310d4a4e54e78ece1f3aa72c77b1271538e1bf8282a9c30dd41f283b0a9bf0af418054dd857a0cd2a6dc2bd0d5d536623183cca9af1aec3618c6ca9ab120c31654d388161d62a68d3970d5d533e43e888f07c153362128b86a997027c01a54c98df61f92a63c6c30f9551ce3b49472a98b) (q (ReplayFast.packedGroup 6 0x1c84a5ec6111f7528063aa873f05a20bbc050966507624dec09096cd140252f47e08f73072654caa5ec17f1dea52f421856cd8eaa1cfc1d88fdb1f6a3bd4a99425bad6a0b44b668fdb1f6a0a640c296f505de0284ab996651eee4dec28d85152dba3bd409a8fc71f9a3c6431281090096096ab7ad56b2db54d363c9804926995b36b5a81e1140255acb6656d5807e1e4c02480fb269928063aa873f05a20bbcab9966507623bb428d85152dba3c2c7788eff1df60a441c68625030a0424500825aad6b1a9c3aa86230e7e0c0417e96652de922962588089010a5bac9a996d30d9e1cfc22087db0d4e0b4445296e52e0e0614b8583012d6a5c3c0eb8f4d1e663cfc14c8107007e5b5428a96ef1e865c44786570f830a12c4042807f00ee3f6c7ce8fc70532041c01f970f019a4dec28a812d1f9a3c64b88c70300964d92b87c0892e1b00a40ac56ed90221e4cb76570b88824d4c45296e501125bacb6986cf0e7e1f6c3aa97091e72075475782ef0762057ab84d7072dca1d54310873f03c6075c7508f4d05de5b7c1d88f2f1e7e54841c686251e8e1e4c68d57079f6a075c79a48a581165bacb6988a52dfe5c1622096eb26a65b4c16887c92dfa1d5435384150c463f6c7a6970504ca3e2c1c68b0107fa3fb2b82cfdb0eaa188c39f8387076210c4a9388a71d822074b81c1012e03024c05e48a58d4e110404596eb26a65b4c367862305a21f2417e8265070e5bfc0c287f12cfe3f6c7d88431114a223c99056ff9f825bf63f8967eadd7187cb7556fbadf60a547ce81d71e655bee0c296fd03ae3e74b7d8fc6adfb06147998f3f2df700fcb4d53538b824d4aab0c6232ac15be60cb85caadef05641d953538c424d4c24886210d9e1cfc22087db26a6123c04596d30e8e1a9c3aa86230a360c0c13296adad5a0ecab7ac3b304c95ad635386212dbe0c029a9d35308ca1d5435384410d9e0bf4b69873f2d6a0ecc1dc96f38eaa1d1c1e556b5ada65ac63a387552d5b5bbc1e653538c3e11043f886772da63d547b28f5f1eda00fc25e87932d5a0114b5a968d1dd64d4c1c396b12de30bbc23356ef831604b40ac56b18c3e19dc7aa8f591eda3a8c0c482990f2659fc0ee8f2b025e0564039818b26f63c3c053804b1d9203e49a64d258c3e1e4cb584d219a4a348277ad6ef1dea0e3477656ef871e0e447bb56ed91220f72b56cf591eaa1d5439f8f4f07620e34b5656eb8fe219dab74cfcd0c223f42b51c515019954ce30f96a31625096ea99825aadcf130c25f8ff0adcb5b940f081d71dd15b9677a81d31e715b8e08081091d6d5b86407880b103655f6417957cadbf146c24856dd807600fc77d56dbad9a3abc0ef8ef4ad9b0784b6656d9804601c406656d7874e59aab6ad6a502b15b4e36786a70882118417e96d187c659aab67c09f01e15b360f18e9cad975b14b6686111fa25b2c80b434b8e060d2ab66cfcd20163bfcb65c1e12cfd5b26b638f650c163d8ab63c60f0c1a400ab62cf030c223bfab61cf5f03a63cfaa31c71f28c55b06490889d080d5afe80387031f59323e3598c8eacff187cb3f56bd82f205fc79192e51e055aee10c83ccad73064c0af56b783ce227e426889ead6b187c7118e1d9c2a192c70e4d7f9b0a36043268d7ead3304bc0ae567facfe5a64b59c6530cba2dc2b58cd211a3634963258d24ad5f4c8c0399664ad5b189468d56ab90a220e40b153538c460ee4132808726a60f3ab35c6232cd55aa67df879320215a9e7dd8fb909fa3aaab52c02901995a8e587864d16195a863128f5ead3f05e40b2569d916e20fab4dc10726c95a6630f8b7b96f619345b9569781c21522b4acf692d27401c3089010ad23188cb47c2a704c9511635e848328895a367af85931ec925f6310848e86970c3c1a5497992f225f4046568b92ea25dc04656898a1e133c246568785420f2ab42c18d07994f963a3875527c959960219664ad071d1c3aa83ccad033e2c78583911f8159fe30f8b7d96ea2e0c3258b7cacfb06540af42af84f20abab3dc61f16222c3c3258b0cacf359a4583440392ca226420156778c3e01dc03a867aaceb3af40ef8f06ace73dcc3128fb8ab4b0464ad2545fa8be0d22b38c3b9066159be08c8570acdb06fc0dd937aacd70a9413256699eaa3d3c1c88eeaaccf0a741415665825e02849bd56638c3e0224043867aacc3135c38f965f823e15dab2ec6d90ef24db2b2dc5f31a8d4ec626693b0acb320344499320acaf1a5434d8334912b19a448c889507bd595621985c4aca7064426585c6a7630a849d8565188da123ab27c4ef0a9159361218260ac97045c985526f862e49bab24c37d0f1a0f32b23c26507720a9c322564587060b2c20756438326056ab20c6d1060558fe0cb9322abcb1d7caf24d27823a349a245c6c90ad6122c291563d8e42119ab1dc10f28cd2bce029805104552bbe4bb897515de2be4578963515fe17fc3038af3159258e60e093892c71255635682cb12aa1752b1cc1c12c6e4e8a9c4c757271158de35682cb059a251ab1ac6ed273958ce27485d4ac630a94134562faad60ecab0fc02f04c94e6e3c383cc927f186449f4aef95de4e6c5798af10e921d5cb098aff0fca1a8c37c93a315da07043028ac8ac3b06340b9539ba736584cb0f8afea7372bbc3a4939a95df2bc45778af32c262bfcb1785fd2c39) (ReplayFast.packedGroup 6 0x5db4bedc50f23755f662369688afaf044c2b857d58dde1394be9c6c90d5d5f464a381c3006913fe36084df09fd4f860c693e0af9f1b24272942f2f9b0c8cbe5c11112ad5f2626e84feac174dcc384553f86ea582aa9dc4c909510cdea9f81292a750cbe19b86a3065d329637c86fb0de63292be3c6190dae2472be2c4e90d9a17543a087daaf871d0c3ed57c18f8a145c05093bf2e715efe2c485d4af4f0df4bd355e18d665782bdec6210112123abddc10f28955ee63a483ccaf6f0f8c99e57b58e860f32bd9c4650e455ec61be845d28b55ebe08a97ad81424c2abd5c7830b6251b2bd4c7dd0fe95e9e1f583ccaf4b1ad4aec40b1818e0b0c05857a388c61edaba9c4bb08d214b4ba9558d82ee5632bd0c511019d09ce13988c4af3f5d740b1579d810e170abcdc4a72e7a12aaac8c13d2b2102fe04880f9017d5e6641f8166af2f090413657958a160332bc9c03f0976204200ec025003a065c26a808c8f5b132c04647a58f4a1eb4098578989925e22ac0d58110595e4628880ccaf1f1c042b756a382325a8abc6c7a90f425732bc5c39107c15e2629e84a6ab670e44b8743058336172a17dc2fb0d360c1223fc09103be019c9f4882f017e11fcad9578782ce5a762a5849ca65f164c234932f2d3a1222bc2c19b2e514dc6017828307024dc2bc1c21b2b955e06014930aaeff1334255577d8f66171abbdc1152ef3146c0665777833a1ed4bbac4d90b8d5dce08a80cca68b05349a28236aee30454985576f8e760f0c1d9576d88da131c246576b8a2215c2bb4c4d10b855d9e08284fd017d5d9604980beaec712d424c5761855a0232bafc16307be5d764498840aeb70864a3a5759812203e406d5757ab9a05ca9d9c23727660f7abaac09f021a0332ba9c5a909315d461539316936726dc4d9808cae9f02844a05709825e5c22acec04f2b395d3600e802501195d2e00d802301195d260988158aafb4fa4abe4153ab7e054aba3c081010a172aba2c04b03e24ed2237c46f09195d0e49b890f0c755d063c284aaa8df013c234946ea633135c98c573f855a19f2b9ec6f50c895cee98887850b8156c60bf95b0ae73028c05286aeae6f134c2475735862e0362b26c29b2c995cce016848caa7f0814a9f425b8076096a5bbc21d2b952c8e5918b0d083e2ddab98c4690c62126ab97c09109fa0302b96c19128e95cae086930aae53010408a808cae4f0b94b92c5390a7e1abab91c4d50af15c8625984690932121445988beab2b110caca432386460ca4357571f8b4a0592b8ec12507220532b8dc2d501815c6614583d8ae2f0134b8ac80d2e27224c1ec571190d609c2b87c29107b15c2e01680f0ae13065c0ac5305810a4c12b83c283005603b2b82c28704820962002c8c11022001424c56ff8d92149a984c11f261140c601f84bd10212b2e04c80d8912f225c81881d720752b2656a8acb08922b2240ec81d03c6075c75056fd8d4e188cb6680cd0106045c13282fcadf73adc3088eb89fc33f9c3088fe0adeb183480b56e7814e4deaaadc0fb2ab55b767a386111e855b3635396ccadab18347f34ef59dea3dcc7da83931de15b4e07d8ede833f1fbc0cf56cd8606558418056ab87ca59aaae9c8bd093555563298e10a6a713f408280c2a69b0e3c0c0814c9e7305dc09181629b4b1d1c3aa821d07a534663258da49a2f187c68b8d1b0ca6346278cd6e71ff212ec8054a0180260952453c3932a5110c638e867684b72044419814e833f110416887c92da64d4cb75825b033e280479c8f192dfe06149a696fd1f623d3414a81072aaa3ca4b558431114e228c43f88530692574c11b83071dce07bcb65c10d013e03b2b55c387071e58be9728f0aaaab061409481f12a675aac11b534dadfa3f6a78cc6cf0882188439f87db091e0b44b7297072dde54cc0eb8fdb1f8e3c649a684bf0096569438096faaa673d3479f8f0d1e6612fc02596fb0e021c0cad28f42a69b3f6c7ce8f191f9a5b9c381804b2df53ce650087550882067c31086cf0e7e1f6c12d848f2dd64d4cb6982ef07623ce4b7297072e1254847ed8f771f8e3f4431287932aaa38fa79cd6d3033e5bacb7f835d2e0928060cf825b2dd64d4cb6986cf0e7e11043ed86a70eaa0c0c18082a32ac20ecc50097052df254ca500d709103b3ce40ea8eae833f110435386cf033e207418182a3060120763678441033e021c04180750e7e1f6c12d96eb26a61a74ab996650a2a172c40e82a30e465b2a40ec08700ea1a9c45293cd05f9067e367873f08821f6c12d9353045a5b4c0cf807100e62074ab985150b965b2240ec073004a1b3c39f84410d4e1d5431183032dee09920cfc6cf0e7e1104b6986a70eaa188cb5a819f0102045cb17419f8d9e1104b69825b26a608b435388a5011a2074050966526f604d42e0819e903b05d436784412da65ad4310873f04b6123cb7593530d4e22943aa862305a20c0c1328387076604bc0cb937b011e029c40e8a012d9a3f6c7e38eaf1fa23b542628299007e04049a656cd83c63b047598eb91d36131414c96d494033ed40f18eaa903b20747ed967f0e425ba2452c04500820c0a12dd6eb26a65b4c367873f08821f6c35387550c461f2403b807f010a022404584b1114a5ad412d8a012c5f0c0cb178264903b1f2421888a7103a5bf47608101017954ce7e08fbd2cfe)))) (q (q (ReplayFast.packedGroup 6 0x1e1c3b883e50f6d63563128486b1a705cc1e655dd8e825772c68c1d920d5633e0a58a08b19b07049bc58cb8e861d2c3db58c989ba24822c6c7950b1a5792c63c6492b31631602a80570c8d630e35682fe90d309b4434883eac6f1b5cb1b58c189be140ac5fc1c1273d62f61218282b1771b5c329877b0c69544ea898162b17300ec01f859ab16f194c3bd8796a73f0df49cf58918c326242098c13102b91ffe43587feb0470dfcc1158b589de1762c59c5532f9162c627793a4a9c31dc4a7058af927e3a329d7c227044a037c9d758ad856a0b7ac55c8e1119162a699983aeb14f1b8448e530f8ec24c3ac2ac76130a960ee3b0983ab14b1bf427786aeb147120caf258a185020f2ac17d599305e4b12c4fc4fd2301627637e8542a61f1df4987493392661c22c4dc6b30cba1c12481c9030e0962660e991dab12f06ac6005895adde0892c49c1d90b3562463c18938a98b21e448d831b0e0e09aca62588f84d60f541e548139176204ac1dc6190ef660eac0ac379302962362d885988b1f1d842c7588ba1e2084c8d15815857e6052c44c6990d5a0c0ac43c04500820beac42c6fb0cf1620e0d181ad16d913e627c8708b10300b401881c6b0ff080487f587d88e2134c246587b89ca149298dc6c926350b7e05d86c505bd61e68b8909303be4882c3bc6c5124161d68cf821321d961ce8728213232d61c60f29220b0df43bc10991a0b0db07f410090c8a18f431c8ca821321c5431e0fe8201218d61ae88c8213215561a680e82132089619e0ca956a88730b041bb843908294ea636d93a8ac6f194c3835389ac6e4e2420a539d8df24e729cfd39f2745619648d8708b0c715fcc2f5861a3b6485c0ea908aabcf1accaf3585f89be173ac2ed7390199616e08b80d2b0b31b743835383805a4e0ac2bd7392c9561563be85b10f31614e906915f03a64762c28c29f0505613e37d939cb09b1a842ee584b82325eb2c24c64b1d19611e48194ecab930a04ae454f98f1a53e2c22c6531ced610e2bf85ceb0830c04baa94dc8b17014c028822888ef11dc2c554efa9de34a2c1fc33127820ce2c1ed2e10d4619e2a34c77b0dae194c31a94690f2d60ee3de857f126d60e6043829f02b20ed2bd5c7612f5560deb1b9389274560d61be93bd038a161c4a7827d006960ce36486ef09ca50bc2a1972b2ca2148a9d2c6fd274923b616393a2900b1394364942f2e561492349c4df0d26248445088ed100960c605080d0adef0ddcb7b812f25ea557c1d956f786ee57a41318087054a5bdac17c2ad099a1a02951c6eb0e464a8ca08548f857e523ac16c18f02e560ae140878d2b320f2c32483d50f2d60a61639340b04f03842a25825825a05cac11c2c504fa0932c10c6bb0eca18aa9c6c4e90bb10dee3ab837b271a1772c0fc5d70bb21624c0ec4f50069606e13f824cb033161c27985d4b02f13a4994581584ba0932c09c65d2aaf555cb2e56c18f7e5b02aefc6d90d66597432e95deafef254c34697f6b0230af436586aeb01f4b14acc980d899a129a204c7bb0dce0adc2248921113a23b420487370b9d57eeafd8706b01702ec213906eac2303440519610b01310a4159833f25c650e4ba2c87712bd5216a42936ca78b57649e294eaabdb0db420d95ecaaab1974aaa57438c325d0a9eec1792e89195e32b93dc800712dc001580785225c4a23fc17f08fd51be259946e92ab0b344aa56b58d2e5ad2002c04f0009601626485c2ab830604ae0546d8f0651b2a1fc057287d52863b394a0866f081419b570f82f25c3a9b8d39126e14cbe25b932eacb717b4b2d56fd8d2e5bf2ab8c0f92ae156b615695acaab305f4aac53e180a64f82a9fc3e32a7d5f162ef97c4ae3b0604b8e57c18a2a5f02b8dc1032e355cc625f9730ae3f05f4b8f572f81fe5cba453c287114d5af60c396bcaaef03e4abb55b9851a56e2ae8c2912ba1562626c9588a8c31deca3057e989a2171aa94c4cd2fd102c627580b089cf0a1ca94448b89ce122aaf2c6b32bc95b3634b96ccae070754b8155af832a56baacdc3e52b3524fe370893eaa2b1e34a8a55278546549aaa0c0ff2a8154f6085953ca9af1ad4a6b493d8efe24f249ac177126924c63bf8930924b1e1c492490d80862432b95c09f2e55600e0c9956aaca3131cb2856cf821a5b3ac00c4d112f951f6263947ca693131c9a45333808a4ccabffc6fd01d60ce2befc37b2fbd5ff613583caaff70d54a6f57f99142257c3e757f7a5fe1002bfac6830d12559a0e6c2a903995fce1518260afe3135c38f82ab0d015fbe260810b10015e6608c80d2aab3169409481668007013c2d29559000a000cbcc57ed8482095a410c06d00ca030c4108486afd70b241969442afd318fc25457e78a62084c06e57db8dde1c8c34c8548a37b1b2c39151b9822e5eb28d9c11128cd239635186ad0a990c168de8305236612f42e091b8903f239440f54a582321454ab951bd860a46cc25f91bd097a1ebc8dc51b783e62b2a8dac6950d460bf2182c305236a12e48de84b5236e12dc8dc84b12fb64c643d794a4afb70c148da84b52fb646dabb6c5112ed95f9608980f0af430464bd0530985564c22beec0af015a1aba182d7dd06095f8e08f82ab0e3e0da2bf0c11d0af15e4608c9790860b46dc26091b90962130c8de83050c1e465a182c7af06095f7e1bc8034afbb) (ReplayFast.packedGroup 6 0x568acfcc09101b167de17991b8b3eb1d64ac885d1039d67ce176964ca9175184326948ab3e3064c99159ef89ca158c28f59ed8e225ce2a51c2c7294567ae32499e9b042679ea029496b27f1afcc9f59218eaa6482270c7bd09c14e9e3e393a6b2671d9cc9958d5897e635298ec7c5263961c60ef9870b14b1f14c52531b8f8a4c6abf3c0ff2fcd53563b594d4b27b1dfcc9e59018d926402c77c6a731dd4d5e3b59356b0370dfcc0d54ed8d7e53b2cf2d317011a01442a248d78ec6235ab8bc03d2e2d678e324864d0c863a32cd2c353334967860418680920f1afca768253120d677e20e8421185d677626a8570b1f71e24c7d48efae564c44c8048eb91d623bc49c88a10d1e101acedc5630a85676620d8c80b3af187c37587232e720d8cb2559d58ac6674e2f88df4b3a3177cce7c6cd2af56736027804b0b55672e2bf857d1c715196a329496b3931974cdd59c789065f22ce2c5f91691670e241895b11a25f22af1c64d28aa578c9dd54658c9a5192ce0c0eb260555ee21f957aaf931544be459bf8bf23782cdec6b32bf31974b0a95f93375589e36b86532c4d66ee36d85550e0966e636b8704a8cb51949dd5627ac4e4eeaaa3c6172a8e5852a88c1232a214ea635b93a8b1371b6c2aa989ab36f16cc6fb59b58b663802cd9c5e7316966c62aa8708b35f156435b8708b35b1b643824c438d6e310acd5c6e530ed552e3e2861f0dee4c726d4c5551b51250e4a2894310064b44aa554d18dde5342c64c6c1319166a60d09562ac2b1d7cb0a59a7894a4c02a6dc7c129b5610615e984098571d7c35e862a95c7669c615841d15c5669e20d84211621669615e82fcb34703ac1a994dd8dfa5372cd0c2bd0de20d54198599f8ab2323ac2fc1ab30bd322620e8c8885e30b8c17886aeb33b1aac19a599b892a16aac51d8a30cba4c3c6cb5999884e665e159833f05bd504e21299330346504a2c6c9050ec2185c2c65995afea5212c76c4e531d9664e0a083aea9b71bf4a6d458d8b1a24e2cc8c42105bd4d9e9b394968733052c20e83988803202420055ff8ec2120caff598f8d6a1ee43b087cb2976256c4ac940d120a1632c46c76131194f1e37d93c689f302041b442dd8d6e0cfc27c82dca977185ca5d9496b31b0e140e18410acbb066411e550baa162562af6d5ed2cb9662e3a085d4b31300bc0e3598788525212cc2c2b732b116363b0865d0b1957fe32e95ff2bc9660eb4c815d070a1042cc0c7bf056a61de26e98769fcb15f42d88fe5127151563b09454b2ff194c319597dafba073ac19c563306563e63b0857d31f165ee96e965cb2f31acc19f94ed28335064a1c58e38f1a638acbbc0a12ee565d6224965c910f094ca768887073565ce226936cb1db1bbc2b198ed2ca2147ac89c6cd322565c6133996f84a6109c8a4596d8fb2403a44fc89f03d523663be88d8b2d70db43bc956788921b9c15b9566b2d35f740e344038346112c201936c91b31d842be85b1102a2362cb3c0eb0dfa4e943568334b2cb07cc9da5847867e1b7432e98470e0d658e99983c8b2c3101c97f8900b2bf0dd41f183cab16f623cc5b595da85e179acadc201220957b64b288992bd9656637484dd1239655e1ad832eb2ab03ac11459538d460c02271c7fb09c5654636582feb29f09f41e5594d8eae55bc27985dcb2972564ca4c8dd0b31552eaa587cab28f524c1be98a908661cecb2296f7082165163b085bb07ae1e62c0ed819303a1752ca1c64d127965063658300b14f1864c53593f8c9a53b2c9ec6df0c75508621182b50d865082c9dc449321962a6b06837d08660f8cbdb83cb2dde62a24a8c951026a0f9c1e65939886660f2c69c08707ce634ac9bc36d326b0adc2035659852a5962c99c4250f9d53f621194fcaff3107cbfc593186da52ecaec592f857a0d4cae4592d8d662482c95d8e112b164a622393c4b24f043c0775925853a0da2c91d4d70f95648639f9333076155be1bf956eb23f1ab427984f5114a00d2c8ec7d921490e7e1cf8758b237011402183b6b2331bb433c5825831660928d5c5e12b2943fe90391ab03f243fac8bc0d130620b349bc591581d60cbac49c4833125644e2ef87dab2231bbc2b18722b21f13a40e085df0bb16436373936cb2171e34a0858ed8ac663b4c3d590985360a0ac83c7c50de24c72c1dd39530762592c82c229044a029c07857f9aff224ea9d3c6f1274d6046378981089c3186427098a6b1d7158cc755903881a1aba402c563100961ee364856330f564062b184e50a4563fe21d9386b0cb155436d9864aa27048c0bb9512a09b079482654b1a962184ac7ed6231bb163ee3798642b1f31df4aa3930ea9b71b3c0cf94dab1ef4a943ec92beb1eb153c2a258f38b6a1d84c51865d31e65034397894b0f2963ce3b08483287a628ac46c57d31194e2ec1f827d271563c63c683caa9cb1864a72495f8c9a369a3c8c8dd0ece1ee430b9357090624e43c88594911322244af58ef8e8e0df49bc81bd27da06e49bd58eb89ca1bbc3648543285e5944c758522b1db5cac2a358eb818e032407658e9ae720342c49c95311ce618c2bf895911ba256c46898930a09639e3528758b1cb55743ab956286f70de41bd58e38dea190ac70c7670f7262462be9890b1bf1924c6b58dd8fee205a0d6c1ad03462dbac6dd6ef2bb5636699983b4b1af)) (q (ReplayFast.packedGroup 6 0x333a217c771000a1cecc548d611c2a377cc998b7487f71dc4002873b3152358470a8ddf12922dd2190c0050ee217fc71f4005800a0c84a3b8d40864310bc00283fb1962377c3ad84391c3211241909536887300141fd8cb1056e10bc6ef875b08723814b118db70f96254c27096251c2110e621c81a10e821a26c268678887300141fd8cb1056e10bc6ef87710eb61cec5a784250f9a256c4a9891b25fe10142248e190fd6586c33c8e131b6e1bcc70e99ba885f00141fd8cb11bbe1a0c35a86c31c26314c3f5960d1c3235043bc844926da259440183212a02377a1fdc00507f6386439d8ddf0eb64d64caf87eb1c2209ac47e8e1287f700141d6c5f31bf10c862128b4e86371bc498d40059bbe00144b0877906421ad4aeb8959120a4eec324959912c217cc18d8cb886430c6c4b08ddf0bda00143ad873f06421bac1d69471298e504c6628c9d1846605c1fd43ad92c20c6c1d689610ef2256448293bb0c92566400243218ef217b46668e5b0642256448298c727750c86a3899232a96367a18dc9610bf6377c4b086e70ef252249b689651006575c35a86b10d12539c3ad94c712d6201c4b388dd12d221e42da89430f324eec14c86490bda00141c3873b064264cc5b992a32822153c13586130636061408394ae86431d6c64982990c920e1c39d8439254650442a7826b0c260c6c1908185020e0d44024887b26ca228c25f842f03c2167221ccc6d180a357c72d81c1087152264b0844912c217ccca38d48a8ef1cecc545413800a4d661f18aa49cf3133415386809ce31ad4aeb4dd989d217726bbc5230bcd25864b0962500092bd6c31935928e12a963a1873b3141258639d89613152358a4b0cb79154a302c0028ddf0eb61cec1fc896132be504c14082b719a125864b08d62954b651c0028d631c8616c42be8af50dea37843508aa51542377c3ad87410e762de4c99995f12b209fc32088dd0b2a17f423d8e5f08f24c042ee4b718e765eda57ac0051bbe1cec5bc99471ac664cc4ac88e3120a5edc0b08e430afa16c43be930f291216aa4b0c44732be0a0466849498dce0adc224842512c264ca002c949000a377cca38b71000a2524ca38af51aee37643b987410e765edc72185f50be2302c6f08e41919e558c10f995c9bb31b8c3bd8dd926da11242f98d489bb3377c3ad896510061f3c2f98dd9084a35226edc04f009a64f26ecc5f316b535de4a48d5d8ee235563b987f4987f09ac47e4af5b28e25240028ddf15ea355472c8e5f0ef61b8c2248c3f26d92bd64a48af4992700ec01f859c96e339dc6ae87790dce11249b68965100664cc5b84c3f92ca2d9c401993295eb17b454cc5e91c852a562f78c0a92932bd44a485b51bbe001439d8c3f0ef61b8c54a995f0fd609ac54c895b12ba244c403863b0c2614b4b0d8dda953364cc5b94a95845a00144a48af5187e1b8c3bd82b70b6a377c18383870eb61ceccaf97b707c61fac1358a99152a324caeb895b12b221e448989050c7618d43cc84b90cb606141ec8891102203ec083831c9927535c21e846706ba0a0c12196ef075d30fe3f58e7095eb00142da8ddf0eb61cec35a86dd1cea575c4ad895d07c6246c4038af5045a30fc384855531f930fe19d833f08ce10f46354af58c261554b0d8dd8929316d46ef875b129239d457a8d349293252457ac73b291a1a8c3f249498fd6357a002ce41000a0eb466843fb992664cc57a43ad8be632e2002ce410b6a377c1c3875b1cf21dec73a800515462a7c73d94c306b6358c1fd895912ba241440393bb0f32192432c865b075a06141ec889116f208d440843fbb2662de21d6c6f10c26153c39186c92cae368c2a88de101d6005e60585f51c8500163ad8ddf0b6a39d400285f31c7900163ad8ddf0b6a1ceccaf826b11e619241f194c30dbe1dec1c386f106b600142fb83fb0be651c44ad895d1226201c31d8613092a153c39186990a863712002c35b0eb6377c2da88f30cb6196436f877b070e1cfc39e822d08ce106421e83ad29ce256c4ac8913120a18ec3cc81850bee17cc1ec888b111a224445e885b000a126407b8101020e005c4a4825920d90fee37885b511e6192436f877b0bee17cc6a483fb29ce256c4ae8913100e18ec30984950a9e1c8c34c86c90a8635da1fdc5f30b6a23cc324877b0f72108c2128c3f0e460fec2a794b10f3130fe36486cb187d23ce3bd946b12790fee2fb86df0ef618642da86490cb2196c391854f0c2623e447b88f312262374968863b272a0fec40a85810b061264ae088bf28ee167273cce770be638ea720ce41310a332a73ac77b0d6a194cb154e419bbe1d6c3a1873b07c61fac1e5826b11fa333470bc73b299123f635a98bb11fa1f2a6efc773342a3a043b88e7d1c2e1cecb12961b1cea1fac6ef8e792f563902d0ac7730be63902aaac10b2cb1388e7098e230c9a386a70ed5551c3938967128e290cba385abfed7fd3175684e0a585b50b31684637c8542b41f029ca245a0d8a86682e26584aab413029c0e35a0791f65f82ca0c36332815d86a2b8295052e1e5a0e8c135014e07426b2c4d72ec1352e27799c09a6b34d46b285f31a9534d66a596230be234d2d02c16f07d20f32d01c803292d1eae23c84cf0f55680616298a4b3ff178c28f59fd8336023426599fb89aa1512ad1c02b005e073a41ec83d10ce) (q (ReplayFast.packedGroup 6 0x17cc6a652a3a92e256448287790cba4eea8dac62d0e86301c3b985f31aa12bc69ad93a49287250c578873b31524d64747844922f717cc5dc4e8f8be62e825d2c4491749250e578862d07520c843bc80050ee61d6c39f873d0e7617cc5fb8e8f178613a42da85f717a6250c37a93bb2c2a19245f986453066333cadd942e9d1f1dcc2f98bf715e20ea4190877928e2254c968936d0dce4d645d04af18e76657c1358af11d0717cc5f84af187520c84002875b0b6a23ca552c5b111cd18b62f9862c91cf120ca38947f294118b631683211d060ea43bc80050bda51949ac8e308c5b17cc1908e830c5a0ea400288e70892554a473c8e7196e25245ac48e7954a525c34586e712a6239cc2181ab15e13a0e2f68e829d131934afe4e838ee617cc71b48f38c9a23ca733ce0507b130fea02947097cb0584ccd4aa58ef23a0a316d9472cb50ea62f685f31bee0ea42f999471a7d0ea62f985f70bf600143b98e670c5a2e7c1d4935912b235545f2462d86421dcc3ad87410e763a246d98cad0c5a657c5528c3f1bf93a263b98e009ccf0c842f980050ee6399c7004e83a6ce4db2733c7790dce4d9c224936c9cc31b9ccb94e5d8e7e1cf4acf98329cb71124aef4aa587c637ec5528cac9c270b8408182da9c2308d40f34e058cca0a44c104ddf82c65c4c4204dd39b9a29f4cd395629acf52dc6b94d55920a244419080050e861cecca1988f28c13336448887f06910ea6a4b8be886430ea42fd8771064232762f98bf4984717dc6e5462d81d63272190c3a906421dc43b987410e7618b4bdb4ac38f022d82316c5ed0bee17cc6e58e411c690ea63b88ccd000a308c35d8e2b1ba6256c4688ddf1be6671c6d783211aaa31fc39f85eb1cda2574426895911ba50343ad8b8b0752605c5618d6f08f61094316824f07c6359a1d4cccd0ee2001461186bb1c56374c4ad88d11bbe37ccce38daf1aaa31fc2f58e6d087a0c843658363291e1cfcc8386eb236a0ea412f82831bf31d0c39d83ca958733343b88abf1586001461186bb1c56374c4ad88d11bbe37ccce38daf1aaa31fc2f58e6d17160c8439f990709d22574426895911ba1b2c3ad9817263635bc161842507c6359c12f82e90a4615b42b580f1011a17e497e8c1a9acf10f449783af0166359a6efcdd312ba21344ac88dd12b650341908ccd0ee2355463f8c231c56001435d875b0e7e1bbc6ef8563272635bc1b1843d237a1924314862b08f6093cc8080b3171610941f183af1acf05040f58d6703d9377e19086ef1ba6256c468940d199a1dc46aa8c7f184638ac00286bb1b5e120ca6a9357049e19241b1843d237a24bc2a780b30a0d374e6668771184638ac0028db78d76575a6b3c1d31caa35862d795189aab33343b88d551b5e0b441908d411abf39542f88df29aab1dc46668e2b000a120c611875b28e2256446e8c531ca9350639d87710d921cfc39e97d50ac613946a086ef32be3554b2893b13202615c3914d558e76657c1248547015262a41674d418dde0d6c391995f27620cac2a34cd78d5a150419c4cd386760cd2667d8eb3065308e3b8877318463a54666c7eb0641314e2be8c52998b15fc241859a996345ec92c4c9da85e1382629c5af0b29308e3b987710be6394a609c85f1121303621281a3290a1cc4a3d4c078866583a5bac5af1ca50fee359848316ea51c2190c3210ee21dccbd443218642301c1fd87710bea372a1fdcc0507f50c8660383fb06421dc439d961b17b5301e60383fb06421dc42fc8c130ee2001435d949712b6246ccdd864b181a1bcc39d87e4980f0fec19087710ee61cec60c961b0bf237c2602c73b2c352e0e32592b696eb4ddcc5948a38ee61d04270c5e7119d10e6a4b800487f71dc41fd94771add0fee3b887731d2a0fec3b880051d221acc1908c1b0ee63a543ad843919ba111ca3c8b8a88731dc43ad80050ee63a5435993591d161cec3e6895b1226657c135937d0f063952217c771305e2a92190c0050ee21dcc39d83211d2a3a3cb0d86b31be25894744864b337624b4488893f1ca50c86190842f0ee2001439d961b09c210e445185eb1bd5228e39d961b000a1aeca4b895b281a246c2f588a292d704944b0c17f2689228e00287710ee61d6c39d87e52c4a1a5435086d51bca192c314870508f6153ccff44e18d76382c7338dd32bae155436d895b12361c1432596251cc110e639d961b000a1aec3b884391c1636646e999c32bad10e639d961b0ee210e42f58dbc887315fc00287710eb610e4241949712b6256446888dd09fe182c2ca44398bd635e2217c771064239b42f48e5487f710945c543218ee2355400287710e821cecb0d962529921f9435186a10daa52342ee81a1292e256c4a9891325fe0c845c18d671bd63a0c66b8425056e101c398995f04d64d8c7264321800a525c4ad891b03421aec3b8875b0e760c841fd949712a64bfc4ad891b12261aec6538b451bca508c15b84250c96101c3838731061a4df21fdc55533761c24325833b19a60cfc63b83e32f6e10f410c8466864334d469c864b337500163b880051c7e0c8473f96230be23772190c0050ee238546ef873b06423974c548d61085e256c48983fb180e657c71f826b0c0637742778b751292333c9ac99c11ce61254c9e43fb8ee20014217895325a21cecc548d6108964e54739935907f6) (ReplayFast.packedGroup 6 0xe943b985e30d9261ec17598ec8a43051c2f585211cba333a290c0b507520c8400287730eb614146fa43a5874a1cfc39e97d5016a0ea419080050ee61d6c23e85058b6a1aecaeb895b12b2503446e890530424eec3ce824f0e5e0f54cc9859889ff1aeccf38628874b1cfc39e97d507521dcc1d2847d9bea0ea43b981470bf230721d2c005016a1064a0e8959120a1cfc39e97d5028e0ea419093bb0ef60e9498d86eb1bd217e460843a5816a0c843ad8005083250744ac89050b6a1e7446e93bb0e5e16640c0877b0d76256ca06862909021cfc39e97d5028e0ea423e873d0d921cfc37586af09d600141908419283a256ca0680b50eb62564482879d1c0a1aec314847b304200f43b88773070e178c1d2871b0a42572c21e83d92616224c07b9747101a012488b43a58dd60e9405a87710e861cec32192c32ca60f3223ecde90bd639920a3c005016a051c35d83212bae256ca069821049e1d6c2da8959120a1e741ea88dd0f2a1cbc2cc8141075e0604314848105224c3c649935712ba201c6ae83a9070e10f41ec889108fa373c6a08d9688fb2d9454388110aae08d4309414786420ea43b981471cde357405a80050eb616d42bf94451b62178c23e85eb1be911f636486ef0ac6139428f96510a85051e3a08773000a0ea405a8321028e35743ad8e57261e252c4a2891311b6314c23d99d508fa1bbc37598af1be911f627486c90a461cfc39e931b2e7211f4172964a88fb0ea43b98ac5158e1dc43a0873b0e465edccaf817104924ec4a8741479b62138435e9357090637d448488d32f9104ae61f9356816b0c84002865d075204ac23e80b51b56389c5528e508257001405a875b06420ea423e814709fe16e41c3812b0bd2380a095c6650cc615fca388aa512b22374c5c8a87025513fe332864d0cc60e1c6d38aaf15563884095c4830afe1aeca388af512b62564c49940d11a223743c884ff0a0a33142ca812b020a060ca204147816a001423e83210c9a0ea40a38da71c4216d44738e4a828f1cec32480b50b725044002847d0d760ea41908773028e383ca5b895b11a22dc46e085512f92189453d86cb0e2a4ccc2f3926a96e302d44514a7b8ee60c8423e80b50b720ea4a5b895d100e1cec37586490c865944c629411000a1d042f38b5714f6315c99980bb16e2427c312907696e31cfc39e98e894f71bac21e8363237a523c2a78a7b0b66380a53dca630c2608bc2eb981d03762faa0a3c0b50b720c8400284830b6a1cec37586490c8659443b887730bce170495c40b5828e0014190865d075202d42ddce6b0bd2394205ac6c9028e001423e86bb0642193432483a90eb61cfc39e80b51cca38842da857f2bae256446e85950bd611ec6f486ef0ac65f54c80872305ca350205ac14708fa0ea42dd8e0f016a38e22ddc73b0c921bac321965107521cf42f485eb0b76373a253c5ef17bd051e0a38005064219341d484a71c422aac557847d0d76199433183872bae256c4ac940d120a2e0411a8233101a224c73398551c95051e27487410bba0c84002865d075219342538e871c422aac55784f708fa1aec33286630c9206842da95d712ba201c42686130a9e2e0453d81c11a6a10940f381e9028e04142af8a7f8be2392a53dc6c90e7e1cf460885f91bd21bbcbe78722894f19243b887730e76129c32186eb0fe9129e2538321000a19741d48e2708fa02d472844a7aca213a4324873d0d92129c53d462d845e6712253c5630a9e11f41d484a70c5a2fac6e086051c0518b600286bb07520c842da95d712ba201c3098943045e02d45fc44a78e82192439d941109d21cf436493352c66145439f85630ad6129c01684e900ae008412493a10c5a5664167494396ca23ce2f88b488c5b158c2b6856b320e10f449780f105364bf4046447d86420ea43b9873b000a11f4b28865d1d2619243268e8d0c5a39bc47989431be929eeceb8522928717c472b48f38ee61d0439e85bb09c118b61d487730bd2395a2ddc6c90ac6675cc80447d8c9a19747498e8d0dd6678a1b8c21b2f750dbe2fc8dd6816b02d419083a9000a0e1c39d98a9165615f43be85b1292e256c4ac940d11ba238c482988d261e6154b0a8181028619246b58e670dd6222c3218839092a17d40b185aa816b0c8400285bb261e19943319855070e1ee42be877d0b621d6c3169497297610944ad895912ba0dc41b7940d11ba238c4268595311a62e4ce6847d0302399c44588910fee20440d480b5046a07a2316d30f0cca1df4c2a87b90afa36dca5d895906e22374ae0988c8b770014d0189448b73001419083a92c4a36243b98db1292e1cec6cb857d0efa16c44ad8959281a238c48298a3261e61546d5864907aa1bac3218be5267910be32e86dd067e4dd21d4c5fb128617dc2f9842f0b721ceccaf826b000a1dcc6e686bb06420ea43bc875b0b6a575c47989531b8e4b449ac993b194516e63a1862d180e17dc2f98d32885f39045b883210e8218b41d480050ee60e1c3ad87430e760f8ccaf93ed2f6e09ac2f9842f14f629fc72786b30db219746e98e491aaa23cca34892d0b7216ec38295550e0d374eab1821f09de14ac37a95cf1ba61532217c32107520014a4b92a312b22d7c6aa89491c8a10bc65e4e4187520c8400291b525464d6c5b8c7410ee618b47208b70a6b71d0c3168c07268b))))) (q (q (q (ReplayFast.packedGroup 6 0x3fb41888fb0a4bf0e3c1c8925ea8ff633c4cd547ba9de389aa3cc2b332f151de26b8d5ca8d32e2c695814b1c5551966958d1d0c9a348aa30cb8b16f219345c054519a5a2e340a58e2ca883389c715865d1c31508e080817f03be08daa09c6f126d1504626a85caa7af13549eb53c9a3fa483416a906aa7730384c13811d04514ec64ca8427140d4e86214842d12f14e3ea8587cca6ef1b043ae86532c4250b29b3c75d1ce9385e2778e16a6c71be4272854ca6b701dc03985c2a6b31bbc02b805109ca4ee23c4c6f30f1263129abc4cb09aa150a9aad3a51bea67029a2d8192602607a961c42b199d222621594c111120e6a95cc0452ea1301e1bb8c06a54717cc2f68e329cd31decaf14e659cd2399491f929b8be617ec5f9523f982e427e2fa8e509ccb39a40f78e65213e070457996390be629d28dad45101b5427e73493451ad53a46c7a86129cd339a473c4e858c16489a73cce790bf217c45f94e79ac462f642fa8dc89cd362fc73496231a6d39a6c5f85f11a9939966b58c1715722ad4b1c4e63819a034c36597388f5b015c3d64e4d886e644c3a1840e9bd71b3c3ed431f863e3a442f98e4c863f588c6f585f11c990c6618f868d0631397621182b5089239063738d409c4b1b0ccc34e1f8e921d5cd024e1b83be423270bc6f90a9938160a591828f57161c25287aa92671adc36e833f12660b7a44fc36d0296227c2034e01829665226aac005087e0dd46aa4df5899212aa5f2c78317c9375e3e298e70bb9374e13f95389b4f13c4073854c9acf185cc9648098c2e1aec9c7941c8d0f2024203450782324c62280c5070d0e14026aec61f0cf935561f183b09a834a6c6a0872b2ac935069b687252535333e35a87cc998b06aca4d4ca1834264d253dc2bd14f53266153826299270e0c16593a298a70df400283e308660ec261fc84d12b92f96370936296e313cc23c4af58ede052c1cd4aa58d8251ca53dc6fb279124fe050803491cf5fd4cca97f70f99228e2da85af1ca91dce11280a704511dc6002804500860ed2323c5652d2d10e63238e790c8902d600280b487530dd400283e32f6e657cb5696ef087a6362190c29b307102d633c869d2bd5028e30792ac800b1dc405196250872028c19083a9016a00143b9873b2c3617d44514831a1da08448cf47718be210e2376c8310ff601740a640b5816a028c39d87eb2c360c8421c83a90b62028c00287732c4a239c2f486ec816b0c8421c877d075216c405180050ee21dcc3ad87410e761fac2e0961b0fca589435086770bba5edc10c88e7016a1acc32e95f9247e379c3079626816b3a1405a8dec91cf0c8421c877d075216c40028db70aae256448296150be2378a46dc4e533b52176147834910fa2174407800b04a91bb66ea8e6311b639a221cc3210752028c002962308721aec6db855712b6246c376479d8fd638ca376c6792c4a1bb46e399c91c8910e619083a90b6a028c0028773087258943ce8e4911b71deccde46638902198c31448a397ba155c5eb479d8fd6393a2dcc7eb182910e605187732c463732217c7eb1c110ea619088db0752028c002875b0fd636ecb128dfd1c3616cc05a43a98752385c05143a98eb6001419099470752197435d842f2c5a34fa217c75b000a0c841d4879d0cba1aec051842f292e256c4ac940d1226246c48295e50f22228c3828559193258946c097210b7110be217875b0ee6001419083a908721e7432e86bb0f72185c36885e3292e256c4ac940d12362414af2879108f6228c382854f0a3e136c2728921056e3282217c3a9000a525c3ad800506420ea43ce865d01461cec4ac89050f2210bcb0d8ca0885f10bc62748a38dba32b23cec65d0d761e7221cc3a90642001432e86bb114610e4469c95b123666ea21cc43907511e763ce99ba91470ea419080050cba1aec46984f7114632846b385590dba588246dcc050145234e1d48321000a1974051875b0e76525c4ad8959281a244c48295e50f225c84b0d9625194216e46dc479db40624aa1d4c0a30e761dcc1d4961b1b7d0ea63b980a306421dc43ad87eb2c4a389470f83a9127e38021d4c91312961e4470040b58efa125c3708e888147028c1d480050ee638b419080b516ae234ca0e8959120a1d6c3ce48d3884a10b46a2960d18ad1e7670187918efa4d5239ec803285918b626684a88b731dec37186328a0b1b2cbfd412b8f7e6612051cd5d016a0014282812b000a141405183a9064216e46d385578ef65192282c77307520c843ad8005016a028c0a38db088fb020c0764147a6ae50344a585b527761cbca2240a387521dcc05181470ac611f2253c245059d0e960d18406828f0ea43b98147014630742ab847b074a1ab4364873f0e7a148cae585f9285e37d2051c321094e155c23d85b5000a120401f83a50d5a1b240a380b507521dc41c3875b0e821cfc39e86bb0a0a575c4ad895912a62574a0688dd120a4bfc40393bb0f3a1cbc3988e050b32060431685230146572c175845d261603dcba38e6711222044024899d136a08bc876462d88321ab4158854f0ac6184c2ee862d034210342038bbe8aaf02d4002875b0aae1aecaa295d68aaf051c1d48773183a14862fa8e56894f0ea43b984a71cde02d419080050eb614147378419283a2564482930f1c71129e0a383a90a4217ac25345218a42) (ReplayFast.packedGroup 6 0x3d943b286b50c3e08bca4b8c1112b61b5ca06891b26ea18a414a823488a31d5430f81ef284e05c47f382a1272219ec183807f09ae11449bd90031156023c072855d1052036477042358c3e08f47b28233045e08d41ef89b51822224436b97930e092abe1b980172d063a1cb3193ef0286037c35a861f1cee2de4a0286d70fa2256c4898aaf181608f411787af1ec9005e9f7873f26a2005c555d6ef2936548200bc3730e8e1d541e680df06e64fbc996948b0d6a187c5558e77280a1b5c3e8895b1226005c557c61f1cee2a849f2869d0eaa509c0b88e4304d64dec3c18be50c76378424a8da69557037c1b993ef265a522c3c793e50286187c325865f0cc22aac5578aad292e2574403948d182205c49bd94a1046608d49a78ef103a6077c79a80a11d55528634e86a50c3e184c2a785551bd2039c2a4548d8c3e17d4725548b8c3e2e043258b78a65b1cfc3a38755265a2de4b4196ef258e2c5ca479680a65b4f943a38755265a3db41e6946b2dde3c2aa35c6230c42074c0ef8f4d1d82028409a804100694cb63a386a70eaa117423292e11fb60f341e5842d084a4cb461c53ef8f921fd21b9c7c904a30fac3fa414381be187c2d6948d04a211ec0a183d507d60f8c33b83732cfa3c2c22b84631fb607847b643738d6a187c5c58b8116f21d74a454143a94209442d6948d01be187c31186210e7e5cdc4be93511f820224045952d0312057c13296811e163e2ca358d231a3a2c5c695829102861dec47e93ef07b2663c120842506e6222aa50c2510eaa188c39f949b2dde25f41da83b301164ba621e826284a316b4a4687550e7e09441f192e9258e5bbca4dc3e32d054ba612883e30b5a523406f86b50d4a1d5434b861f0c461cfc73b8b790dae50149f78e7f26a21f444ad895d12362134382854f0ab218446d18523016607b40a092e9076a10f464c54058d4e106421292e11ac54fbe3ae87470eaa333c4ad89132ff909462d6948d0c3e094468e8b7908564fbc1f5867708ae3f6a9f7c25116f216b4a4680df0e8e1d549f78d1d08561da430f8e770dae2a8c54f86b51c32052c3e68f0b1df63bc44ad86772d2212f40c4891b0f1e3bb414887050aba4d3a128c5ad291a1f2406f873f0eca526c3fa878f07d64d44b4192e5199a3bd41288419304250146674ccd9a0e16bc6894251ad064b942d687470eaa187c12882531dea116c22e83cb2cd20a849c896bd0cf60c1c26b8ccd072252f2666cef11dde0f7c0838ccca9371d1c3aa966b291f0ee41e5548d81be1cfc3249351120d51ae3a387551a0e5a049f7d2e507994e3e1b6841f072d48fe77785931f413ed615093909d0f187c55cc085010619ea316c61f0c4218b255bc76526e9241e30f8906956717a472f4907920e19743258e8a920f187cc228e7e91531d1c3aa8325079518de31182ed0a4b0a8c131444f8d3a1a9cb41821d06690c76b5f901886333e243128ff6828b1a9434b8621099e149424840df9cf6187c74386a70d2e188ca5080df25c235ac0a28319089e0f9c1f1831d04ca5232227ce7b15662adc30f8e87089e3ed47ac8f9d1fb60a640c281070c9a193c9a7444f889e34a420d841f18f6067c749444f9cf6187c743844f0c9a0c7c3f7949a889f0e1c7b68fc11f62061414a81072642224443f835108422e1a18cc3190d4e037c9708d6b1cf6187c74387550c461cfc1ab835304c631ec18e83b11a52106ca0a43198d4e037c9708d6b1cf6187c74387470eaa188c18c8c7b063a599c1e5431d87aa0fac1f1831f1a521d7c326841b06da241a18cc1450d4e037c9708d6b1cf6187c74387470eaa067c1ae8e9327220f2ccaf83eb1a520c7c20f864d1fb5051635380df25c235aca5087470eaa187c33b83eb295e0f2c23382a106a64e4206fc61f01be19dc1f594a10e8e1d541e582a10f5e19ec26b96c881bf106473d8ab3156e187c743875501be0f541f583e3291e114c18f966b1a521dec3af864d1f1609447d88253020e31eca74819f1ad62e1c749836d0d761f349c7895b12b20514a06890526ca18a425e879a81bf0c6406f808b09961354268923f1cf62ae455a861f1d0e1d1c34e86a50d4e1d54b4183cb1ca205c49c8937b01ca0cd42a383531bde4ccc24b8f7d200218947f743199cf6187c74387470e7e1edc18f864d202e16cc72840e3826a5b9a06fcab9156a1d1c34e86a70eaa0c64b799391079a06440468359066a037c0718c171bde1814728431988320a142d694a11cf62acc55b861f1d0e1d1c3aa83cb04d609e414d829d19b21b8ca35831f0fde3a4c35d8765283a256ca068879122618dc327831d063225f4b39431d9cf63d3c312897d1ebd0c660c2934f07be08c407d810711160c6418e88a9056e113a31bcfc11eda3ec43148637030a041c9f7546b8ef61d7c326946b0c69528622e94a0a963043c19a54af8c9239ec3118c7b19321afca708d290eda3bd41b6841b0282221aa50c22d291e528418f86a725c235ac73d87470eaa1fbc2328e93079a0f2c9968c7b266664842118f7704a634a2996c6a70d2e188c17e932d04ca5bbca2754a18d4e4b846b58e7b0c3e3a1c3a387550f1e193433b8fdb2936067c63d841b07966484694549ba99a3a4aa47ce7b0c3e3a1c353869707d60f8c33b831f2cd634a43268f8b1eda094c22a845f291b0bf463d54899dce)) (q (ReplayFast.packedGroup 6 0x1a9c34b8ec106060b646408c2f25c24ffa5f2c3e301bd2b1eb3595251a592b06042856b01992af67578fc709fa3f32551d41b13a52a7e7518f5305aa3d3a53fc26307420c024afc2a1050522ae7978f3305aa3a8231ccf4f1eaa0e347ac4635a3823baa2dec29d272103a604280831ab9037e06f845d002e241c074895f0d4e1d5434b873f07624b8417e8d2d0abb15746b840e981be257c1b980170e8e1a9c3aa86970c3e188c39f83cd079606343f9845d07620bf49728ef5185e2c5c2168fdb05420a0c33e8085089d037e4af93e506e6005c3a386a70eaa187c31188ab01be0b4448385bd070e11149bc83cd079604d497296810e360a8453f828300fe0214a0998ef26f603a4a2545bd92be1d5439f85bd2d620ed2314c291052a3dc22dec0df05a222ac9f28373002e1d1c34e86a70eaa28242229379079a0f2c09a937b014e16f419a8c8b27220a84a4445bd8c3e188c55140df9156257c1b9873f01be2a7c20c8abd0c3e31e463980170e8e1d541e5826b0eca1aec3f9941d18fe256c4ac877b281a244c48287950f2e18a431c86350f2216f40c48e6708d21b8444588bd09312af600b861f0e7e54fc68e8d230fe634ac2ab8d06953f34b4a9f8c8081bf257c1b98387157a037c54f4abd870e4f9400b87470d4e1d5430f862326f258341e683cb026a274c972937b2d02029c1508283155f0d6ca094aa386ca0d6c14140df8eaa1d1c1e583cd070e22ac4af93e506e6005c34e86a70c3e188c310844525ca0d8c06f96812cd2010415087f30e360a0c6ae833509b2027c01a813502e25b14b6e81d303ea2b5254fd68325ca3de47db83911df129fe3a3869d0eaa1a5c39187f32d0e3572455c7550e8e005c455846692bf1d1c3aa948f12be26763aa873f2d620eca4afc7470eaa10f432dd3330795193e3a3873f0e361eda1b9c0170fe60dca246c5110919163e30f8621095514067b786251f1d0dce2c78649002e1d1c34e87550d2e0dcc4af8723133a140426a864f1816196c9ec81910799196e2b499be8a03192434b80170d3a257c39183730a02159c6f085f11c8514064ce895f06e639fc2c785010cb316cc7214501802e192434b869d0e463eac2808a7f27b1140630f8e770cb619645518a9f002e1c043a3875502ea2abc7b2810728ae0c1c2804aaf8e8e1d54b424a7f9f7a187c73b865b0cb22a8c54f80170e0203dc08e81190ada3d9475c8da3030a5a6c53f80bb276926764af83731cfe187c73b8aa10b1e4f943a387550e9a1cfc04580870b9638642da8fab133a0f341e58fe71c8650fc0b882791ffa4dec6688497062237840738ee094ff080c7f3499d98162de4a5a822f1ec9257e2c78907002d0dce2c7801706e6241e3a3875511570d941ad8501a7220f2a1b9c61f0b1e0dcc32480170d3a1a5c391854f0a0216b426a949712ba201c32789070c9a306c4558612920f187c3098c11115708bca30464f8e8e1d54d0285c88a03005c32486970d3a1c8c3108501099e123428785112d52187c7458abd158219443278fbf1d7a40447d6818902064d3a280c0170c921a5c34e87230a02158c6af864d0c3e29fc6f44501802e192434b869d0e46153c30f88ab0d4e1a5c30f89071b6e256ca0688d1090653542808fb91f423fd412780b305aa1e4c17f8c7e9157257c6d7458f86e611842c788ab0d2e1a9c30f862307ce0f8c22b826528ca0bf44ce84292829267663f864d18f1266697195d91871163e00b87f308c20dcc30f8e771cfe1dec34b83d50f721a9c30a862307ce0f8c22b826528ca4b8417e8d6318e6107c1b692e312b2163c70c49079c42193471548ab8fe6005a1b9c0171d02187c746864d0fe63a521afd6a11e9d08d6b748f5881bf1a9c34b82ff06aa0d7c9c840178c3e037c00b8235120e1fbc12fd8491d0108d61b9825f046a0e1c3a38755079a0f2c1dc92e52d01097e11a83730e8e1d5412f83ca8abb1144640841b1eed097e1c3969106e65a0c30f8677002e0a843f787af0cf6135c9728ef508ba59a4a2896c4846b08d412f855c889f113c11e425f86e61d54b41873f04be5bbc1d9425fad061d54311873f087a326412f455d8c3e19dc00b87ef1a5908d61b993e50e8e1d5411a855d087e2c5c45584591eda0f34a35962e9157188c2ae819f046a10fc1338f8b185e037c34e86a71f620cfc16a8c8b1d825cac19a455d846a005c06f869d0d4e34b421e8c810aba3ec419f8cdf06620cd4999972b1f160b54760455d86e61d1c3aa873f0c6e0f3412fd6ef076908d61b980170e8e1d5430f86230e7e157469683b11156097c11a83532c0d08d600b86a725c235c47ed837327ca5ad411a48ab86e61d543a388aa8abb3f6c35392e106e61d1c3aa819f0aba22aec9083ca8abb067c67699df162d0dce00b80df0c3e0fac1f1966b0cee241c7c583731a5a067c61784571fb60b4c2308fb086e7115c30f83eb0cee037c48383e32cd63e2c00b86a725c23f6ca92837308c24c7c7f68fb11e9a0b4c1fe8c3888a33a041298c8086e73f6c3538697033e0c0c5638d712cca08d67f683fd1e9908c61c895c082871e0c31a4017802e4fbc3d780df155e0dcc00b96831d0e598c32493ef0f1e4f940a186b50c3e3ef4228823d1eca061411a8b81133a266456a86d70462157438287070ab64fda2aec92b100636dc5ab4235847a) (q (ReplayFast.packedGroup 6 0x3f1cb6682d915ad20be05f81410eaa1cfc3da83b508620aa47af84591ef63acc35386971f420bfc16a8ad68f6b0aa47af80bf0e8e1d54b5d87b51db20aa47af88551e3620bca894855823a063411e482f84223f723dac0bf008a3ee40c08051014e038c9bd8f1b0242522cac0814c855302fc7dc818102820aa4083810101f63e847598ed928c20104cfb805101c63bd478d948b03fa54423d8c61f050a0a6414a8ff91f421c7c26b867a855302fc7dc81810f6202fc7dc885510ae21fc1548f7b105e0e1c3da482f817e3ee40a094611f420a540c0803b0c3e188c310969104ce0ee41328ff905a23e3c045959d06923fbc18784a90a7a3b623dac0bf1f7205041548f7b28c23e8414a8855111e06041ec462d928a1e52154c855111e037e0c095b2817f187c05f82a91f42118c7af817f01be1ed442a862d261a3fe23dac1070f6308dc1018fdc8c5b0aa47d0829708c63d7c083817f28d600ec3da880e85530aa4a5080df81be02fc0ef8eb3086352947fb42a981be10c4417862305523acc02080a12a4e67dc7bd8fc70726117c7af817f029a0484091937b00a63c6a154c43127d21ec41548ed9012202f41688451114e3dea154c7b10c5a10c41548f7b08be3d7c0bf957d114f0b64a4d47b182025282316c3872cd63dec1c9949a81bf18b47af843127d23cfc06f8eb303b21ec422f8fa08f63040c9fb97008c5b3cfc06f8eb308624fa40bf9703236e4fdc3d88fc681bf3cfc092946b017e10c441788a71ebe5b0c0bf814d070e59ac7bd87b50c5a0a3c1498fa101be3fe2453c45f1f42229ca4691b7824a10c441781db029a0e1c1c9966b1ef5229e0cc80bf02320104218885b030605dc7fa8f1b09aa4c949f08f8f054a3dec22a8fc705a6229a316cf3f024a10c44178f5f2d8605fc0a683872cd63dec1c98fc70c5a1ec62298fa08c5b3d7c0bf8f3f0076041c40788270c5a3b648db83111fb918b67af8041017e05043a987550c461884028809f006a04fc0c7860d1fea1354bbe40bf8862216c01d8ff128ee18b47c79401017e3e842318f5f02fe3f74144804d061a1ec4a2b548d88aa3f1a9fbc62305a20b54aaf8f7a817f5284a468ed9295e3acc048843110b618b47c79401009a51dc7f893e9007605fc9fb81df1ef602fc143880f104e52dc0ff8fdca96f154406d54af88a6188ca938f7b0c5a3e3c218885b105e3f1c1c988a705a2592c0508f3f024a076c0a6817f2943117c7af548d8862216c3168f8f280220bc02882a91ef6117c7af817f291a010404f937b0242032c7e3839303c20532a46c62d1f1e10c442d940105523dec759948d2937114c7e342a980a20aa421893e90c460114b3582632a4e0e841c382d11d663f1c0f2957d2e0205dc79f80e31e35523616c88a6a8033fc4311810b01fe04147d08ed91d66032ca9394011f8e3dec16888a68c5b51dc7f8829f272218b408580ff1f420c9476c54778962526a316c62d077e3c6c0bb8fdd28d600ec408883f1e7207ec2318f5e8c5b0a7c9c883071fba0efc78d862328ee210441f8881105252347d083251db20844cfc80dd1d6614ac29795271fde3dec31682931ff1523614f9391060e187c311828f052e3dec7fc96ab04c619dc1688701069910c641d843128ef0efca4647b58c3e1884258949b27de1ed47fc84b909563fba3dac2ad0f6a51da9f7c4b10e8e1d543a6861f0e7e3fd425b93eea937187c7f884c11e323fd43da973e8f63187c38087031ff21ec433b44319f1e21942188ff9051a526c13682412da23deaa4dcfdd061a11847d0548f843e519a218cfdd0d3a3e3c35286a70c3e1ec4986973f08623fc426684d91f420cc47f785431fea0c342d0852d1945523678d81770246059ca45c61f0c42168c2d48ff534163fbaa44c04d051a202aa35c04d00963e3c1df8f1aa8cb19347fc5463896212e42c7c58f1fdd51863aa873f0c6e0eccab0541591160f62a09c78f280b187c218455d8962157478c5401813e592a065c09f01954ffe155871d0cf54fde31b84511f8e0b440f180bca7df50fc7f753db81f6041c767535f8c9a192c18f532da65a07c40f98ec49fc31c1c9b98cce9eb73f847ad4eab9d56015434e86a727b63aae3aa8eaaa65b3c3c1028ec8a47f010c3118621014e04bc01a51c18d6a1aec73d41ad835a625c56a4fe790a208da7dbcf7d1a5a33b42128b169efb3df4215841d1ae13df65c6841f1655357e6af8d7133b234b27bccf131e5218c478e4f359e6a3d827b7c6212d113cd67a886311ed93be67f786251ef93ba67598eb90b263a72755c1bd11d93a2eb468eea9ccf0e8cb3e4db78c4a3e1a63cc35f1ed906f60dc81bd26f52f9691f8faa81bf187c26b9462802f005c3f880de958f13642ae41478ed6051a31ac63503be0754774455d85563572228c6230a490dce7a982d31eb1037e06f8373055a005c353861f07d60f8c33e94772cd6136422b8db725c211446af845708c608d2228c0df07c634b4b3580170d4e36dc970855c86e7037c1b9845117ca0f8c22b8ac71fb52f9606f83730d4e2f941f184571fb64b846af4be581be005c353869707c60d8c22b966b05f9114606f845701be0dcc00b86a70eaa3f6c5f2966b1f1631e4b5784151b6e357c2288d2c9abf357ca004db78d4e1a5c9af4d5f8852108c6764c7986e6037cb358f8b1fb6) (ReplayFast.packedGroup 6 0x1884b9b85473002157e3a3873f1f425e8cb3f4547a01614bc80044918c3e14ac9a48f610a5e157a06ac145092202fc7e380bf0c425cdc06a869d0d4a59442a390010c3e2d0459f864b0c9a2d0c3f98b448923051406a80bf0d3a1a9430f84950922157c3288fc70a8e402c5a08b3f0c963e845a1459b90d620aa28dc61f0a35157e7e38f628a371c7c9e74491892a051406a869d0d4a153c2a38491017e600424a86210abe5cdc28d455f9eca3c3c2d28b3a8a37187c5a08b3f0e8e1cfc7b68f350c9a2d141df87b689231a9424a869d01aa153c2a38145017e124428d98012022168459d451b8a361944596854f1f4215645a14491817e051435284950d3a03542a78547092260047f8855e892302fc24a86a50d3a03542a785470c421244c008b3909ee2cec2d78f471d720834abb455f9fea2cea27fc4230f9908ae2be859a828b02fc27f814504563da431096de84573cac02480d50e8e1a7435286210e7e3a8c01c863501f20774c008f691eb23d947b796511cce4ce47b185471ec21244b9b8f550f6e14bc27b8f6d03121e4c2af414589fe02fc414814512fa5bbc06a822b11f5051605f81451fde02fc7b798011e06076475c860b1d6d3c0e05f8f6f30023bfc3058f029fdf02fc0a280bf1ede3d0cc00860b1e8d3e8634e86972f6520a605f88290c426004b6f8f7ba00e182c80848298c421236267848c89ff035405f869d0d4a187c7d08fdd09fe0284bc8854926923dec27f8857017e1a7435280d501425e442a48fef008e20a430f80bf269260047fa4fe99ffe16a479248298d3a1a9406a85490e8e291c78390071e4a084c49a8bd3107e06f441487e51fd234ccbf38ff78892005a27fc0bf09fe05160a2897c89ff035405f869d0d4a187c7b7854926923dec05f98010c3e4d247f88ff51b8a371c7fb864b09fe37227fbc0bf30023dbc31097372016182c80b44ff8c3e371c6e287f31b961d7c32684ff0fe237327facff50b42168c78e4ff59ffa16a47914ff1831a5d6a7eec0bf1fba6004b644fef8c42028428d94b32ef1215e029813510ad3f767b78f689f8f133c4be4fb9833608f26f2c1150479194631097368abf187c6f28ddd0c9619442af4fa1817e04bc4be808902b13e3e10c823c9ef714c42998ffa9ebf0144a654f3f89aa170a78dc7212b4d3bee21e930a9db31f642f34eb38a2a179a565c4d52df124fe096937a91535c3498548a7870e4b92447c71b0ced20be3a3875529b110c628a979884ab045498580292b7902fe7fb80bf1df60954218812f2e12529442a8ff51d663b643068039009203e47af84632c8611947dc83871f4206249f79658886309543a387530eaa1cfc6eb84310eaa1cfc3a387531bae095405f8efb105e065c26a84590b9520be0598f3f04aa1a9c34b8ff50c1a20bc7af845d08ca3f1c7d0830103ba0b5c56e487f810e55aa42ac051247d20be2d08fef0b1f187c3108df488b31fbc2f144318bc2145475942559fe202fc77d87470ea61d5439f860f0c163d7c7fa97091bae09521a5c3e325c9095635286972b7a178c2f08029033e148c693930a817f0d2c12a858f1d6602fc7af96c31fee52943078ff085531f642f140bf886202fc3a38755055252d422783ca85533f742c78eb3055210c47d080bf1f7206043a3875503de0f2c1e6932108b208744458f3f1db2208c07e83111595163e05f834b04aa10c40ec8f3f03be3d7cb7984598e8e1d5422796bb2969113e34e86a7272252c43a387552d0a113a218c34b04aa10c475981df03ca3d7c22c8fc6886311941a582551ebe5b0c0f099f71f8d0d2e05f8fb902820a541488fa128c23dea12ac0bf04aa5a0a154c0bf1f72188c1c38391071e3dec7e382f704cd09561548ff1017e3ee40c0814100761d5430f873f00a6163c2188891106620bc42a8ed90092202c42d834b1ef60ed41c8971d029a3cfc090801304aa096442b8eb305aa3e8458783dd2826519242bc6230c42010449f434b85523fc4417803b0b1e02fc7dc818110aa3b64024880b27d210c4419805302821a7435386970c46188402294611f420d2c1c3814d0242003c09280351e7e028475980bd05a232649998ff90e463e3c1998703061e2be21a5c0bf028251847d080491f72060401d862307725a441338f8f1ff20b441a5485585523fc441784311066163c02980bf1f72060401d862310aa3e8442b8f7b008a038c79f8125029a0e1c1c783b92d22099c7e38f8f1ff20b4417b94891d664fa43da4857886220cc42a8fa105523fc4417858f00a602fc7dc818100760e44b8e814d1e7e002400980e31016010442d8eb305aa095242ac0bf1f720504a308f7b2e3a3cfc10f88a9236520be08581091f4211947af443185523fc442f8431021603fca008fa11db23e3c3d8c29d064a4e42218c03b05523fc42c780bf1f720604408804d1f1e002405f8fb908620ee47bd839112f5163e25884b50b1d10c61c395c085530aa479f8125017e3ee421883870f625702218c2a91e7e049405f8fb9030210c40a6883511261ec41ec47b58126040c05e443185523cfc05f8fb90f6206040a0803b0c460e441c78f7b1f8e5184b48826707720bdc7d08ff905a23e3c7598103009a5c0440d9463101d0aa605f8fb905523d7c218838f08ba3f1a218c0bf02821d5439f84311d661ed47bd83b5105e)))) (q (q (ReplayFast.packedGroup 6 0x36920a6c1930479039604e8eb500023a8c3a387550e9a187c39f88fb287d027674f80bf08d2027474e81230b5203940a681611d36084c29981b082c316a405f846900c6019c07b944b0a561264463884302cd053607285a9017e11a43a387530eaa1cfc7508dd7041206c42f58bec81cb16a405f84690e8e1a74065c1ef0195027674f85a900023a8c04e8e9b01fa3aa4071c45f2d05027605f84691d3e1d1c34e88551d4204a404e80cb836217dc3f28016813b21541048ea08003019c05f810101f629fc00096e31d36146c3d88ec11d4e026c75a84690c62027474f80cb1d4204a40f880e3093a152cb4f40e3813616a475a40cb817e026c75a846910aa3a740fe85a92d3a24d204ec101000229fcb71851b1d8203ec74d87b11d4e026c75a863101960144071809c819702fc30f804501962a4204ec001020229fc07d8e9b0f623a9cb71851b1d82026c75a86310d4e1d5430f8ea1013a3abc20a8d3507fa3ac2065c6251d49027604e8043127e00040808a7f01f63a6c3d88ea72dc6146c760809b1d6a18c405f86371d4a189475087470d3a1a9c3aa861f1d624e8c0fa8d35180603943f28ff71995027608080011d4229fc07d8e9b0f623a9cb71851b1d82026c75a863100a202fc30f809d0c6e3a9431280cb15224dec75881f502e2300a065c001020229fc07d8e9b0f623a9c7528241017e5b8c28d8ec11d3a04940e9809b1d6a18c4234805b00ce00fc0478eb103ea00643fe88c7108e5cc424e85fd0365027675086a70eaa3abc20a87b11d4e146c760861f1d620ff469a86310b1e3ad2000ca7f0212018c05f861f0c460104a9380010abe032c7c08051013e1ec47e6937b1f26048404e86252016058449f814d1dfe20d41c988932e323eecad696c682c3000453f85a10abd05367e6804102990276084862314fe549c0008f810abe1ec47c9824100a2010404f937b0242032c7e68063013a216442f883302c23c7c0a6c857127e5b9477f839302990586031806501ee56da04ec24100ca095c168964a8003188c53f952701f602fc3a3873f0a3600047738ecb0c4a058476d8273013a3b8422980550a020efc3db8ed1036a1e4c6ee84971c7d140676b8ee11db608b405f8ec50b4a4cbc0fd8ec317de5994110445381f6000404e81611db602fc53f851b1dce188ca938ecb0c4a3b343188461036b3b8477387470c3e1cfc3db8ed10f2639ca04ec0fb0002058476d80bf14fe146c77386232a4e3b2c312804101ee187c26a8453036a3b343188a930139114e26a8273017e03ec00081611db611a453f851b1dce188ca938ecb008203dc0298191011a0a747668631082e22e4c6a84f72cdd105e12080652e2109ce00081610d3a1a942a641b580aa02720d8c06300ce23020b0ca7f01f600042648ee30e42569204ec1cd2d05026e29e809c800300043a3885714fe1d543d883d280030144020809f26f629fc3d8851b0c46549c02d80f70eaa058400093c101e20c1c20b809b013a05c409080bf0d4a1d4c30f8f0d1e223c4c78e8f792d46090423495b91a6a176c0d88864813b187c310953a813729fc04f80f7000203c4183816100a201049bd81210f62146c311952700c601947948f971e9a3e2c49f8f0b03a6114c0a6882d10c65e5a000c16100a2010404f937b024229fc3d8851b0c46549c02d806300ce019405f803f0e8e1a7430a852b0a7a09cc8008f291f2e3d347c58e9908d224fc0fb82411e161f947f681d3002e1f7c3f08453029a20b441988bd108a1fdc42f8499013a026c00097050b4e17fc4908627036a0ffc44144539e16188ca938f8b07265a042298fda84e7188c53f95270a5614f428081f704e514063d880bf0e8e1a7435387550c3e3cc47978f412e62090431888c50fca4e8c79d8d3510d6005c22495b884e7188c53f9527013e14ac29e87550e7e1d1c3a98dd70f62019407b80bf08f61a743f28d17002e03b41838e590a023be4b98863104e539662f68bfa9a2f027c028804126f608b40b88224836302fc01f861f048218943fc81b11cb1146e26b851a82c329fc04f805100824dec311952702425a8c0b048c1918205920b0ca7f0f62018c03280f71f123e547a4824103e20584078830710d321a40b1416182c2018c03380bf0a5614f47f48fff02ca11a4460c83f1182126253fc10702124f6c68b8fa7013e5a8c7d6488f850a0a5c14c829314fe3e6206ac61f111d02fe05f980101a929fe35386970c463dc453f966a9d8f202c9f48eb783aa5d9268fc1d304b7049412d40d581aa02fc68f8f6f2d8d347e05f8fc71a3d06de30f8eb71ab9030e0db80c29d730ab49db4eb78c9e19ea733c3630e4534967a481d31e0d34867a481d71fa924fe029893e9a3f5a4c06a4d17820e0404754497d809e01347c84651830a3ef22afc1092da5035605f8fdd01aa5ef4087823d043a20ba0a2c61f1a2e05149af865d1a3d03563288fdd01aa02fc2af8ee330023dbc7708ec31dce1d1c34e87550d2e1cfc22e846508c63b541d987231da21edc1c78d248abf3b8cc008ee70c423dbcb6f98031d363b1c2af81dd08ba3b52414c7f30cf5194632880be8c6b187c9ff45a18f621d1c3aa83d28a8f0ab499b44918c461884028809f006a1d4c3aa821d043604fa0a2c61f1a42345a06ac0bf028a035424880bf12fa133c30f852b2692) (q (ReplayFast.packedGroup 6 0x139c3e48273008613dc16f990d13ae25d40a585e722f10b7ea38895b10ea139c13980790086010400d8a711cc211242d389a301da25c44d2814b085658344d082b301760b7c188901a8b4f29c422487c90b4e17cc27b8a17319a070435685e70bb129c6a38895911ba139c13989eb13ae25d40a5988d13c128c62738a031462254c97f827313d228cc534ce6514872a342ff8a7494671124a754a3184e627a43b38a3314622732519c27313d20114a1092e31442314c5014a31ac1a28844a4898c9353010c022800508664bd24c1c983029627ca331c765285916363318905056a1de43dd836d04a650e4ca2858d1c265d824a7c45313e52476213899091db010c02080472086627c8be48c184a667a2441c35b26d521be16393bd06fa0a043c697ff129d217e3298a908fc31f8429348598c2e4faa423c253301521168a1906903b2473241ac6b50fa120be10490c0905b47d41c9920e8ffb4514c6891ce8fdb116c9b547e189ca15da3b8d03b227a075489446ed830a4592320cabf14c601ec03f87d90b9616d4a3f8043230518de07588e52ffd189e16c89ba8b431dec32993ba84e701f403d807900fe09ca24bc75f1d1109cec428273011a125c531849704e61684046460981d61bf419a832f0d5a0a049aa46078c2e247443794388b4317cc52a455f8c062952275c76b288912ae3f685e6892f13ac139808d0082011cc4284970b4212ac30399010abd181e2f98a3a895709cc04684eb092e168401098850c0e28ec51985ff0c0628c45148d4b01d612acacc82810c921a04bff832f28160ac415e82c7067627cc4e08605141d181e139808d09d6125c2d098850c0e157e2f9855e8c0f13ac139808d0042621407584e526aa566414086490d025ffc197940b05620af4163833b0fde181c30a86090be64f6230ac5f313a51826129860533d22892303c5f3141116860109885145a29b42de85a12b320a04c0786490d025ffc075940b05620af4163832f13f2271c50b833b0c0b53b420d94188b4300842d084e526a916862d08a848b7b2a140208047320216862fb8a428abf17c4528449789d609cc04698850abe125c2d085a78be617b453445a1b10a09cc04684eb0abe125c3dd80210956352c2d08a4314da29c426e84830d7a169ca0d89c70b7a629c480945525aa29dca0589f88b7b0ac415a98cd142d169e5388a6d148613dc02385730cf629d42a98b828b436214139808d09d6157c2f98497804212ac0208047150a2ab455084830bd22a3c6a58a51092e42742d08aa30176266a2d0ca5109ee011c2b98ab50aa64aca2afc4f70042566437b92c50502603c66b80eb274a0cbc38f95a689d709cc046988509d626cc2f989a88a0316d473a44eb84e602342fd98850bea2a12273c37507c61dc2229c00506ea646a139d88500a2015c139845314a612649814453b10a09cc02a805100a606c422989b28933015402886ad0d420ce2139c05500a2014c139835f08a70cbc1e4845f04510d7e1af89ab0c06269a1afc6070c12291a139c05700aa014437e88e5067106c63028a8880b30444c92400b822606c2004c059001a002c004800700b60e4c0f286ed2c0506d604584a3050506ce0dc838511d9059e29e816701e2190427580a90d5d06c6264853d0ae5059e08984c90a7a5c2c2544161aba255fcb8e40e3aa420014ba440d783e205e4a9940b9963e02e42f98b2a81970e448b940b9980a027658d85f1163d026e2f38dd90bc5019e29985312565004e0008013105e3c3a009d68308c6004a00ccfad01fa3b8a009c01300021d4c3aa862301963cac094809b0002032c7958129013a004c05c80011e56004c31180671d9203f404c8f532a4e146c7a780d70b1e006206bc6232a4e02fc23d851b18f23cac033932d00821a7431080550b7a00d49de822117762b4421281ab1eb22fec17997c12f31006605f80011ec211a47b6805b00ca00fc7a88f35048200643fc88c710ca5cc406b826e8197000400980e301963d8a071c00101c50276000809d1ec6038e07f810b1d9216847a9409d8026027400080cba94a3da204ec013000202fc23d86970c461cfc04e80cb00ce3b2407e8f532a4e146c63c80e3033e5e6428a845b0fb5038e795932d04463022065c09d0002004c05cc0292d463da204ec0011e5604a400987530eaa188c04dcf6301fe042c7648f53013e019cb959527027e0b4404d80011e9e1ec47a8824100c6019407b838709ce56dc42c409bacfa5a0a033c0410c4618847af4013813a040c04d80e30b1e004c7d18f1502063eac2d280bf08d203e476780011ea603dc3a3869d00ce21540c98f33047a04a40654067820603e476780011ea603dc05f847b1dde2f945a581d901723cccb90821b0a56512a009d683013a03e400080130f62117c7644013ad06038c28d809b0b1e0004031806700ca02fc0b0845f1eca3d4479a8f6108d2169424e9787118a004cb884161ad06000422f8f0e81c70274081810500023d8c0718fa68137027404d810500023d8c08184651f4d026e04d80e583363cfa04dc09d020603e40008ec91ea6026c000851b0f623cd47b68f6100a23c3c26a80f7017e11ec30f85a91c7629c41af81cd054651840cb93d6813b039404e8eb500023a8c3a3869d0d4a1d543a6861f0c421cfc2c784af287e15249d2808b2722) (ReplayFast.packedGroup 6 0x57b21a2c0450cba577c927844904a627c20a4c1490be629f201bc149068a1fc42738a07006e094c54e40378fe2052401b87f31576265403d80430082011403f845d14fa16cc2e4914f20ea077c8fd40378fe61fc40a4839d006e0d1403d804100fe2aec27d82d514c2172c2da909089f705243f8839d157601ec022807f14fa16cc2e4925c873b05243f88345083213ec0a4839c87af059c4bf996b132100de3f88037083205241eb84fb88a6281a1ebc149006e0d141cec387276100de0a487f1006e2a721c5c36d2acd00de0a487f109ce281c0b3834505661b9c3dd86bf04a650e4303887311764b54a7684bf071605244b78043008200dc02287f308ae117422d8abb2486491c8f9914720da19941eb844d0202077c9da438b89b601040228047248a41bc390871709f6148c51c43898f7627fc54d8a5907220e2c3bc85930b2255221a2c149068a1fc40208045125e27421a2c1490fe227441a287f315750d160a48041008a0d144938a24868b1de420c81670292559c1b6843d140d0b7e2e981ce82cf059c139814913da10fc229816784e605244f681670fe227a20b3c27302ce277a115c441310d059e13989d704e605244f689e50d661b64380876d00860104022807d00fe08ac4dc844105f60cec3f789eb0d02059c3bc865d2bf6032e1c680ca845709cc0a489ed13ca094c3f7816784e6279435987010eda185c3dd8043008a011c03e807f13d61a043bc865d2bce18ac8a99265120216441c4414984e601e403e82df0e021b6435a85a711da059c40483690456277c4dc89a913ae4b8c214895b12b2503448d888513ca09cc4b68043006e011412994ed0cba197c33089eb07d605241a3834522920e7422e93fb22690d16139814b12e905260218041006e0114384906d228e490c08281488457059c4d482df04560d14c048615151617fc536461584560b7c1a298090d6a1b6419f85a711da059c9ae895b12361c242a78041008e13a4291869b319a17ec4d6434585be1ad436c822b067e169c476816726ba256c48d87090a9e0104023834513fa13a4291869b0bf663344d143458bfe27e2115c5a702ce20243ee8615138d059e47682df0d6a0d1411584e702ce1b944df41678456169c16f86b5129e16340b384e909ca28743008a1082cf0b7c2d388ed0db2260c20c8ccf12b6246c35a822b129e163450f8a130da209cc03c8041008a011c291854f0e0a1c24324865d0c960cec5118d3505fe1e1c30f86ab0d4625fc32286430296059c4d28311290a1cbc39894810c4a22224d2c043008a011c8568625216d260e36886b50082011402382fb31120cec291854f2c164d724a7c22b09ce01ec03c807d00fe27c44fb894912f1163620f86ea845709cc4f282730456139c4eb422b8b4e0d1413989b90da2276416f86b50db2010402280472f4a256c48d822b335a1c1c2a7833b072f630c291422b84e60b7c4ec97a512b223744ef88ed06da09cc03d807900fa01fcb45814b1112189411589e0868b23b416f86b504e600dc4a7896d13be276421182b529fa256c4ac940d10ea221427389d706da260c1a2834713ca163412994ed0cbe0e5c0a4839a930709cca1c89e4929f23b416f942109ce27c4c048a1e91db1d9c3b28a589013010402282c1086a59023c0c14b31191bae22487808b4f0b7c35a82730b4e1bac4ed8a0f08921e049e28419129d1bae16f85a70dd601e403f87010af21f24139807b00fa202427389d70bce23b4b45480989ce0b7c35a86d90ab2169c375947112b6246c3848767067601e403f87010af21f2440489f10bce25fc476c14b11d9202616f86b50082011422487810dca106417d46eb85be1ad413989df142611243c093c50832114c4fb45a784e617cc4f082df0be61ad436c8a55145a51c42ac895b12361c24b06833f138d157e21a82fa85bf0b7c4c1440188521b0430b825308024b54971895b10ea169c49044019176256497142df85be09cc4ef840105be271427382df14b201ec03c807d00fe4e8415986e70abe1eec03d807900fa01fca0e880912b6503437580bb09f64b544bc46eba83a256c43a855f05661b0416f82e104a627da372d3e32851169e27d82e08803139c365855f0d820b7c2d384010dca1bac1fc94252a6d1bae16f8041008a1baa200c5a70abe09cc4eb87690d961b040208045124e0d8ca1289d905fe0db415884008b4f0b7c4d2455f85be157c2738983145627142d389a584e6010402289df08921bae4938a128b4f169c35d8a588b4f27dc3b486eb2932169a375c041008e6404139877f13be28fc52d93c50c02187c3758a13302e295a4c1c2df14b925c616088a48f030adc720455f89ce157a2dec4231a81157e2de878105be09cc2af89e9284229a22afc041008e28acc80855f147d1e063ae876914091b963b489f68b7b0b7c3f98a5c85bf28c43f985bd05be1de43c08a768b7b010402389651132200ca3886e5320216f2372c4e704e6276c4f98a3325c6283cb0689c08b7b2594401876700820114a738419125e531c2fb89c285bf0b7c37285a70892139c3dd807b00860104023807f0b7a640451b8a0f13e658344e089830b8e28b4971857d0b62256478088d68b7b1f742fb8a290be616f2372c2730082011c4ed99010bee27722d3c2730082011cc86936d13b61b94c8089dc85bf))) (q (ReplayFast.packedGroup 6 0x1c1432e8a48803700dcb12827308a60c244f485530db6164403c807f0c2a13dc2b9801b01e2007c010804700fa0a0c25489e700ce0c54299827308a60c244f485530db6032c4f686c10b221da403c807f0c2a13dc2b9801b01e2010c02290f3217243ec1c987cd0c62588218ac0cb04e627b43608769008601148bf926707261f344ad891b0e0a18944f243098612154403c845304e601f418a836900fe185427b8573003603c40208395067e157c16a853520550e5636282b300f2114c139807d062a0da437484dd00fe185427b85730b22032c02180451f5245749248fa5072a0e4c48f98771256256c38487cd15610c2618a84530196273418489d08a6b010483f8311212d0c5618a853100f201fc229861509ee15cc01b801b04e603c40208021008e5894254806709fa14b4814431588a614d42c8807900fe185427b8573003609cc07880430abe0c5485c83930722441c22b9102862b14d42af845301962ac436085910ed21ee403c807f0c2a13dc2b9864106220c54321995912a61f2a321c59100863bf47d2839308b63f2a320c45301962ac4360807900fe185427b85730b224f14510898d085610d494e455f88a6032c55885910ed21ee4374807900fe185427b8573003609cc07880451efe43cca16895b31920c54930453580f201fc229861509ee15cc00d827301e201142a9830906163dfc7c190f324c21adc188831527526564494430b803601e4139861501e216440218041008a0c2c85c853505f645b4230838d22c514d622d917506224572185c59107260e44185929100824224065845d132a077c909430b8082011422b846105f50c2635b85910f721da43e585530d6e1ba426e807900fe114c30a84f70ae600dc00d827301e2007c03e895b12a6235448d87090e0a192418585351dba1254cac98fb06120a0c87d430b8aa61adc188830b1fbe656201bc6150b22114c065803704e601ec03c807d00fe27bc5628ab514a21b743dc87690d6a15dc2aa864114761374a16895b12361c242af8a27056e359c9ec4641819600dc56286b504e627bc36e8041008a011c9ae895b12361c2419d833f13a60e5e36883968c4f1da49ae4615806e588c30a8a2701962b142c88453156a1ad43b495d912b223745318a8528fe358230ac03708a6588c55a80cb158a1ad42c8876904e627bc36e855f0c2a274c4048a3b285a1564b054615819600dc562827313de6024550455f806e09cc4f7833b067e274c02080450abd181e35a99288b4f07fc10891928b2300dc504962313ea17c44fc44fb8f16503a229c7f3006e1fac531845309f610d401b87eb13a6266c55f80cb158a51fca7f895911ba623454244fb806e13ec3f58aa089f71fac27d8453006e289c1b680cb006e2b1435d87b9157e1db420c87cd12b22a143be8a630afa2162229c7f3006e114c3f58abe88a700dc22987eb00820114497803713a6032c5628429006e01ec021807f14c6172c2da947f22dd13ee01b84538fd628221ebc1df03a6413a1a2c34510bd0e761be83d281971f9c06543898cba51e2115c14b0b6a460a065c0370fde032c21f8640819700dc55087ef157e1d7c3f88ab50cba1acc13989ef0dba01f403f86810086114c504838913a608ac19d84610e0e24b445d862b01964a541c99168871309cc03c804500fa0b4419f825306d2493a033c067221e14b488643458cba193455341678f7a1a4a0a4d15b20fa077c903403782920e243f7834509ce281422086cf114a0b045118037083a264201bc16702920e243f7834508821b3c45282c11446112454d8037063e1acc35182b1310e0cec2738a050dce0e2c49d87770efe2274a628aa887130d140a4839d02ce00dc1c48149068a0cfc3f7831e87130524273834507121fbc5024389868a05241c4839d8fde273a1c4c03702920d141c4807904e601f41b4804504a61fbc1ce891d24890e760a480450fde01048368043228e106421b845d07ae077c8f943898fde2a6a1a2c149068a10dc1c486cf12e10e261ce8149068a10dc03e803700fe1e3c340877909ce059c373827300f201141b484fb0b22272c4ff8389248a109c4c44389868a05240b386e709ce1de403e803700fe1e3c3408437073a01e4139836909f616444ff87631396010c02385a722b23e6c1c4927c8b4f010c02082d9072640e22c8c041008a1d7c359865d249e57ec8429283071a189a27dc079006e09cc03e83690292139c0b38045152e280c4e6950504a613ec923844d13610e760a48345086e01f401b807f0f1e1a04273816700820114023833b04560e7454b8a03139a541412984fb1362113465882d720e113ee01b81c114850e760a4833b04560d1421b807d006e01fc3c7868109ce059c19f89cb137654141ce844d134207044e385ff13910e7632e875f0ef20114023981319620e34931434580fa00dc03f81490f1e1a043bc84e702ce010c022839d068a0cec19f822b139626fc4dd875f0cba11241c59557071a0e3c8a9439d8ef200dc0b38a2114060e2c20e898c868b05243bc84e702ce0d14220839d143e27fc1c5841d13110e7603e803700fe1e3c340877902ce1b9c021875f0d661974aef87072bf6112449689f11176032c3154345806e059c139807900fa0da41a289cb1cb626fa1a2c07d006e01fc3c7868102ce0d1450f89ff0892) (q (ReplayFast.packedGroup 6 0x1ccc7cf8f9b07fa173a2a0c6dd067e1adc2ac85e90bda1c2449588cd0a826302033c92f0bda17a42f784f11ca22fe427584a509461bd4323878d318a14dc04683e704f61914caf83cb0c920aac1538d13139a0df40338e431aa6319419f86048a6f681497e80e7139913c65fc84eb094a128c3c686f5318a14dc278942f0c8e039c4f7808c89e314dc5fc84eb094a128c3c686f5318a13c4336808d02de681411c8773139919b62b496968a8302ec5b240cfae72033a29bc27b0ce2642a278c4eb094a128c3c686f5318a14dc2a084f1139a19b4bed9a05134919b66cb86490cda395472181471c0513ae3c686f5318a638ca9c8da7054226b4275866d0cde395472188db1b2e137c35e84ed139a27c4c139a0513a527c629c856925fa023235ec8db1b2e1af43af86491b4e15342a180e10a9e0234afa847b08f227ba275d8e30dea54e41508da70f1a631427584e50c8e150c26b808d02de1734d028239139a0df403c822489d7380c6cb98e30dea54e415086491b4e374c3c698c50afe27c407089f30a8613b44e69a05011a19cc27549f389ae15e24f8c54d0a8a268426b8171277215e24d6c6f51ba6638c3c698c50b9a15ec70189f10a9a15144d6847709ca135c0b88d97044627ccbf049f18dea1e34c628e030eae15ecc719539054203844f8854309ca365c4f98e510ab26814046867309b2228c2f092be93e7192433684eb914613ac72149f181c2638c37a953905421e34c6284d7340a0232497c5ef0bda17a472593f519861e3437a98c52b324b1414084a517f2182407597ff125e152416489b913df2734d0247ff809a1ffc493479b8ebe58143cd40218d8210b401092da93db5ae4a8b904093d708ec11c808c93d30cfcc2c49e781a2034c01494f093cb1e8407149e18b2e1dbc2be98aa93bf02840e34573899e15ca49fc20702f625d4bae93208037006c49f49dd80363aaa0dec01b0379124600d84908f5b006c3d649db803660da4ecc01b2689275e00d99fc93a7006ccf249d1803653424e7c01b2711273600d956e9397006c98049c9803665324e3c01b3069271600d96389387006c9d7437b80360dea4e0c01b27c126fe00d97de9377006cbe841cd803607324aac01b12a926e600d9308936f006cb36435980360d624d8c01b279926b600d93809353006c96449638036258a4d2c01b27a9268e00d92ce9343006c9cb499b80364e124ccc01b26f5251e00d8946932b006c992499180364c5a01ac01b0069023600d808c87eb006c1fa498d8f8e1f140e5498985120a5487a498385ae0b4c83946f38df61bcc141497f803613549e5497582f6058a4b8c51109252226002888881af04a406b44018f721002190c005064125be3a780e292db1f1ca5141b789ae06da302c2b50c09253e0c68f8e89ff1b0c27f493b8ed24b0a323c4e50c8d24be37e8cd691fb1d7447e43998ede0e622a9c1250aa50d16089834480b30c9402c400985b20022493c2872f2d24763c597b6921703e4cfc48ed800a52aa46ac0052a7d0ec600283b0876f00141db43b3800a0eca3bac0050ee9234e10d963a914b0014b47489d86ae09e419742dd8d220b72444c3752d59221e00296f690ef0a3cb8b48738ef6589a42fc005258d20262da99b68edb1eeccd5439986da0e62398c7692ff11ca634c991e8e0f1de4aab400382fa000a374c03f28dd1b9600295e88d270af49e346818036136415593e68ccb0eaccf9447188e25cda330c63f287d190e00283b88c830bbc8dc427389fa09ca318cd2b28d231fc5c5996f1cfd18562168429162d16761e983cb027260b22cbc76f2a35164600d81c50d4213bc9c5455f94a617e44db4161848205822a9c1db26990ed600283b48a6b14d42da85af17e914d65f085b317cd03cea1d80f301de15dc2b880a90de25f4a294c5f70bd63002273c01b1ac9137601c8ec688a70a3c186979687db00e4082880c872f0a941d3961f2b5d0e5625d803f0212061440543458a7a03ba18ac3ed2ab90c2e04280830cfd0c261e494e307990b8626a8f1a84e7040475b425b807600e481940e3832e038a0b2c77d0b665852065c3df00ff5d740b4407d8d720acc19f82da80f73864129876d0d7e0db415a841b00f653b4443890112164bfc43b840705c207645ab407b80f6386435f82d11c5a0fe4532899908360ad41b682530eda1afc4ad895912a6503443a888525fe4b5416d8e1305c24e3c1cd8407097e0a540ec818104b501ee3f787f1288101e60168031039d019e36882c3018e0bfa01bc1d5006d011e0be8164808b1674394859680870b1c19840418036014ca014037807204049ee401b89ce006a010c87512b61f4200fd0e1062e47fa00dc07900fe185422980370aee011c020801b0042007c51a4021804201e403f861508a600dc2bb87e90036164406582730082011402386db00862aec4f58a370ed21ad42aa87cb12b6246c54d870930120cec1cb89ce808700dc3f4802100ce010c22996250689019e03c807f0c2a114c2bb80cb04e601ec02286b50d7227b44e88555061629842e585b524d1010e2c887630042032c02199bb125a24143c88a7c8087234c3e5402180f201fc30a8453006e15dc00d8041008e28a400fc5290cf1006e01b86150b22114c06582730036293c4ee8a4b0ed21b0436e87e9149a1564a16895b1236) (ReplayFast.packedGroup 6 0x84c8c44a8f8bda2d62546c1cf16e200d2545c9810846265a322c6452a292a164ee896c8c8b128c13f808d0c8a0ab41e54a7f800a187c3c6958a89cf066408e84e68b7b0ad42de439f800a0e7a53ec6c31cb929de122826094eb060c0c38189227529c6014817101d902b605380ad066929b601d96e094d30464267976a89a7135cab6446f84864d1c02a84d326660bc44cd846e94c704d4c164a61ab9a587252ec19b0b85296e3dc993089f3021c27c4a5794ae232252cd12b238a077c8294a5791c2165a499c2b30ab224ca372c6e50bda17cc62c4a559aa629462f48d5a949f07640ea913e949b04440464a4b80a601541e44a498c9257ba521c0550542023251fc22f03465adc1d249ad884226b2515c76b25e6618a4c1c983145528ee2f685f31a1127e668a85e91a2518062ff86011675274e4e990652436079489f49d393f207844e94a398ab215445a14a378ed618aa51ac2d9146318943de4a2d810a022c1b44a2ba4b60b548474a2985aa424203dcd0718ae01ec6a24a27944e17ec2fa85ef1c71289e5138c010bd22fe2513c5f30bda2fb2512c5f90bea373a511ca2117be17c45fc4a218bf617dc2f98bd2943f4fd49f84a1da45a18949114a17a42247e41c8913e942717dc2f685fb17a92846ba5974d039d283e045979c9213120c48488e1008919ae31284bf0cd52826641844d1751281e2238c8a940b1bbcb274a03883a0e2a4fbd6ef13ed27fe92c928f072245aa3dec7bd18e617cc62d49fd8ba607224fcce1b22d527deacd93330b3d27d6224873093e30de413147bd98b61fac3f38c710fd231bc63685b326ce58946354405856e1124202459f86ea0f941da457f8c9653b21c2c77d12222414a7286330b3e1e5216ec42718710b2eca382cb0fce341c68e82cb0fce10dc96b8c8b05ba34543de857f0ed61fc43f78d291a5616d44f8877b00cd06e61c281b9082127c632e96150d66551c4a5836b123653a44f48c2e8f2f1d7c45d89050c561e5c12783d50761274e89f81e32079273e89b81e3206d18c635b85590e190b2e3f7960d05ba1f9c4e786311cbe2dbc707814b070e10dc96f82cb330665c2318c7e70c6216142bf8e028c631f9c3188e190c62274a4ead5f30a05274e4e787e7086e4b5c65a8b57084e1fc4713944128f11e6e241943d29a918c64e784370fce4b7c165838704ce274c3de99830c6216d403386bf04a6185c3b7877b0c9a64fc3cd89011212205447093fc93a70e1c73f85b533062de4213814b0b8245ba4e7c7e705ba1b9663485e918c90b76b0687ef086e1fc416e87e70dca2d5c70c8e2718ae5104213947925ae32d2372c7ef0fce10dc37287f105ba274c96b89ce93a70e1c5748c7b18e631fc4ea814b0cba268c0e09699172e08ac8c3822f2eea066c8a249cf870e273c977969913a6052c213917093a72de45c38b8b15de1afcc2349cf93a627c45bc89cf170d27c60a58427017645c44f3909293a72cdc6d18dab1b5e327c21383888dcb1f9c37285df05ba10dc3f887d52c1a3624713855916ae005c62b80bb084e274c4f78cb5314a58442b7908e93df0acc49949d385620b1c4998cb48dcb177c3f386e52a0a07046cb85f5179d1b9616e89d30dca1f9c21b87f10fde0c7c2ac92df2c1a4b5c1588c7f13e23372372c9d30dca10dc3f8878f05ba1f9c73d92df2c1a4b5c2ac82b113de33444f8c4271265274e37287e716f11b962ef87e70dca2cdc3f387f1170e1fbc4e7d8f317151b962ef82dd0fce1b94b0689cf18891b96b0682dd07ee1fc43f387ef13dd0b763f386e505ba651c68346e58fce1fc4ca38d2885bb1f9c3f782dd328e34aa16ec7e705ba651c58b42ddac1a274c3f398f31a3a274c3f387ef31e615642da87f1180e530c372824f13de02ec16e88f90c2608bc60542dd8d6e234443a891b0a061a2c16e8cd093df315c6398c7b31e631fa4e9c7e713a6651c67849d3886e5f12372c437331a1b924e7c4372f8a0b4497c80d10fce0e1c213825313a6099cc058a3d139e070c0ae92eb1b11274e16592de935b1b3436789ad2f321f5495349ad8faa424a437c6f7058e0a049de886f307e029c19c49a5811252b2497c2a7055a0ed2474c6b70ab266e2434d3550d5a268413e97fe90b30db442c483d8be61af62f68e3689d70a042754671aaa2346c3b78e148463049411842e982320ba4b9c97948cdf012caac84b72899143634c86a10a1a5ce4bb94605aece13f4ad44591858e4ef424c85908a830dd41d84011851220f441380d9001e004443444f1832e5da2275c6f52a721294075833905920b144e6803502e253e20d7c4c90a7a5f5a033c0672c4a019c2f585e90f16586c6e340678bda17a40338e4a82cf0a6cc5e4067a7ea1e3449785ed0bde17a437a8bf909d6128c25284f11ca21b740338d970ab21adc2a08c652c1a354c15b81af1cae059c322995f0c92344c38293732bb1059eb068d530f1a1bd4c6285371362365c2e6827f04f60234070823b045205c41df803508ce031420c843d16ca4b942f281671ece3aec0ef8f04835f17a42f68c652c1a354c3c686f5318a17bc5fc84a50a6e128c4d88d970d6e156426f8a83150e173422087ef1caa18140d7892b0e0a19749ef41af89be1ef447488cd123e6304399861b0c3a173cc2f80930f6a06bcc6e46058f7a1c2449588e9123e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5934a4194268fa71f4c77fc7a90fe9374e77e8eff0e06374c8c081df21453cee01d941e9e670474b914f318d661ae43de415782ae0f32134c9f104d13cbe85e902f03b2436a209d2f72922104a755ceab03ee07f48c64da18226519a68ccd191b413c36b5295bc9d8f3b1c95e4f018142072cbdf81c69dff3c049204c059e1a622a385cc050e153b1e29991149d333a648978eff23953a6674c8eff03aa40fa74cce99228139667638e589e1f3c3c9134f2997662e3c2118ba887af0f5c89c4ec79d8e455c1c69146980b041c602413f80a2572c04f813e9e4307640ed90929d771b441804c5b8da20afc17f4bd597aa316a3ffc2410ffd004607e80109d6f3aec75b92209e3b075485145c980ee01cc2e44f1b852a4ed254bc7ef0bcd1ff654b87fc9e2b47b48c081d324713c4e8c090a303b247b2788c7712922570a787d09703be45d2786c20103fa4342008c17b00213c0e1bf82492ab93aee75d909303aa478a75dc1d71d753c068c381df214d3bf677e920c9d87566459643d79d860f5c0ea90389dff074c0ef90569d133a2485e4efda106077c8af4ef9862243ba28fc6970d4a147a777c6970d4a149a4f8c3b313e20eba773c93f25013b761ba83b29daf5934a4183ca9dab0afc4ec413f8eaa1d4c09f4ed1857e251a767c1db239d3b364df83b29d971fa42e04ec79cb20e4c1c7924286f30de41da4ec5809e012c8cd46f384861bca6e9cdd324712a5ea18913303aa410a44bd14103ca419a3b8c8970ee22a5c82691249d870f5c8934a4d83c2078c81f42ab8556293275dc1e320b53ade83581dd239d3ad682581df2245030e06193429d632e24593841f16253aae8d0922b040e473a754c30d0622437a753c02b04c93a8634b86a706050bd683381dd23950b9617282f50d5d3a7e05a92e49b3b45b40e991de9ad31a646b44cb18d2a654a49bcd9d19624512316c763126e18b26ced87903c607848214cb1b0e241aa5bec65d0ca63672596c70116f92aa66588aa894731c0451c855516592df6b598b7c9d3b132c2564e9b85ce52a274cc1d920cd3a260ef902e9ceb0dd41da4e738c2e186473b4e5d8d661d7cb029614855f292c157808c9cb3491493a839122b12e465c8841f172920b6416913522760e3489e4da59cb236948b6839124b5396e8758533246539666d2838f071a4532621c6b50d72310a720c6b52c42385270dca17042e505c86e4e158ed2333a709c18527653696929916307264a42548c04f009a012487c42edaac20a8c17694830eb1091e13282471b490eee1dd87590d4e2a4268bcd171c252aa6554911902f644ea63bc65d18ed345e0838d169c27345c085810320cd377601d803d007240d26ecd207042a464a54fcc79153e1ef251ac0bf05f63aa47ce8fb1146a3dc2548c335272120be548882e98031e2c18440db8132036a09fc13f133104363c59623021a027c6004dd3a41a1c0c9204bd5820e2f5262dcc5b17a932c60bf8cb098b7042c62d4da58c461d626bcc2910532493a6b3c2d30f79359690287032431054e148839102a5350642d825897a7012c5e94a1d943a47e268fc055053a023268dcd1b234a0e4c8d6482d905a0e3c1c891f69a370e3c1c891a697a701248604aad85322f4a376ca750dd92aa60c0817f02ee4652549caad155129360288a4c95232a4454981ff03f642fa68bcd170202042483f4d17a0c204149044cd793424c0a385c70b21c203e48304ccb9996345c66b4bc18ab215545e04d17820a03fc80e4cd7a0ce03e48754ccb8202042407d902a996306140bc911a97ab5504a9e91008e1b133c5ea470b820203ec81046838e1a1a0c3854c738d6a1d747f04bd582322f523f0c7e10af130ee2ac8c3a98e30a540c08c6a98df0a540a94c6d8dee63125f6c17f17d9054e0c0815307c10cce1649443066531aea67834898b703f487544c780ae131c0464a3185aa28c2602c0fd02064072600d4c901e12fee1f987f497db060c0bb919e81b7036c4118fe697cf05e40c3912097ab5d2cbd04bd3898a5bb205ed78d02e5001e9f4800701792eee1868311215d2e0e08c8578927f04a449f4a3b8d9267ba0dac7c10f8a06d451d85e31ed52dc615b8686916f115c1e648338be612162f48b6e801b05fcad88d1f1066003445b848494771f143e085e316e127e651d89f896e3183c8044abf8ea21d141e641b5836a1f143e186a90d3e182c50f8b7103362afa5b8c7c50f82178c80a4ad183365da255fd3570b85117e22f83b12a4e0bbc0159770853f1f143e085e2836b06d42f985ed0f8a1f0c35487c7144e287cb2d93a51fc632da0dac7c30ea21d14354869f27e6150c2a4810f157e4e9410e83cd07a6066414f89950f5a26440da84c7200a40341218ff31e423e14562c6251c852afe3e287c3144d0dbe2f7836e95771a5c3528522956b2ad493b828f24a92ad6148829524992ac65588ab5052e0a249394ab5956249b4146927895630a2c14c829524e12ab6146829924012aa6901828b24312a9e1c7839324a12a8e0c887ac94030a44bc5449f8b4a5c7c2a5849e911b0a44b87888b111a20e442d8a0102c52a866738d130892321254ece652545225e3b881e3112d2a6e18f85590aaa35e254bc1db03ba40ca3b8d0510ee12a4e8c591c503f24362008c30f00212a460fb882f952208344174a91a1a6) (ReplayFast.packedGroup 6 0x175423087410fb61a5434d86b107c6325483985d50b1215ec2a79631091e0ebc05689d930362cb4cd687df0be624b458f8b5b10b22c22056ca63038e029c05685a715923e8c41842e98d0609a46f586cf0e82118417448bb8aca15841fa468384d20fac77c448f96562ba420d8b16875f2b8c59243578e765ed2134d04f06ae15ac839846704d23c04c2583af091e03ac98197c50992569a247c56f2cbe1b342678526875f5f144b1426986ae119c2b58f011206612c3f797f1067641cc2a7988115a609a47b383af13e6123c7618683125a22ec81a90798be617ec567503596f22ba4a768b16891f258c516848e9e030d5c2b5907319d3662c6f54ad3aad65a64ce789a493e740d4569435786ae413a1b0cb8d0c2a2ba21abc3610ad6119c3fa878720ea0d5c0df981913b22734ca7435788ce15ac1b087f520ea0d5c96b811f13e63c0434a869b19d2135cb30867b258a0a0429e8338a0eb047cbf1836931960a7418a4ce999d241ce27484ef0add0d861b0904ea0df107469d43618ad61fd41b08466a03f3df467684251a590d861b0960d13e613a43688f010baa577470f89b89e0313a478085d50a4e11c4aee49f38ade27cc2778ce9abba17523cfc7a70f3e1d625c2cce916222e1420f8b249fdf0464ab94ef98ad61fd2490c08533c1025e7f7901e812b025c04a89209d9b0014ac5448f8d9a123c2934cb39966420416c924a99670b5c16990748b4f14d45608ef90b4d3256958860d24552bbe71685af1cad2ab60c48aac95832b042da85af197d2b0665985b31959268e3b387650ed2340a4b1ca2d2b4d255696b8aee8ad715ac4d1890383862554970456b8ad6413a335d9ed2c95180e0f091828aeb0f8c444424b894e0b3c12583b08ad715d49c685750ad615b436484e90f8a60642ea870f04221624bee8035057e5eb424796fe8aeb1fc43e28575158219acc0c85d920a6175c27a87410e92180cba489631d9e240a4b1c6cb06c635a46588962958315d4c5a4903992a240c6af45758aea19acab587f10f8a606482987150e1e5f743018937158232561f18ecc9583240c7be8b16920717cc2fb8b3a8c072b04b3745758ace1bbc27787c53032175438a871b04221d5c3a485892fba240c01a8245049215d430143e787d20f9c0464c27885a309a580c42308522c02644d2b1255e18449154ba5974a2ef42268c94974b112c5d242e98f8a175482786a105d2565a57ecafd19123252836d6fd01425b3242cc7bf10b141a655c89f29147228c70190678b6616bc7154ed58f8a13bc76a902aa0c30b1418d5053a55618349105051a556488430892a6a09f413c306860f257d413e91e860b247119ae044957885270a4c335504d857e00d2174c2e91ad140fe0979968a0731f149d649038f8a13bcc5a86ef0baa04f4cb440db81f6036a41ec83d1cae17a448150378d82163277ccfa31df248aa81ac5fb170d40ce08999dc84231c3c108502b8d964e620dec6a70eaa06f49d140a5ae560344bcc80a50a9140a67b581d51d7d3ad675a91a09d133a24877501f9b5615446f74d199a320c34188901e9a3334648135025a04a0c3418890d4a04b436418791d497772eec8aa830f21694086015982301e103ce08980f284231c54357420b841608448c650178d86405a80dc6c306da405e15a8686a02b1bbc2a6500da01a4834081906aa01b041c0809082a01344dc186913ea00b065cbf44731888e1cc21e6c8570799400602880570a893ff613f80349f1f3e3c9034ffb8ad202327fcc6c932213fde01599889fe706843434bcb979615445ec432986524cfa7f7c5590aaa35ea7f6c6b50dd53fa635a960b10693f9e10690e69fc707dc7a64f5d88d212cc24e4f3d8bba13d44e44ab185260a6455883b924853cb642994229bb70e1c13349b59e7a3cb41078f5c935f26d46ed89ae9fc32b342fd8b489fbf04d4a864fdd939a0f32509c5ef0bf62dba294c52914262f7a2cec7570b39125e3bd8496944b61b4c3946ed82fe1bb2500c18114010b7e2fd8a24815f02bc16f466d8dde19b24f4c6b913d13f3635a99ba9f8f0a1ca9a41d1843e07420a8c17702a13c3608a8f0c9f771e2ca834d79852a35e25f3c1931bc91aa60bf8be68a1b1aa42864fa9850e5fb246dc6ef11b525be3a4896e8de70a6c379485d807a2172606c44b1819137608084dc8a031d842804fa78dae4dda79ec1f704063cf26b2cf091aca3daa7d2d86f040607f48df45a7a1fe169c86281fb21c13e8e0fe8201219d3e860ea8ebc9f3f07dc10090da86df284c1b74f9db0fe481a7cbc7d10ece652a797cf130a623cba06ec31101fa03749fc83489f271f1ca694f91a08a0b548c74f8fa0ca0b548fc46558caa203a7c2ccb50be632b268cc30f20f1240e41e8e6e91cb1d443aa80e28c57240c3154603af362394126460185ee4c4c04182628bfb17f43008b3d0c062d622fecb6516de17f45a44ab3a7be17cc5594b7d96fa34627c1d5692d965d54b9584e529b53dfe310861f0d4a1a74d0643318d2a1a6c1984f79939a63c20a7c17f029d35960e98f4a951f35949094833951e20cc5b24a8f90662a3a767cf791d9e45140eb91329d9f3de40f08ece9ef345c491081d323c53dc607d810120493dbe7eb81d71e9509a615182689ecf46e449b4f5fa2e2459c1c691509e8f05fc8b34f418546)) (q (ReplayFast.packedGroup 6 0x38b43df836d14ad050e48888591a52348c0a18d1ca27b212c89e947b03d5451e42c8d2d1a0e6384691513d909625640f5883528a1216646e85971a8a3864710878310b1295e3b78a569cbb3974965513bab32381a89cc475095d44de90691d903aa420a895d2173132459a894d167242e077c8454a2b9c4e36ac5158e7a814b1bbcb95942f0149449e05d8d9aa21b13ac4f18ffca20f1d743b48d0e9ffb1e34c71973d094a3ff2552c42b085a30a2464caa525c630f2342c95d0ed251cc34288c88b3f636c2cf4c41aa46540ca7b8c40a19f34b42138c809ef334442138c629e0b1bdc19a4e5d9a4624ec7464db180f257da46cc65d1cb91c9e2d888d91e0a548480744098356137c20487270b9d307e60f854298db08649cd4277919e27643ab8277079530b620e8421185919ce251867331c51cd64e589468b0b1e1433a90ce87cf128c1f387348a6f06ac72b8db11a5a1df42c291071efa4432276c75d0f290fa63c683e90a6e387c97e873509da11e2322c6f50f1a162c277864521fe1924cd6854f0a86593c60fc4a30e6a03841f344eb8f1a13aa31bc6d70ca662ec319826b092a18da475c95306da06ac97f99348c8b08940b795630b0e1bd43c6858b2ac6089c3ab858901ce0384322803491cf1de4501473581c2039c3c684a5094614dc7bc827b01191cce60f88e706da3432396c26b2b3513ae63684ea8b9f1ccc396873511d6173a890c2ff088944063bc990c990f0db4880462d86da18b21fdc3fb1c85239e2128c1f11ce559c3b48c86983f109435a936f0dd625944018c1e9187230c334510182962362671c42b084a338a4fbc3eb2bb644044fb5115b2024c4446d50e9892a153c2779a109927112487449dd8d960b0498392f706c610d488a8300893310ec97041b393ba06cc9d38c930931446e50f85e3100944562f296d932ee2b8a887c65d29d926a64d49378893313d42798499006927160e08af3138921a62758868a21b0db43b188eb8f7e23aa883c58530bd23be364942f11de236a1d7c35b01d6659c44e92fd075d31ce3298c72880b1124cbd840495731da452d467b957219ec4c884d70a89440e4e59562a20310f444450ffae7a638c13f84a5139543ee1ba83d2a1f34ccc73a4937ac7e24da78ed2391e3a47b2692cd251ed140f6b728f589f2f052c7cb4a5987d6292a527ca59149e41940e9903ca1eb177c9c650d18ea61d1c86850f3ae121784ab997231ba543a6c8692dd0809437650793050b861eb4cfd4d19a8663bf41888e8897772eec0ef8d18a1ab5d543fe41438c96050a868c755136e375a867c27b2e79431614a80dc939327249cd4d79913a0232558cd791562495c1479278a17f4e8c22246998f8a1a6435084e930b942f610491c5042a462285cc78b0fd6586c6a150b79b6616d46e550ad94963f7219bc0f9066d3fee3548bed2285154e01d94a70aa5229601c829505ae3fea122c24511492ac614b8ab0957702fc23d8aba96eb42b42da8b74a15f0a941e450adb36a38a281dc03b007240ea853cdbd0b6636ca84ec2a504c1425e3aa8451076d32ce41686111b49082e659820a9a87022404085769a0b350c2d98d3e841735f42da8d92840b082c88591bf040a4792105c20b21b6081c8674a9b953616d42d98dfd0aaa36ca5e5cbcb0b6a16bc6874bcb99fe16cc6824bc197822f2a844c2bd2ce13fee0858ffb0ab24d92842c73f0e8e1eda81ace270b5e3942292c2450a491c4ea1d87190e265f324cac9952f353ca65c88f289ff7042c14a92d888e751f423996fe9e075f743578f0300693e8e3c38ecc9ed70f243c3939b14861d0c3db4f01868a00b4bc44ef9861a0a24a2f4ec38a2a06d4ae14debac9e558c2a286f50b0e5dfcaee42098412083c8cc4cb38b6616bc6c241f3809e012487440db83e6036a637c7c509de3b4481540cf822e0b940674b919722106c2148bbc95c702b4569d0110c1a3da21bdc37b07652b261ba96ef076528a62128fec93e70f8c12e854092070f8ccb18540907b1c5c233425184a2119a341c7872f4d180e20f8fec86971da41b68686815b02b41a58a271066625476745678b5e2d821a5d04f06961fc4056856715a61a0a2b3d04f20a60d2c3f780ad0232159cbd68deb2b2a1d0c30147738ee62d4a301c83313f2180c20e88a3293a596a3b9c5b31695142e08c850b2f310fc6659925d145249fa1a5c0ad07e21dcc827834b0e421fd4513890303164cec41e434b8ee60fc405684670696240e7678832907b05bc4dc9350906320c488b450ba922142a3b9c3f1015a145e1128a2687e302b41f8904f0a2e20ccb7789368a2f04d4050984b2c1a073a1f8c0ad0a2e04bc829904f07e220cc5138a1f107a1dcc11484e50a7e10b40e793290dc90fc60568517209e0fc450f4567825e0284c2581cf29265a621f8c3f12c7a2694ab543f1a63e2fec1f885670ad24cda28bc0ad0a2e1a0e49b88328a2f413c82980ad1fde612c28b88330c06289c50f860d04521a0c7b597269063445430890ee8c07180c91e47dbacb62952341c56308ce22ec3fa45a7a5161834906456ba14a183483540c38202030a247c38f0b2631ba1d7c5671ff50ba65948b1508362b9a134d7c1261502b682780ad0ad641cc2ec40ad84d202b4174904f3096619c49b40ad9206413c17486830fde09a42b5907320a6) (q (ReplayFast.packedGroup 6 0xb942f68d0885cb1af4313895325fe17b465b8a331a8d08ee045807907f258340648a9d0d7a27e436c88c912b6246c11d936b067666bc172423b919208ec172c5ed1b1508ee4ad88750bda3164ccc8cb6819317cc03c408b80f2022c3f799b30342070422280c90be608fc36c8c43047630a46888ce7154216f211fcc5f197a393c53e8d4c8477310c11d8c631ef236544998cc0847710ac3b488c912b621d411d836d0dd61a1c15a8c20847730cc6979997192103266a598b109920322045c7ef0115088616081c12c1210ec3ab8414811701e4cd981c13346022c2f98d111a1a339c5148c84811701e4cd981c1334617cc0458d511b2a393c6608a81083a1b642248a03056e1ddca1b87e321fe24a4524408b80f266cc0e085f3334653044a992ff0116069e65e8a331a99022ea60895325fe256c48d99a3037e06ec0458a33193657bc324910d1976192c65c408ba982256c48d81bf037607046978a1b2bde19247fe8d350c96352203cc7f300f21fbc070808b0476069c72b8d131c72319472892e312a64bfc1108cc325ae354c1b68cc484771fbc22281a71cae344c6328e5104421fb46614221b012390a0d3c5e90fde39bc6348d151c724b8c4ac88dd0b2e383a098d0932f324a9a073c5e9224e31a2070d0cf0c2a10ac61740c78bca645c0d38224811701e400b87c509de1fbc4e284451abe1fcc0458d531cae344c632836d056a1da43618687034266cc2ee98b50b12161c0ae80c726aa0212045c7ef138a111404580eb0dfa352cc5880570992032432392fd1af10326bf095a704a1022e3f789c51abe11143c383eb01920374042969901c2022c516830904320942070c3eb01c208ec11c8ff114ba3daa070c3eb0fde09447a084f90b8641d4aa7954d1966341a042c0dd07d6292c3f784ef0f8a17743a087571c3e509c9cd80e1010a022c516856105060944ae389d71bd503863c3943f0b864d445218565304d03761f58a4b0fde1bd433985850c8e27ac1b4825081931fbc4e28d5f088a1cdccd940c78e921bd433998c50c8e0fd478887490e8229744f586750f6d01e63f787f32c1a407c06399a300f2354c72b8d131c72330c72882b70d6a0db43b481ab0d0d01e6b06901f018e01e4a98901f1ce603243ad883512b221644fc40c98bd239aa056c6b30c5501e6b06901f018e0fac5258787002e1bd4339858513d601e412889b1340a1d441c0837f13420b942f180ad126e3ada03cd60d203e031c2c2867307d61e1c22d85e301ba292c4f582d10a5607bc064969900f2039c0508efd225250cc8628e8880f301e452581cf02e23f72064c9eb01c2057c04680c90ff903860b7822481bb583480f80c7334609dc00b82d12c1a407c063878707d619cc2c2845b0bc60374b4c95a303421bd4249964701c239ac81a8a2a81c3116c2c283eb149619cc4f5852b03de04c450880e1047e3fbc68c413187d6292c1f440dd949627ac29581ef0262170c0af808d0ffa44acc2980e117060a5406e4131b40a05bc3a18751044204c486a42778bd2332211fc5e508b6115c55a80dd0f5e4c1487940dd9062322406e952e83535d540d3d2e50ff9031eb0680c71aa6344c3f999a319860adc72b876906da1efc5448a83150e13bc2e6852b1ca21ad441a868712a606840d481a70f0e66cc2ee84f7016215ec2c38e03128e520431d823f1c965f1c23584e2818f1fcc063414380a2015c80a40c7ac1a031a058c0e70161031e13b80c70cf61cdc36883eb149606fc0dd84ef0f8a005c739875b13461f3c4ac836b3032233c4e68f030af6509c36a826b02850dae39b83eb149619ec0df81bb334617441f7836b06fe18ca3adce2d1d1a15f43c18a5687df5a641f58a4b0f0e06fc3e2801707de509ccfa8c6d07721ea412889b10ac255346598ccc8e6f0fac3c381bf0bce1384c0c87571c3e42b4636821f21ba414a33dc1bf002e1bd43c298c5139643fc1f587af0bce02b4c0c89cd18d9031e27787c5002e66cc2ee86d10af61d5c3a485890b0e057431d80c7057e3972063c4ef0bba161c36898b5018e1dc4232830115e60b0c39a40c789de14540639001128d18ee36884ef0f8a1bd499398c505860afc39a427788ba162c8a4867b0f0e272c0df863b3032233c4e6874104ed18eecd1845d0b16452433d89cb037e06ec0d085d10c760dac1bf86331ae2337c71699350afa451c44d4633834247044d186331ad62dc466c463b88b611748a485d13346162c33d878713965a640df81bb08ae13bc3e2801733ea1e7ca1388b70eb61f4c13583b9043e18ec39b8e9328a22bbc12f91848e6f1f3c4ac88dd0e6e34a42cb8e268e6f4704319873710b2050c36e8c8a8c771b440d080170066316c78180b30a2a1b5489e85450286244424a872f0afa18ec71049cb8da206fc0dd84ef0f8a1bd499382bf13b2272c2e884a5151a143c2a1463383421f444ad8953281a244c97f8cd10eca33543c186d70c9618ccaf0849508f62a3266acd35326a3352668cd63326a334233dc45d22923a6c2f384e10e821d5c3a4827788ba162c22b83ef116e09dc10f867b21ba4d4274dc58b09de1f1400b86f51d36179c4ec82bf303545262c584ef0f8a005ccd985dd044e1b442bd87570b0e039c39a82bf264e397635786d5284e09ac739814312b239743c18a5723821f4252bcd711a5a) (ReplayFast.packedGroup 6 0x63cc3de40dd9b5e38ac63f83f71cfd02c607089c5088a02562e085e720ce4aaa045c08b0fe2037404586ef00f20d8ccd1809526b23fe432481ed044217cc058910704ee339c642894919fd09dea60895912a6241497f82770ef21e549dd8ac11406341213bcd4f146632fa0f6c1bd27250256cd181ed012a08862f9839a812b4bdc21a906d012907b627799b3028626dc0f641a99a9e394c6c99037197d037604587f1002e022c03c83633346025480f80dd1ff219240d482211cae344c6a98cc31c7223aca604221a03e08846968d2b2a061df42d9875d2c51088680f823f0efa16cc3b18795128a200c3e785e91cdd06a62b19359002e40e450285c111460b0c63789cb04364454175954c81bb005c04a901f3346037472b8d131b2e354c66191070d820db415b8687034206accd98e3881bb005c04a99a306c608841b5901f04ee03742f286ef29821da44ac895312ba241497f8807047e16cc3c88649237a153c3098a55045a0db4c9a81a1044a06a41134221802e13bc0a181ed8bce3b5204ac6ef0f8e0b049c989dd086a6504ba38e628117088404a84e500f207b404594db0be658341cdc9f90bda08ca1c2cd4f140632fa119cd47196e239c71a408b83da088403c960d334617cc045823284430254272807903da583404294db044239546898e391aa6330c3b181ab083a0db4c9a82399146380c44d99cb1c010886220952d06d654c445185c114aa1efc20e836d1f9e08fc3be873913c222847078cb5035664d20f6c09500f21fd4064c4412f89025603c8095019207b4cd185f3044208ce18f8d0d0ef20d02110d65b13f2107411087791406554a110ce351b2632fc35b840883db1fd4367843b0bc25f0ca7440c9812a01e43e284ef03da0324367819f29b617042f982211a1e343467789fb15422f2c67f85590d6e21cc68582332559088627794db03da08843bc8239068335345018cbc847311043bc85c109de536c0cf86cf0f8a08e420e8a031936278c5608cad0ab21adc9528873046632ea11cc19f0d9e07b427787c51a5e286c69f85590d6e21cc11c8d34844313bca6d819f0d9e07b43e2831f1a9e364c53c8cbf083a1564501844908821dfc7238233253903260f6809500f266cc0d081bb037e668c2f980c91a1e34446738aa10ef21cca064c2210ef203246a68b85192632f2064c0c91b2a326c3018d2e81931b642ac80c9083a10146608fa71c8232ec324910c81931b6450d8d5108563e9c0648e4084430c7c6a78e530c0632fa0f6c221038266ca04ac079012a02140f699a3068239546898e391ca2365c6a98cc30ec610741b681ab09be1adc15b86dd0b9e5b021a0c34106d717a468a434194a21074220823f0b6617042f092aa847f17a473641ed810a1b3c3e08095002e01e42e088a3088208fc0f68e55151239446cb8d531c06156435b841d10e64a941198e4a847f13bc00b8a0d1a5634a46788d070ab21adc4398d2304731bd41198c1f0a9107b627794db0d9e1f040f687bf083a0db47e7823f055e08e466e8c8719690abe3df8daf190e362211fc7bf063e321c7134239aa5a005c36e8559254a26940af916f28d2052c53382331c42194c1c2892d11d108ce27786f50d5e0b0c15f87ab0e6907b66b58d311ade35143be95ff1ac503766b88e950a6e39ba064c6491ffa34d204ac2c1093202163fa80798fe601e404292a30fde032403c8085012a17b462c8d091c6e0374313895b281a13ac718857f1c5d037662c8d091c6e32dcc048e2e812b4a8c3f799a3011717b46848e37196e1ad42c6960d1a8d02160458079019202543f789c5010a30a46888ce713f629f40f68c84810b1fbc4e28445010a2a046a880dd03db03ac37e8d4b3162069e44e92fd0c8e132404640dd8fde330406e9437140502163f789c5088a0b943b4808501d61bf46a598b10c8e015c264854f1176069c6a68c5f06da1b0c15a8687113a06844f589c2834f1b647f48e4106761924c8a84672c9a08e415740858ed227143f7823f0d6a069c1b6858d18420ad47f98084834f30cc64898091a9102563f780c9011601e4cd1930701620254215842519cd02c636887c509ca34446608a811aa2280ca1b89cb264e02c47684095b3464c1c04a8d0d19ce3fb46424095a60e668ca60895325fe069c35a895d109a256444288dd0ed21b4404a8c911f0a278c1b6839902960e6c1ea824f03da08cc0d0868703d60ac4059964084671b4427285dd0162251c3a982bf06d6119417e41eda98225644428769260e668c648836d0736093c4a992ff034e1ad44ae884d12b6246c22d845d0c8a32ec30c877f14b615ecab181a10d0e07ac158937e812b1ad4a60895d109a4c1c16884f70a5607bc3758a151432286c69f814b07d60254116845d2d72079c0f681a12ae202c44e4821d216502561f5814b0d6a1bac36c94c112b223744ad891b0ed24c1c16884e509ee1eec3228d35012a06842ee875306d5025630c86b529822574426895b03ce38440f582330c1e02540608fe91c82206c1a0865486d71b443e284e50bba02c411389c90af6251c9728599057e1834305972522810da657e842b084a320a045c7f301150b965528f78847704c46168cea8263109c20e842b186d022e3f7808b00f2179411d80c925460b94cd184450d7a2a942f68c591b16156405d813085cb)))) (q (q (ReplayFast.packedGroup 6 0x1704702823284735a640ae858925e108ce2f98dc083d701e40f5804483db16bc85341eb83d617cc6bd41eb8fe215bc3f785c103d607b46f794fb063e36ec69b87bb083a3f3c64341ed8ab217cc69e9067083a4a920f5c7f10ade1fbc2e087d908ba413a0d4c0450be60b2a0d3c045086e660c3f785c12c8a01e498381c125f24bbc13387f101a215bc3b8846308ca369454d83f11876312204ac1c1135101160228095034e06a468841bf8ca64d749b98fcc8353589468587eb0fd23434687850119fd069e04a8079034e17c467d41a78be201e404a8045034e1fac67b41a7ac4a33d43f4808519f1025603c8045012a06a40df81a70bd638da0d3c7e91ca662fc3f596251aa2393c724841d0c32194c3bd988519822dd41b687bf0ec61e5431689450af622640d341bf808a01e404a81a9037e17ac0f5879d08561da43dc98bf0fd658946a6831f298239141b6895912a6539497f857b310a1a246508cbc83d710ac36d85551c8207ac71a86532c4a38c20f5c42b0db6155472087012c4a07ac329935f1c7d07aec5f893b12a64bfc4ac88dd08561da47238d3506da621465d993503421a242bd9a131bf506fe3f48044835337343f481a90fd637220d4cdcb085658946e386530dae4d9c3058e40812b17c40228079012a06a42f48dd4835362fcb1287e91a76379c6f887bf06da18643bd81be812b011403c94c112b223742cb80950fd636ea0d3cca10d1102563f496252982256446e85971b7a16cc9b38db8808b01e4022809519e617dc689409580f201142f8808b8be633f2022c079011601146e685f71cad011603c80950116069c0d485f71a66372c1b687791b9653044ac8905110a237421590b71b6613b40a58af5008a18946e2402184a600820d4cd5306da3954a608959120a221446e842b0ed2228c701814b15ea1664022872f158a13b206ec8a30c25022e2f9807933a617cc03c80950be210ac6f9808b2a05025604a80dd00f250d206ec095035207b403c85f72982254c97f895b281a34cc5198ca304660374699836d0ed253044a98dc70efe1eec30c88150af610ac2f68dc3148229144ae884d12b6246c35a823909ee13a42ee8db30342052c2c18581069607ac70882b505760ae4ac342399b8e35d4af7864b1b8908cec979599188e1924a768dc483db17cc04a41bf93c236fa04ac079143e01e40df8e571b9e06a46a9901f03da392c04a86e10aaa39043258e4283db025403c8dcf1276256444288dd0db615547208fe906da380c0a5839915ea0fec6cb81ed18ca094c72141ed852e2a0c543878f2a96330c72183430cbe18949a785b7008906fe03c99d30be201e40df87f31bdd06fe0d480791a7a022cbd241a980f2069e4e28a1e81cf0cfc7f440dd8fe63722063c5511b5102563f98e508117256446e85971b8102162d9936680f3588c0458079012a02143f880c7185234344fc8d0f138a17045e58cff19ce108406e8cef2f8a177c22d98192562182455040dd8d7215644f78873190a13ac68540c7818e037407386e5034e109c36684e5086e2a14b22998304ce06a42f68e331c5e0e2465b41a99c7e4bb46ff40e781ba031c07381a90bda1de471982331b1613ac71886532bde24b4488863681cf1b9421b99172c8a099c2f68ab3108e362a06ec0c7138a03740df842701cd06fe06389c501ba1704be290f50d9a177c22e845b037606fcb4c9819209e32542c580351332612cd008efd0fbe0e141a080a5067e3e12073c9c501ce352cc5884c92fc2569ccaa99150c120efcc0c87d908cd039e06e80e70ef20d040f68cad19360fdc65c41ed940624cc69740e79bfe364c1fb8e3e81bb17046308c5f189e30cc3bc80a5140630f461086b70ab213ac4398c5c818f319472a82cb055e1d8c6a9836d056a031c71c81ab0472101a063ce5518ca17044518e03014a07b46cb40a5a1ea177cb4c822a810b021404a80e700f2022c88d80dd0dca179417285ed014a362c05d90931d7a3afc222845d08b6220c063906b2106426465b840d0c1e428c18887152e4a40ba0d3c4e50bda29ac11980eb0dfa67040d393a4835317b471a40e780f2022c04a80dd09de271404281430352039c6148d1119ce29f41d78c8483530294277866d0286236ca1783e72229039e07389c5088a0b94cd981a103521d8c11f80bb1b2a406c697423f814a179c84941a989de050c4e283af0351039e2778143138a3184619877914060ebc61040dd85ca319472b8d130d8603744518e0333963e5a06ecd131cae1da463286c305ca27146a9836d056a1a1c0d080dd336502562f98094816310946134095811601e4058809513f217a405882cb055e08fc2d98d5b0f7e17047078c8732da3f3a04ac079011602c404a911b0109025603c808b016202541b585c1047e16cc16585e12026403c5288c870bd2383a04ac08b00f202c42f280e10b82419c04a8445322e039c85240b18162170483380dd2f8a177c87a969908ba413cc258221a47a460c0ef856a81bb60cc3fa40b1938a02c42e0906701ba33b46178cf133be07b605d82210582424206ec9c50fe20abc06e827703d90abecef82dc83db419c7e782c1212207b41578d308583545cbcc954c84ef0374833822103da34c46c487bf06da052c3ec872683db02ec0f64221844260c4c8e42218fb262d20f6cc7b18ae) (q (ReplayFast.packedGroup 6 0x11ec74541e188b21ecc179899d08b2078423287b30eaa0114a5a844f2ab90bce22e81e188b2078436887430da207841798459108a5c2443f41e185e61b443708819294a3f547b481e11e0d1b4622c82f30c0313543aa85c303221d1c45b42f38c02116417986d10e875c2417246d188b2180417980bf08f61a9434b85231db25c243a142f38c0211643a387530eaa1cfcb848dd705e61ecc368887f9a423da2368c7550c4654842f18a0f0762067c13142f38eaa1cfc3a9874708b21804b848dd71efe02fc23d82a90a3e0bccbaa8a1f1d3e088a179c4590c025c243aa873f0ea61d1c6eb82a9017e11ec28f86970d3a220c17987231efe6094ab4882f10fd0bce0cb811705e622a2300c89708b202fc23d86a50d2e1cfc30086e10da2148c3d987d90bca4f948684601912e011422c87550c46180422c8f7f0e8e1d4c3aa873f1bae1fa450f460181421ecc1d986010769225e22c8f7f14421fa400b48838f5e116243fcbc1200d0bde17b8c9890fb1fccb3b484790fe06da41ac2a707624c8a414c7b72cc9201e00980bf0c3e18848088f691e923e247df8f25097a0f4409481f1107e5c7cbbf8ffe88b30facb5884588a0f145428344598eaa11644038847210a31b44144807906a116405f847b0e8e1a943a987550d2e1cfc6eb8847210a20a4022892f036e148c2f08806908f118c22c483588b21d543118463210a20a4022892f076a20d41d948298c3e23eca5a882888b32b4c42386e10e8e1cfc22c88590fb2178c38d949e90bb17cc2fb8a468e371a9c3aa86970c3e146c986871b036e59dc49782a7103a448242cc847017e11ec35286970a462a5a423c8452d9111663a387530eaa1cfc6eb84591a492116759819f086120d617b8262830f06240c38f54906318a47cc481d8d4a188c31081c51375206681e96e51e56076c77542e5903a0b9475181dd1e551d0e3a18f68900f3d2475e81d91e0d15e603b80710af11fb609a89de8fa70e9c23347b7804a01cc0ac47aba67a15041e4878d32111ea685581e520391e76210842d17791e161f185408eb728743de475180ee01d46ae47439f423d22399c375267a1ccc1e4473982ce0f220dfc75d037d1cde2c986e88e671e34c5e83b4894f5bbc48e43798d461aac34d903e859f129c1bc82ce8e5f0a541a7881907b11bb60c286ec80ff01fc990472789765c5238ac42717651bfe3a588e48ddb05ec0c4919e8dc35b6c7518f5903ca3baa368d6751ed11b06215842d171d1af61e4964905051aa60a4870321351426289850909311a66015802300520b0c4e84689899219ea32fd01f0cbe0da2343c18d026d19ee28a966e8ceb0e4442e466d885610945d4465f88922e942158a088cab1704571426984d25e62322c5932e4108e62ef823889534cac254463b85f6422475380ec82af055c600413782e600bc09b960682af021c0ab4633ae8e3ee211fd0892c9906ce11f81b28c5b1de4a9587988a6f0c44186853686630cc49d34615939e079482f4609a2da423c0ef921c8c07415489681df23910bae17588448b9f319c19f8cc68b6f219c43e453b8a761bfa2b0c63f12bd05760af815d01025e022a4c549030a3d1a2a4d2170302451229bcbbb21bd14b694991db03ba422a285c70f0a1513b69e9949127a108fe186823e89c70cbccd0972a880b060420242338466553226fc60f0c162112204c0490811130e3f885e289331f1cc8143438d520d0a235d1f123fe0a1c8f9443b83be447a204c31128ad10160bd911c819705ec06543fb898a12fc91743f58d4a1a62115cce320de08aa0d4d0930352478a1f8d29322ce076c8ed43efa456075484c43e9a14a075491e43e79d8e14b4298911083d7044c0f5439b8c16482a1a1cbed1ff605f488c434186860d0496084bf25690e2616a825685d70bac82081d522610bae0ef81d320b109de13b82ea868713041a1423ba04642c40ef90e282631bb453a8388816308ec09880b085bb0b748cb41eb8a7a07aa1c4c36b24290e16870870321e10dae0c0818522850bd681682f521d90d0e25d84c325750d0625e84c5256d0abe157921e85eb077c85d41e383c6182c8f0909103b245ba175cd9d2439069e0d38a4d112d0b9640e8f5885bb44740ef904685832a9c8a5838d22c108fe18890f683c7477c8b681d9211d069e8b6823f034d075e16082f503ae078c82b42c1a11e477c0ea81a6855f45bc0ef909084ef09dc0eb81e1225d09de8e581db228108fe0ef908e84671834305921c8457338c67d41eb899215da0d9d26f21f906a60ec9170834f48e43ec921c814b07040d94079841602ecad04045808a1fc402287e700f1022e2f58e3280f301e450f80450fce029404580450fde395405280450fde022c03c8c22814b022c0228079014a33cc2fb87e71a25029602287e70f1e1704045804500f206a46d98dc9034e34cc85b841d03d663dc2ac80a51ae907ae6a1856f02be177c11541a98f1e17040458045035207ac2aa85df047208ac6fe41a98f1e170404580450352177c11c822b0bee380a0d4c78f00f215bc0d485f7114506a6045878f0b82011495f87d9254a107421381a9260e17dc6a941a9835230cc0e091ea83db07ac6ba85591b9107ae2aa9508835307740ed81d713da48da045c5f1008a1f9c0d480790116287c03c804503d6177c11c87ef03da) (ReplayFast.packedGroup 6 0x34231887d2109031e00681b70336031c08e84d5011a1d540f0829b284d078600681b708ca1ebc1498235046d06de11a82930d2e0034063811d03c21e3c05f847b0d4e40447ea84631f7e42140db864f0a36135c15380870fc23eb417e88a9091e3c1a11ac00d0632031c26a823505261a9c3aa862308ca1fcc79995a51d760c7413382a907650c7614980c7001a0c6426a87f32b4a11943538f331d761fa400b87af0fde066ca0381bd0b5a08d42a7822d03c21d541d88a352a42184c44d8ef511f22e14b3d891b1e6266b211ac4630019031e0068465063a08d43d780c6846b0a4c18e87b30e8e08d44449520846b0a4c18e87f30f5e1fbc3d98235001a066c34b86a5017e11ec693823d0e7e0c5686885e2846b1d541d981e10c4608d477a826507720c5218ecf7b06331fbc1f590850fe6178c743800d2cc608f439f90d085e727e4372841b2cb5031e05f847b0a3e1a5c34e8723018d0a4e22e800d87d64f94006401b817e3ddc3128fda801b0a4c1f5875500360c741d8800d05e6065c151897f0c46549c18c87af03c255ac05f847b1e321a9434b85271ed240647df90071d7a3d240c2829909fa261426e431d85e64b9418e4319801a0bcc1f5829300360c6218ec3eb2d050c660cb87550c4654841d89527054611444bf819f05ef2aec2f342f38fde0fac149946100363bd43aa83b5067607843f987e9002e187c5868b0f162a59ec58886df156d0aa626a81970b850a4e00d84670f66003211bc6a70d2e0bf405f847b1faa3eb480c8f890632359a063c1e1018d08d65818b112cf61564805416185a60b5c752401b88b60034300801a803b0ed4890401b803602fc23d8f190ca2007430f8621001a682c3c7803f0c463da47ff8fad063a406402782970f663efc0c2881105265a6c4488f8905a2376c1f040c7863a02fc5a88b7309062cc200ec0c7001a54840cb815900524c14507801d1db23bec55d40c788b600340638a0f01ad031e00680c70fb213541f586a70eaa1a5c1da87f32b4a0bfc85f844526b6054e40e85e2806f05fc01b40d78e8e1d4c3a686230e7e4ba412340c78fd20bdc006801705524d6c4db8f7f144100de0c28ef080371ebc006c3eb210a003400d8037018e06dc42c9694818f1d540438834806f006c00683eb210a00dcab58087036e5a5201bc01b07d6421400688470fb2006c00680bf08f61a9434b88291aed006e00683eb210a02fc23d86a70eaa1a5c00d83b32d2200dcb4a81b70c9e135c28d80832e9e1f8201bc3eb003642143aa83b32d223bd432481e10d4e1a5cb64854f0c9e146c28382fd017e11ec30f8b0d161e2c1c5888ad70ed62f947748f310dae0b54315401b801a0fac0c39085017e11ec34b861f00365a540db864f09ae020c14290690fc213dc42b80130b1e3ffc80887371e0d006e3ec85e70bc65b2428a871a801b07841f59085001a006c0db82a1054e193c01b80bf08f61a5c04184d70fc2021c45483eb210a006c0db82a7001a07843c780bf20223efc7c48f070b26054a01bc2d11f7e3d244038f891f2a5bbc0b08f0680375a54006c00d05ee006c1f58755210a06dc15383b105424b941e7401b8d4e1d5417b8415001a0fac842864903c202fc23d86a50d2e188c00d871d0c6a133411a80d70a4620c40638c9907623d6c01b8f631e5618e427e83fd19c100de05f847b0d4a1a5c29196dd114200dc1fe82d905225a9c61840c785e620c405f847b0d4a1a5c291844f030e0b440cf8ea1049e08dc7b28f631e563d8408284fd26a6024c23492d91036208430288af33d216bc0639762846f0b44418800110fe4fa442996dd030e08dc0fa8f5a85e711643d8897c81af0fac00d82f7001a1d543119527018b0ec497296828037113c353875505ee00341f58187210a078434b8623046a006c180883119320ec431480371ec63d5431c8f4f06e63d4c4de88a4806f113cb6e803725ca0bca00dc2f707d61d5400690850c46006c64c83b102b9006e1f582f70ca2003484281e10d4e1a5c17e9691054e0e1c00d80c51eaa0a547a940c5adba5bbc06b82f280370b44328844f07d6061c84281e10f1e02fc01f801b1eaa3d4c1f08c6b11220c1c4088fb5009a3d4200dc44f017e00fcb6e93dd05e6006c0c5809f018a26443a1845932c90bde3ec8753013507c609481f102c50bce78f86111e4500361f58187210a078405f847b0d4e1d5434b861f001a0eccb488ef505e606dc327851b0a0e0a1483482fd09ee232456b8b0d160e25ec455848109ba3ba2179c3eb210a1d541d996911dea1a9c20a81e11eb608d417b8f2b05e60ff467242f780025b14b6e812503ea2582006c3eb210a1a9c34b87d9001a06dc28d8507054e0bfc1f590850eaa24bc3538755217d00363ec80bf08f61a9434b8d7707d61f6484286230bce13dc22d82f703c20fac4648001001923263aa83b505e659e2006c629089e07843c780bf2d8a5b74450800d0b263ef4b8e95bf140122ee7a78c7906e61ef2450cf870c223e021d0c7470ea61d3439f82a50742091a44dc0bf1d5e3ddc5188fda912f18347e8488380023d4c0818ea290ff02fcb8093531e8520c6b7d8ea28e873b2476f86111dc11b46311955e8ca300047b1810b1ea518a64188629051e3dca0c3c1870ca23d9222cc04f00923b6a227c0bf097612f480142f3817e))) (q (ReplayFast.packedGroup 6 0x80486c416187c63b720aac0012c2d054e00085d11f25051620f834a81d361ec239409f82f2027a00dc7490035035e0fb820881ab1d242ce40c783120daa062c43d13e502fe1718524813f07ec4464037871e31c200ec17d0cdd006e2c489c680333d9c7674017896e127a009c6c30b7900363b5879a801300f43ff4007852208c2000c01d0002404400b80bf007e11ec35287550d2e00247778d27001a406400395bd2d720554b7788a9070e004c792843d00962ab422f82372dae3efa003c001203202fc23d8eef0a3e13dc80880170d4a1a5c30f86211e0e001c2c98183147612a47ff872100360064248809f324d003605f847b0002147c00680d4801300048088017017e00fc062901900125ae4b77838700263c940258aad006d00260009019017e404425e8017001a00fc78380070b26060c00480c71d7a13f4803811d0e42118c7d6888f2d52040c52f8b530b7e07647a4858f129e3fd2063c0012032404405f8f070b26060c003800d097a005c01f99772eaa4efc7718049018e1c842318fad00325aa414b8e0b0bd216fa063c0172a2e1a7434b8e66818b00040628ebd001a02fc06384fd01aa401a063c0012022003410540c5801a187c33b8701017e000480884bd002e00fca8b97551e1a0b441b18ee300323c1c7d6804903064d9414a803788c63efa00bc017003b00342e0401b800202fc0db86e90e420a5c7d6401780022b4a004c00d0c3e35fa003c00d0c3e19dc00080bf202240647838593036d0006003800108c64f92003c001001a1d4402b805500a6187c2e48ff514f229bc539864d2dea3cd2000c007002e067c228800900021d540628461000d005e003841508c2241a004c45b000f1d1c3aa8007033e00dc231865b000e006c01b8001018e1f9c00b8193280e06f4231819f04aa00740048755146a0ec4179889a818f001c0cf80370e8e1d54231865b00361d543538037000e1a5c0cf80010326007412a869d0e46103c3f3801708c6002411a83b105e500de00387f1000e1f640cf80c7086200dc00e80010c461f9c06b8263010e0024ab582e51065035e05f847b153e28d444b83bb2de9031eb6480379556000200ec373000d006e3ec800780021cfc00d8193000e0c54a034007800e0bda00dc001003a006cb6b84668037007400d87470d3a0c643f280070d4e1a5c1808a35113605843de8001001a1a743fa8723159602fcb7a860d1b6d007600087470ea61d5439f84150fd600741d580d725ca021c9918dd70a2d007600680010d2e1a7400d84150e462b2c22b8187000e220c05f847b0d4e0bfc54f85e30c521c0405f803f0d4a1d4c2ee88552dea5b5430684bf1f561024770401b800e006a004c0010d4a1d4c154400780021d4cb32809a800300042328001000e00240cf801d006e0a4c51a889b02c21d540cf8293076e031c02284630fce3bd400b85fb171d00de1b98008803b1a5c0cf800d0d3a1d5431184312f5e118c1d982671dea0dcc39181451f623f6c7c58f0b1e9a0b4c0ed80c68013001c353869700120c0400e8293146a226c0b0875505260edc35380c7081e02c200ec0090037003406a82f6801300343a3869d0d2e21140048723079900260008115000e1d4c353875508c60eccb48974f0135001e22e80018002002400e80070dc200dc0cf8451212e118477a800d0c3e2c345878b1315ae006c32683e0806f002400386e10002007400687550c3e00dca3083b31dea3a845868b0f16262b5c58a801b0c9a0f4ccf4403788c2000200ec00d158e146cb6440098002188ca938007079e1d541db800d017e11ec30f8009237210c440c855d08c23bd45868b0f162625ec3268036801300040cf83630829001e22d8001817e00fc353869701d2007400083010dc2220c1498319146a226c0b087bd001212fc447831d0c4a1c047528eed06a205fc43d80072d3500260b080bf1f163c2c7609525051e00240bf8a6d0902207a063c7bd001a187c56b8ae515c21934a9240018e7e1d1c3a9874d0eaa007400083b3018e091c006884529725b22063c0e900021d5400e83b306323bd4353869705fa003434e84310e460514307900a8003007407487470d3a1a5c00082932cd6067c42287230fca2fea000c01d01d2003434e86a70eaa1a5c17e8319076e10c40008723018e2064b3f8fdb1e163d347f1952512d5031e42b80a103c100763a38755003a0e84063401d8fb21a5c34e80e9082a1c8c42286a70eaa0bfc22b83b5003a054c85f4415801a1d1c34e83cd8fca1fd2074c00d01aa187c33b80e915761fc42f340e9801a035430f80e9054e19f426c96c881d30f34074800d0c3e19dc3a387530d4e1d5439f974f1bae130a1e6c7d9001a03541e682f681d3003407443cd88ae1f643a387530eaa0f3404d40379fb63db47e08f8b1e163d3400080370522154a1f0cf8b07a70b6476041cd823e13540e643cf801a50121ddc16106390dce00696ea863b003430f87bd26be31dc63a43198d4e1a5c17e80bf08f622ea149c7550c460a4c133401d8d4e1d5434b801c855355ac2ee41b7801a187c70e81b685271b441d942359576003405f847b0c3e2af400d8fdb16fa367a0f0c7470d3a1d4c35387550e9a1a5c39f966b05fa2504b95808307760f4a0dbc00d0c3e388a063c0d705360f2a006c00d0f664f94063400d818e) (q (ReplayFast.packedGroup 6 0x8c1ac40738046266a038c023128d00d6011803480af008c04640558c1e4a12029c60d014501463c5961b00a22f74b128bd700a61fa45ed405380a214045e8405187ca0112013c39b241100963cb892c8047008c3f380548047009401180530671008e0288057004e151401189ab0be2269a02ac05100ae009c2a2885d151217c4529405380aa0112013c023004e26ac039807500e201dc0a185f31365009e0298027067201142bc99cf00a60ce402287d90f6e05820a1c02700e201dc353857680a7009c03880770aee588c012c02714b21fd2011c023004e1a9c2fa85fb1511008e02981ef00e601c4012802300a208f441781c70da207bc1af81b114a5009e0a1802708aa292a013c073067201c40a186d700a608f4022802705e5050e01180250446050c2c581c88287050c02b80510dde13bc2a6414390ba1fac19c807300ea01c403b858b136608bc111942b0abe28f402b805100a63e942e9814314a615c42a8455f8b161fac9ac855e8db707f4873422380a2014c11187eb00e601c4028805300ea01dc41789b30be626aa02ac05500a61e2c87d46d780aa0144cab43398672265c3f386d68aa3154472d433986721b5e4cf85f3130d0ce619c87eb131d0ce63f489930f12262c36b87c900aa014436d897714f61bec197833912e60cec1638a8b18e51b6e03a80770da2260435a807300e201540288053123a292c4bc846108ae107c0d993c48da30df43c593ec8d8f1b0c37586208d831b6ccd846afa512182c94642cf91da0b3a1cdc60f07351aa600289bf06291a9e028805720024d8c2bc46378c6e244449680eb0d4e58dc1588cd28d4f186436b86530c6e243c488891f125a136c578442d885a039a2b3c5b50acd12be02b82e3095d16b63b798908b3b1b2c3e285ad0b391a9632183148d3b2c4c0228bb10bea343a34cc6fd26d10536087814c8933126428b44818f821b1c2404697898256d233ec3a72c9919be2d181688cd705e4aa1465b808a1882328c045170d193e17d8cb1211118e61e180e28c6b135c5214629ae6e00ccb4745bf8d9616b2294c2ad13210dbe1b7852885b7183c306929884cf02c413342478d86514cba282da8417638c02b8ffc83db2cbc24b8d9503da01141238c071a5e10941058d970c521fac3f496250f9e36446c98d8f12b61ad436b93670ca6246c305870487cb1e2c1d442479b1617b42f58d972c4635d20f6cbc303da17bc6c541ed97862cbc24b8d9503da33bc2158635187a16fc4ad895312264bfc31c8d2f07ca125c6ca8b2f19de10ac3f48d932c6a58946c88d8f0ca61dec0df86d7048e39048748d748c730db415a83a48c6b17ec6cb86351a5e33bc24b8d950e62621464d4635886a52743a5961b0bf235d2315c43d094f129c0b041ed800a1f145978bc3045e125c2fd8d970fd61e2c1f1891d063a586cb0e81ed0ade179c91c4629892e36543ae87e91b25125e3f383e59b2e082e59785f70bf617b46ba8bc31b160114603820b1a5d0ece0a08edc84172cbc517804504161e1c1f2860511123b644ec420b9afa01141ba96231b2e17041058d930ec218a46ca849719361b9c22492b10c5a1f641ea83b107662224b77878d0e71125e6c996231b2e13ac6a58d8f092a1b7c24b8d8c8c5335f4b118d97145e1f244a499b30bce138464d813d303221a2312c447089a2caa310c6212c262bfa311c0c502c25bbc1794621ac321e2c3f487eb15f62be4b12961b15ee06fc57643db82f65e7c1ed42f387c61eaa12ac2f304a9187e2a082430f551816acd82430b3d18062cd890a8b932b7c5858b6704a623622e1c1bd16ca1df45c542e98586413200fcea9003d099e13382e8833f1d74b1540d7833e035a2dfcc3d25c633ba073c6dd01cd16f605397e48a1311a416742dd85ba274a0d2c1a503562ef2000c0010a110cc600083308b5b000434c437980020de224cc0010931142e000850a819f0004067459d800231ba2c7c0011d85157600087128aa700047d145278002418218dc00106351496000866a8a4700043cf42118002084228fc0012055146e0008ecc8a2f0004cb4450d80025d5a1cfc001073d02f600080bc86670004199450780022982237c00108dd1376000997c8987000428644a98002279224fc0012f051246000896c85e3000417840f3800203ca247c00112dd038e00080e289070004cfa44818002274223dc001274d11ce000990688d30004bee445f80024c7222cc0012f951146000959e889f0004c52441580024c6a207c0013021102600097ea88070004bea43e180025c92191c00106450f4e0008b76879f0004ac843cd80021e921ddc0012b990ede00092e687430004ae54373800257521b5c0010f450d2e0008956863b00049a5431980021aba18ac0010eb10bde3ae82f68603256c48998df0e5a24f217ed94700890bdec5b88fc85e710942168c3485cb0b9438a8b9485cb011436042e3805a00cc279894685bb085416e41e183c2274a06fcc1301bd0aa62128c0d0e4a1cac2014293834a620c6ac426796022b6420f8ad684ab35b42108c7c848f1b5ccbf4237b0ea08040fe90cc846b0e3c8bb4231852e517a104c9d31e1e116c35440d781ae42f40fe918a83c3080c10b81b6837b1de456141b78f5243920cfc2032179061e0c3820f0406085c8694187830e3f9c8e2418783ee) (ReplayFast.packedGroup 6 0x60425f829916de070459581452b82544c1ec8015024e16ac44598e10be2574a0a2c75d0f9625643dc88d70d1e0512132c6bb16f106f65ab857d0f1e17043ae87b90b661df43e5819f12b2254c46e89050b321e6414c81bd2b82049c0928f45102906f65ab857d0b661d743e589590efa1ee446b861716f1004e0de8b5f00261fac5b241bd837a09945b0801316ca2d8c35a962316761554b128b5d10e62d2a132c0130fd22d920dec0130ac906c62c48034802713945af87f109ca2d7c3f981b109ca2d7c0098b63163e2d840de8621089244044b28803292e2d6a0dec4730f3d06c656e8b1f16c6108c36384e516be17ec2fb858d0d51004e5b184e516be2c7c0f68b5b0c2e1d9431b862104ca2b743f9835b056a108ca29895b0eda2cec4ac890516c206f400986df16ba572416481b084cb13945af81ed0c6e18841aa86cb0de266849e9984104f209f4baa843d04ca1e4231bc4e516be18dc3f98b608c6f2c7c2248b5b0eca440439e896480271d74009842328a61aa44ad99810b1b0ebc59d45658fce2d92272c56512ca200c4b4858d0c42139437b458d8aca25a448d90790db2163458f863731fe2b7419f99af03da643c208463796c615944b288030c6d16362b289651006163437bcb630c6f1ad43cd458d889215944b4891b10f21fbc5b0858d15ba1ae419f892313d21b04b1b826b0c922cecac78b5c8b1b1fbc5b087dd0bfa07b4ccf8b5a8acb18dc9b781bd0aca1fbc5b14565a0f21f7441989c5163e15942c686208c6f159431090790fba1bda2b2c77720f21f743dd88330bee1f7c59d86fd1a9662c407584ef09d613249aa8b5d08ea668c97e889d15ba015c35c85650c6e2d843f784e08eef41e49ca85f716ba13ac59d458d8d6a11242c6936f16121ddc4fb81bc8def20cc22489c5163d139637b8b5d0f2e246c48986d90fba57bc49881ed092a17f456e86b90f461c1459d854f09ca627237bc91b0dee566452481ec8f471ae4cdd87978ca61e5a37bc6cd0f8241e437b879f09d2177c18c82c5038d1e7e3ee88328027112c009479babae2d2a3cbc7ef16c11e461aa82bd32a117365da8253172d0fb62e6872a84db09b443583ec8b935d1c827442fa8ea0f22208c2cb082217b4217441188221dec1654411882217b416544118fde10dc208964516d60114a4988872ca9104616587910ef210dc2da837d2c8a1044a748887008a17223c8c2cb0fe24a8a3c4c5ed16d11d863b087630ebe340a012c65d004a57ba395c72b144d1dee3ee8a268ed732442f885f30ed51dce6488621008a17d45cd476b992e588c6464759842e3a222fec4f70d6617f2193c327079117f63b58759019217f23a8c6b30ea21d643a8877333a20dba3b9c0450ed7674450f4759808a03241b7475188822d242f58b6f0bbe13a467446b388861acc22087c108a25f143a88833008a058406296ef0f551d46be283e30e55159e2b387728d671104be28a2688871b3c22087532c1a110c1f187ef07aa1f2438d87590ea21acc64f47598dd62c0c58c8aeb16661b643b784490b6a18b2221c73508851d562ff8d988ea71bf41a998408ea31fbc3a884ef29b617ec0228bab179a2edc4738b9c8ea301142f685fb1789110e3a88d9b09de536c64f84430d672cdc0228bcf19e21c6c0a584a9059634c2254c2b7083a0db451f44438f82110c76e85410e36365c0a0824f1b461acc3b58d6111be2384a06894d146e05943248daf0952635a3a8c5cd23562cdc02285ef179d1d3668e98f319e11d2e48d88d10d6e140c38480b30676537a14dc29b215d0c0e998816706051d1e1ba8005304a5dbc28642db85b6485430592128e8739a4033473fa54616ea39cc60b21d91c6e39a8d890e361fa43f38d851b0e588cb128d73037e360239bc3e3304a0f2239ac5f303d91cae02288328e37360c3f58d890be635f2389c5f3092d0ed648e837507c6657cb7783b50de61f9237dc6fb1c1e1fa470586fb0e56383a374c65d0ebe1b643bc8785049e236430580ac885f1bec707983d0866340421b8e0d085e32bc38d8e0f0dce10d46288b4d008a2f8c22686e90e26382a38dc419085e32bc21b8433086a383462896351c121b74389833f1c1631ccb128e06885f1bec16592d71c1a1bec707843518a210bc37d8e0f0fd2382ca618d010ed24b8c4ac89050e351caeb1288091c0e1f9c3f58e0d0eba37dc704962328da36d2394c43307c60584c1296488e4b61944ad47158f16657a389c7e91c1e1c54389471b9bee1e44324865322751c560228b4c8e2717ec5f146fb8be637da375cb350fce2cda374c7630ef238921dbc21f026a0edc00d81730102523a372c4cd0f4e1982370c6a30d36044c1a546d7a8ea088a05ec191017912961d0864e83634b14c1584a503611b46c6d944e8d531aa456a85f3159d1aa63c5961b159a17c456746a7856e0512011c0230d511676011859c8903008c240409580460252174c02305d11a060118f3c85c7008c171437b80460dea0e6c0230399139e01184e68cab008c32a458b80461cd22bcc02313d515de0119102875f008c1d7455f80462b8a2a8c02319ad151e0118eb88737008c4bf435f80465e121acc0230d010ce601185468447008c4ed41c7804627620d8c0231399050e01187288037008c00d40a380465ca2046c023137101de01193b680eb))))) (q (q (q (ReplayFast.packedGroup 6 0xf47c6804d000e3f3c030861d0c361864138886d10c621ac463816b054a060c7cd80411f961304ada880d1d5a03dc08480ff098e3d5c7698fc9043a55a4295849a8083133c08f8040830705bc0b582a50c3a186401e8f8d04e2218c428812d1de600ec0278fc51f8601340038fcf00c25fbc7e584cf138201047ab811902263ab476981ff284505ae30e8619007a3e34138886510b6013c7e2816f031e001c7e786171eea3ea4168816b098213147e58fd9011a0ab47cd870d05aa3ab20b5c61d0c3200f47c6827110ca216c30b8f751f5205bc096886d123221ac779803b009e3f140c7804d00c2203407b85471fb2199c1a3816a825b05bc01e8f8d0c3a186430b812d25ca56bc1c38f75050e5612027c04f2dde3bca027c0071f9e12f40b78fc3031e00f47c680610c3a186c30c8593009e22e445888ad10d622f441b827104ea0a341448307062e3f647cd8ed305560444266948f1f923cdc24d95750a565b3c756416f807a3e340038fcf0c3a18647d9828b04e2219445996ef1de605bc7e2817d897a013a0b7cfb3007a3e34145861d0c3209c443280071f9e21b448c81391fb25bbc7798edd10b6050c3148f748287187430b839104b104e630c86170f260a642628668807b0efc7d980071f9e018430c8617007a3f643c98299098a2252027c61b0c2e164c244403d877e3ecc1e383c51d2e187430b8143009e0f1c1e28e970e8205bc01e8f9b02860a841df8fb302723f2c085817d08e23f1209cc4d713823d5c083817d1f8a61f406fc50f1fa500f60a183bf1f660f1c1e28e970c3a185c01e804f862a146c32192e51eea3bcc1c880df04b100f61e383c51d2e1d0409c804f007a05be7e484cd0cc1013e1e38e97009e3f2c08480ff1eae3b4c10e8506809f03dc15084d7138218d47ab816f020203ec7568ed3064a5b2a01ec0071f9e12dc0278143077e3ecc0308e970c3a185c0be8fc508de15047ba92e5007a3bcc40583911a8105f60038fcf096e013c030861b0c32185c01f903100de224446388ad093a12242d8859307ba229c7794143877e3ecc74b817d05220a5409c8f751f36090c9a38143266505fe3058fca82870bc40a18476824b3f2c08d80638c223d5a003c063000e04947c683bf1f663b741488188824b001c145828d1f665ddc7ec4007800e3d5c0c8860f00d73cfc7e540078c3a18640038f8d04e2219402680631de600ec74b861b1fe23cdc092806b0ff1001e0318ef3077e0f141e38fb31dba05fc7ab8ff11e6e3a5c0c187410a0e0114003818987723dd20c1c0611d2e186430b85c114ba1e3c1b584b107be3f64461889082ff3f0c1df8fb3032206241d381831f8a13440c881f502fe171a0c1c191074e06241df8fb31f86018c779803b03ea384c0c1878f009e594c7e441f583de07d4a3a8f3683070e9c0308183276a12fc7ec43a78212041c7e58f9b053a0e6a0c4c063077e3b74779804503a65cb479b418389b2290c2e380f702ff1e3c709417d9d2e0a2c1488f8d1eea0f141e386a482d711847cd406985120a347cd83591fb1018e03480631f663a5c145816a80d34b9474b861d0c3201a4431827102d73e341e380e280d3018c1c38fb300c25052031ce970c71018630e861900d201847ab817f030a05e47798fb31e2e0efc9728f8d2b06018a035c09901263b4c1e98eac80c7187430b806280c301a430e86190c2e01847e7818302fa06247798f171f660efc7c6827110ca216c9728063870e0e9c294406180c201740348e970c3a186c30c806b1e2e05dc0bd8ef31f66018c0b58f8d04e2219442d83c11e6e04a43fc809901263b4c1d08eac8783187430b99f1121a15920b5c06b1e2e05ec7d981771de63a5c0b5406380d63c5c0bd8fb302ee3bcc74b806304373e340b5c3c101c5018e0f7817b1f66018402e806902ea187430d86190c2e09c4432886710d6216c413884100c63b4c087821b1e6e04a43fc816b011e024c2d48ead1f925dc43d682d1054a3ea47ba406390b605ec7d981771de601a430e861700c602640488f371d5a67c498a8565870e14a612c8f7480c707bc03197351f8501ae03180690c3a186403581ef0432087479b8fc31da602642948f8d04e2166cb9a45299d2e0efc1e38fb30302038c779406b80c20174034861d0c3618640358ed32c3a048409a812d1e6e3bcc04c81810ff23ecc43283bf01df09c47c6406b821e5874035806902ea187430d8619006200a4538812d01de0c1c779852b03023ecc1df83c31f1a09bc43688c709363f242658529132911d688f8213216911ce8d8821322090d561aa81fd040241241d090ca86ab466483282130742439a132d4c308661ca4629816102ce1cda0dec1bd0bee07062f88b64837b0d545a38265037a11cc5a481c1163611d43108449191e2cfa23ac473169206f435b8565335a24b44828b39261e2cea0e0c47316921de40e08355168e06f435b960d15b6104421b8955067e1c2449492d1138a11d2239c3550fce2d1a0e0c355168e1b640e0435588e62d140de8fa716820d54b128b488acb19243299599168111d673086a888e71fa45a483558be62cea132c7ef168907063f38b48837b13dc51c414594fe566496284eb08ea6032093c7872821005613281bd03422d5c2be86a90eba16cc3be87cb033e256446e88e3120a16642ca87990bd2) (ReplayFast.packedGroup 6 0x185c48a88010202040c7ab8f9b06b240147ec878f0cd10106018819700ca0a141cd8f9b052a0a3c7d983971ee900c6032800f1f8a3f3c7e99689006256f4020406b801e3f1403280391d5a1444267849280cb3f2c035800f1f8a05fc5688fce80c7001c2d18f16807f187430d91b4807b003c7e2808f01225dec756400f8c36185c007803d1f9e12f40be84871de613dc01f8fcb09fa3ab47868062807f003c01e8fcf02fa3bcc01f8193008318347ab403f807a3f3c30b861b001e12f47e9848709ee05f477980071e2e1864ab58f37025201047ab804f00ca00fc7e44065ae3e152c072403f80ca003c01e8fcf02fa3bcc30d8617097a121c27b8fd300823d5c02780071e2e55ac79b8129007e012c030861d035e13243448ed30ae23ab47b88099023e07543fc87f71f36209440588170f6a0cf44854065801e00f47e7817d1de6186c30b84bd090e13dc7e980411eae013c0038f172ad63cdc09486190a56005c7e481af1da6168caad4041ab7a179c2f09407006200bc09987f10aee15ba01ec00f0c36185c0328fcb09aa00f47ab819b0082121c27b97e10b9612ac7e9404180ca3f2c26a803d1eae066c08e8057050a010477984bf096603fc7ec8fc910ca139c95c885b1f66050c7ba403d809e01947e584d5007a3ecc0ce977c807b3f4c30d8617001e0334756806f09ee121c25f8fd900ca3f2c08080411de600f40038f17024601844b080c3070e0e4416895f11ee901be08080651f96001c78b80411de6048c01f806f09663f240d78ed308fe3cb2066c0411de601947e5803d09aa00fc03094a52b4a145433d8f370a56033403784b31f9206bc06d8ed2819b1bbc74b810701f63e6c76987190a72033a037c03d000e3c5c02580611e360b847cd4065801e186c30b84bb090e13dc0328fd280d7183c7ab40658bce1fbc2e04041801e00fc74b861b0c2e065c0208fd9097e121c27b80651eae01ac7d9806f1f9613f4756815900520f34ba380cc80df001c78b804b00c2186430b81cd1f360a5c083806f123201b6334878f282101ae0208fd9053201947ab86170c36003c25f848709ee065c01f80071e2e012c30e970902b23cdc0908f3f1f9613f41ca8ead0ff25d5404c8ed280cb185c30d800f00823f6425f848709ee065c7868ead09fa01aa020c1971d2e56240714011800e3c5c0fe80111da6044c29e84d28023065c0468f9b09b2001c78b80410672290c7d980111f19010630e861902323ab40208f8d061e180413740418c7e01042b487af0615010631f8e9c801f00fc0038f17117222c4435882300823d5c00784b100da12f425d84bf09663f3c7e58fd91f9201947cd80d91de601a408981191da63ab40fc890b2eb20c1c187852b1f1a54a4019856081b320e40038f170096187430d812301b21fdc0f781f9011e0d1476940698c3a18640cb8a4301dd019600784b31f9212fc7ec84bb1f9612c402088b11046001c38f8fd32cc256940f5852b1d5a3b4c5129758801f01047ab88b1107222e443080071e2e013c00780f700ca042a007c11b1de600fc456800f1f9e001c78b804b00c23a5c03780691f360a54144821b1f6501a60038f1700960184456803f00de0a140078fcf02363bcc0cb88b1117a0e6c7e580691da604443d68124821719ac79b4069801e3f3c08d8ef3032e01047ab88b5103622c445e803f00d23f2408581171d5a09ccb848f3680d3186c30c8068823701047ab804f116220e406cc0071e723c5a034c52f0935013e0038f1703f63f0a007c0411eae22b441b80071e2e003c77981230b26053c01e86111f95003e30c80071e2e22c445e80e51f9200fc45680411eae013c79b8839104622e44788861009601840348081032a3ecc09c8fd900ca01bc148828b052a3dd47c68f9b0486158418383251f863b4c0fd8975001e0362072c5a51eb9019630e861700ca041c0808f9b1d5a5eb432082d104ae3dd2034c8b100823d5c027956b1e6d013e41c80071e2e01840f84041917221ac01f80ff008201a47e785931de6064cab5804f1e6d01a645c886b01fe22d440d88ad116200fc0038f170096018430e861b01ca3f2c09680f70236043c08a806f1f363b4c7568069052a0a3cb9780911f1a3ecc7ba82d10fee19f40918ef2825b03947e5819b117221ac07f88b1117a00fc0038f1702160496ba98fc8821722b445c80071e2e012c030861909961eb4142806f02163e6c68f82a31f1a105c7ba40ff8c3212f425d84bf09663f3c7e58fd91f92066c08e8635257201de7c68fc71ee901064568837116222f401f80071e2e012c30e861b0c32010477981232b1a05443fb8387011e011403b8f3701fe3ab40488ed306e2043c295849b1f920d147e5860b1f723f3a07fc041115a20dc0038f171de6563430d803f1162012c30e81230fee05441c3804500ee3cdc0308e97093e5ebc7698de503323ecc1c88f7505de3e6c14a80fd00dd01de77980071d2e06840ec80991d5a04fc7694041916220e401f80071e2e012c0308e970c3a186cade8121025e1fdc0208f36809f22c441c80071e2e012c0308e970c3a186c09487f7008302640498ed31d5a0e840f78162807b077c0e98ead1e6e52947e94007800e3f3c01e8f8d02de063c0278fc500820a1414682891fb23e6c03b808d024901060968ef30076013c7e2816f031e)) (q (ReplayFast.packedGroup 6 0x11e206dc90929a9003e21e800e81b303841b040cf8e2e1492066c98d0a2d03161cf82ec8187011417240b7808a19b204fc11904d10266726841081271aac370408d843e683a03bc7570d0101be3b0867080db0e044a8406b8f16055a026c04d1df101a60018f2e80cb1ee434240638f7e321a030c78713ed013eb2292d70d79011e0238bb5140e33b2023c041141211245cc4041889611343b9403d8e9a34a2016c2c113fd0076239847503ca409c10990488017085410b90c88007007400183a1001600b422b8abe805b000c00e83a12e56002c21e845d25ca359200ec0032e56002c21e8044802f0d4c3e999a48017000cb95800b045a3dbc1d0800f0089002e001972b2eaa002c7a591cf07420f4c022938d021a031450f80eb05e5002e001972b2a3e5d5400b800b008a0314bdb891d05e61d2407592f1143d002e1d08f830e8a1f147f58f271fae5edc00582070cd9005e001801707423f5c0ed96ef1e11005eb958045043a003e3c283e32de1002e149802c8007002c00780170006473c7a5860d0c1e08948f791ed0316049c071400f8006011400b8193021e0014020800b2dde00748c6804b070e416c01c817b007a16a42d191e923de003c3d684f123da0a148f381050e4d00f68c6817b07aa0e1c0f7816907925edc48e878d1082287c44980eb07b2059c14891d08007005c0a68002803b118c8ed40038016005cb77918d20b6473c75b801d070e0eac1d191d123b600f4001804f008e44da027c325267d000e01e800b002e3adc00e83a323b60eac8e88291070e473c7a596ef231a416c00191ef01c6011c8ec8111053a0c943c69706808f0b5404f91e4807b002c00b8eb7003a0e8c8ed83ab23a20e1c82d91cf1e965bbc8c681790096475c01e91ef01c6011c02791ed0a7a3aac8f485a902d2601c420404f809e12c425a84bb23d2479c23697412009013e148810100725c52023c241231a0a448e7810102f2012c02791ed008e12d425d91e928fa479a027cf4b09aa03ca01ed18d23ae0a4482d91cf020205e402580390006013c8f69409060e249c4318801096200f2027c24105221304023c26d10ee0c1c99f91d88007416c8e78101231a05e402580390a56000c8f4853d23da3aac030866e807b3d2c079401d80160074a908016803b473c30691ee801f13240f580e9035d002e00b96ef001e117400e83e908ae002c2b5401d807a003c22e801708ae6184031803d001e117400b9029008e0fbc22d900d226e1bfc071873b091e065c0948eab30c225d449f8841107e0e1c440804502b60074183832d06560d3c1a482d1217e59343eb804f06320f4416a943b0ab6428a00ec02908fa4dc2005c00f08b600f4007845d002e40a4023804b30c205ec0948eab12ea20fc41d93e900c6024c0ea88390d2e3c74032804f007221044409137201a4f24b8d801d06a213dc91a87010015019608983ab0cca5934022900d05a20b9c17c943b2062030410883e1246213dc2b9406385220a540278665226d0186260883f1072204434b810920d5003e00b8eb72dde5ae41c38061007a003c192861e80c3118c75b403d807a118c00b8061007a018c1e4400f8a5a003c0184063843a1cda007c00f03ba3b9c950403d802e018475b83a330c20eac0278291070e5bbc755803d008d018600b80611d6e4b9422b83c880c35ae400b404fa3fa075483b4047a09607548d040418f8a175c3a48372807f42940ee92aa806300c4825403d825205ec6ef403183ba46ea016c1a517fd005e3fe801708ba06a479081dd2085005e899905b03ca06a422e87fc802309242b0400fa096420c82d9099127e422a003cfd300ca003c7e284cf0a1e5ccc032800f1f8a133c00b804f1eae143cbf08701023a15c42958031005a3f3c03180071e2e0044779812300d6012c74b861d0c361864bbd8ead007e3f2425088bf118a1fe4440803d1da603b42ae83071f3607b408180b7069900c60f78017800e3c5c0088ef3024600b47e78063008e20ec0078fc500ca1864018852b002e3f2401f976d1d5900c630d861d000e3c5c0088ef3024601ac02587f9001e3f1403284cf14d23ab40488fd31da6143cbeb402d80ca00c40168ed3001e3f1406f9032806301047e480071e2e0044779861b0c3214ac2d484a1118e210c49a82151f8500b60038f1700d600447798123005a3ab40208fc901f214cc0184041801e3f1403297d91fa500c60258030807f001c78b80111de6048c0358065009614ac29e8ed301f200c60488213007d00b60078fc500ca12340168065001e5e447e24011801e3f1403284cf002225c475640118062065c032806100223e6c0468fd9097260147e4401180c2003c7e280311d2e00447ec84b91f925cec0714011808200c40cb800f1f8a0194267861d0c2e01b4415801100ae01a415388651eea216c1c4406d8082003c7e28031032e01ac03284cf000e3c5c025861d0c3621ac03481131da6024400888270ff604840ac401180620104008806480c30104018806b001e3f1403284cf000e3c5c025806100de208c43180771f36040c40688f100da3f640348011823a044c7ab8ed3009e0044bac85331f9101b60208031032e019430c861700d901de0188197001e3f1403284cf0c32047c1cd8d1f054601da037c041006201ac0078fc5000e3c5c02580610c32) (q (ReplayFast.packedGroup 6 0x79c346869102961d2c65a410b9a8a63cc6b140978fce005c165800d18f611043678d6b09ee389c2da809702c20f8c2a08e7b0282093c06d4097808a51ec6948c170952107411781a319b2079c3a9884f012e23fc30940ef808a30e462b8c2f172e677c2da814b045e068c0f38613109223d2064c0451a52305c0d1889e80f7593c6fa8e16802f1f9c00b8da3002e01ec3a887f11cf501ee03d810d07d901ee5bc807b0596045c72f407b8df667440228beb0bea380a00bc2cb002e1f9c69882cb14aa0b2c3f88d6b1aa600343be82cb33a233b42d988d904a6032461c40178fce1fc400687c900f61bac6d580ef19e201145e781a3002e311422185f91af503be03d8dab001a10fc38d83e30a8216d412781ed0efa236203dc07b01de67442dd40ef87da39ac5c382cb022e389a03dc07b01de0fb421f8751021501ee08c875133a20b2c574811700f5046627485df33a21efc006875f0c2e0b2c3f782d100f6045c072836d221e005c48081a10bb615ec2e18814822f6744022823909d2177c00687ef0b6a5f1487a85d508ba170409e89df044103be00685fd18d203bc086c43f021704340b040ef96de011468a81ad002f0db488782b508366582006c7ef0fce003400b8b8a819f17ec64e4017801a17ec3548017001a17cc4e2801280ff17cc00940178fce1fbc0068b8b0bda1fbc5b5800d822e003407787ef02161a7421f87f1063e033c64e8c0707c6046400b807f0be6353a03fc6d900fe0ceccd7892b0be621c46308421315901fe23380852a2e17cc03f8c60802f10fc0b086cf0c460d4c00b8f0d29bd046600681170e69033e08b87ef0fe20c7c006810b0d3a10fc2f095952af604642ac85ed019e319c05d89ac82331d540f641178fde042c34e87f1063e10fc3f381610bfa0436b778902801b1fbc085869d087e1f04165800d33a21b3408695a302c20f8c09796ef3006119c179832709b904363f787e7059635bc085869d001a674473681ab087e1fc418f85fd0b82228c63f842123c100363f787e702161a7421f8daf1c560f8c2a0824f1caa228c73f857d001903be3f787e701dd042e3f78387008a1f9c0778c9d183503be2fd85f51ca9033e3f784111aad01fe21080bb208e421c83d817b00fd021606780ef0e2a011404240ef8432042c086804501de11743c2410b819e1d5c3a48463079503be10e8465019e0cbc085821901de188408c8085106604344e280770e92004c1e585f308aa2cac1fe81b2810b086422e8084821b20cc4e29563021903be0b8821d08ca033c197810b04320114b2a871532be566c3a4878d01de045c3ed811907fa11740d94119a04a474c18b90d6822f011412782e30bba558c26d84f509d200d4c0a811703da046422485f71a6504666328e731aa6373c362812b11964bea08bc5f30be239cc6f08de91a7a37cc6bd8c4d0d7e1b8c32687bf056e204c61540ef81de558c08b8cc30be232aa08bc5f30bee328a067c45d019d044e18880ee819f087410c846502e20f1c2e283bf0226045c13c80cf0af204642a885750235047e34f999c82370114086411985021324cb384af143d045e2328219022617141e3817102160874116811704f609fc2bc8575008a004c39585f30be20b8c5a480350dea128c6d34117877e09ac0b38541008a03fc97286211cb20c4c022801301fe1cac2f985f117022cac5a487830f7e0db4ab18b570af61dbc2d685af2e8623dc24a8e9082270efcc42962502ce150402280848217042c02283e30216011422e8ac882171174231810b078e15d407f92e5077200b2085c45d04320214419821908ba021423189c50216004c2f985f131ca2d22086c0130be623ca085d6ef06f603fc2b385c1252e08d494f40858fd2588cc8c96250fce042c4e280130be22d0c5a38b41010a2d12085d62302161714009410b8be217a459e4109884e53ca077c0ef0be6554a083c6a90c424b843124105817a0c02080c01b02a903fe02280e481970a5406540fb85920ccc2048334819f0dfcca740cda4be49541c9929281872cb45bd831e817f61ac10081fd215102beb228ff6803311941b180af08b6006439081b5209e033cb848eb6815f1fc42f180fb017e119407f87c5018601144e281bb08b6118405740c38f8a03ec3f880bf019a11941ad836306ca04042e991b308b6118438887170e4211a4b278319059e29dc06186090c1e06dc41685311759040607d80bf08ca03fe22d877081f70d9c1b1949130b61c442c740bf8fe2033405f84652a420d8c061872108b608ca05fc0bf304a0d8c22d8902817f02fc2329894817f0a7c05f40af86b60d8c232883d0e2202ba05fc4652e1204bc066835b06c6116c23087110e2e1fc43908233018602bc1bb9341017e0ec2057c469049602bc18c40cd88ca0d6c0f780fb236603fcb779709046e0d8c8dc80cd070e08bc5e998690072118438e8721218e30146658aac819b03ec07f96ef025e4c7c0f7836508b61c4438b804f019903fe07d81ef06c60d6c8dc91b308ca116c0f040fb88ca061c0f7835b06ce03b499f802b005202a437784810bce10542f1405380a63a14914408b811637442f48dc8811717c404540f9982e03ce2f98bf281df33242f48cc2807f00fc8f740e9964e108c5c440e581d2039458b40e9961217c4b118b0481cb17cc58440df8b0e) (ReplayFast.packedGroup 6 0x1c1339941170a3edc07284670c9e0bec65883d507d60f0c1df810708723ac406187630e0d025e34d86a3057a116423383c30a1902260c381ef2ad2035cb77877103de03ca043c00704a101b689181db2319003e21e825d012e0f8c3d581610a0a2f9c007406b808a1e2cb12812b2c3619e43f487eb0f8604dc0c3806d00d66094a3a8a630112021c0ba90b91c3612b433f812d0de63b5c5488a9309f603546fc82d113be04cc062825b1a2e02b4a2f9365003e0822035d6250f16061c036806b02720df445b983c8273001c0c386790d461a5402289df0266111422d845705fe1bcc1e4406ba8ba01aa09bc91728b2035a099c18713be0782096d6250fd21e2c3f58137011242e40c8867f247504aea5a84630d0e0c22093c5f30bf62e82066c0cd1ebd0496388871708d1046e1b880028233001c2fd8520822f045c08c907d05a641c208cc2d905ae491a08bd25924f60b54846405587765712013c0270c1a0152086c6f50b0a19cc32380568217564c87340f38bf23f82077c01b0b221752014c02f00520f3c03840dd88561aa2006c00d0d52037460d80510be22fd206ec701001a5ea206dc3e306ea1e34c5040d383fa10ea068d1af03fa4842064c2151d6900ae307802a815b3e7404cc2170406438204bd82502c100ee01d817728bd00f600387f4805718348894025800e178a00bc46913fa0c62003c0252c1a104421b837d2c1e651c00b97c5000e17ec2f98b93175e125c5f083f717dd009600387ef0f8200940158017007a025c04c87d70fb21c0402285c1209e41cc2ec85d51fee1d5c3a4858901aa1264c698a210dfa1bd4141409988ba00aa04bc025000e01be3ee872a807b001c2fd8025007900ae0158025000e005c02285f30bf62f82015c0070bf600ac0128007007b1fc400b804501e500ae012803d000e17cc01580070fba289cbe284968057003401280070be617ec00b8045005500f6022801680571de42da95ff17dd00963f8843f000e00343c28161049e0504b77802533a200ac2da85f3092e036c71e86b70ab221cc01e8e3a805710fc00680070fe200ac2f98dfc80571ba41d64025800e1fc4951800d000e10fc2f686e90be638ba00bc00d000e01bc00b80e533a210fc3f887890dd217b45b3401780de005c21b97c50821005e04b8007005618840068779004a0e2c20d80070fe2005c3ee87890bda17dc56f86b31679009601280978fe201bc01586210fde177c04b80b9164a644c220845d08b62b6419f85c10b4d025e00386e7001a1de422482b707164db420c896525de22640d094468057001c00b873500560b1c04c406f800e005c389402b80fe001a012c0070bda2c8200bc0170fe2001c3ee81bd0bee2d0a00bc007001a00ac21f87f10ef201bc35b8017169e0dd4012406f8be62d7a015c007001a00ac04b806f0fe22dcc3a18b6880df01bc35485fb000d01be4e280070fde0034072802b012e16d40378779015a188437380c90716112431687f1071a0e3c06d8b7281931fc459240ad89d60ebc061814716e5025e3f88b508057005c5a7865d2bde24b4482816509c9005e2f998f316b5001e01580070fce005c0068b5731e62de2031c5f516c900ae00387e70fe22e1a003c7f1002e001c01580630fb2025c16587e71ad6108405d800d0fde389c2da85c12121025e16587e71ad60ad4210801701760b4427b8e2713ce05840644063800e0b2c3f3802b1ad61084168801709ee1fbc03197552a2e034cc189799012e5d1c82840978fce10fc0228187182d018e00382cb0fce00ac6b58421002e02ec849843f08ba0114835822f182d00ae00b800701760b443f384f7001a1fbc2ac8063012e02b401589a52f32504432c90a48057428c93580d301a2020c0158262815b003400b8559000e02ec031809705a21f9c27b82cb0fde1f6405689a50862504445190910842358a056c7d9002e156400380bb05a21f9c27b82cb001a1fbc06e908f084235142da85c12141018e00b8559000e02ec16887e709ee0b2c0068063015a03bc3ec80dd0216423c83f842108ca35140d381d70b6a5c24850410b8fb21f5400b80bb05a21f9c27b82cb001a1fbc2b79073134a5044085908120f616d42108d4482171f044b195a706461bf4264854c81df03bc851908305c2116c232855e81df5e64c2d9286815b093c00b8559000e02ec16884f70fde0b4c6aa80ad01de545cc18979902ba3c52077c7ef2126428c22e89a5282215aa056c04505a21f6406e8983015a2694116860d02be504415740ddaa2e60c4bcc89e704ed02b64c19a0720c5018e16580170fce001c00680ad01de156405d82d109ee1fbc06e843f0fb2117402281cb00c6000c0c385cc81bb0b4c16880dd01a65e6449092a881df156405d86c50c6224ac46688713182140c6ad86913321037612782d3130642544909318815b197454c8e5e812f1adc3af865d015a30ac34589d480c72a5472f4007802e001c21f80970fce00343f788a30ab21adc0b083e30a825bbc127806331e623643be8e0280c738644398e77007b1e34bdb4007802e025c2ac87e7059600340778045002e1f9c165800d0882042c01e8beb176a1074003806317f100f600682cb002e1f9c08584f701ba00f468340dd802e08bc36784410ab21f9c3f780dd083a0db40d188f911ea22644249937074a)))) (q (q (ReplayFast.packedGroup 6 0x17e42fa850f1e02471c322860280b7016c02e805f05aa19d2071c21f01c5063e10f947501024b5ca474189831e041c12980d480ef177403b97b882f303142ea40dfafd2037a0bbd51d02ee004c2e080850d0505de2e0951d010a576c02241759d1e2e9a0abc2df1445055605c8154828f164423d413f8846405a05cc0b90fd205d43c58147123605dc09f989b2c36057a0a3c94b02ee04fc0ab87e92c4a05d42d0814682ef1c040ca416589ee03120afc15f14422f7a0afc6a90fd601445ec410d97e617a45fe40e3814e4b4a00acba110de2fc2009c0150025027604e90db041e442a04ec217041a4792033cf9f239e083487740158be60274033815102be01fc071801503de003c0728485021a1cc4310410d8d960af422788f281c7027401e8067813a17cc0a8815f00fe1fcc5c38165021a1aa403380e50c0e188437e85ef16de117c59b8b7901c664bc5c040678fe617cc0af809d00cd04363f985f302be0274033815f02ca668c310809d0be605443f98b870d6a01fc07297a5278a1a9c4ac810d0909019e0338b7882cb17cc04e88f2801f003c46a415f813a057c01e8165013a05e2086c1a107fe0694ab18b571c3e63840868b8082cb027403f815f02ca05dc2f98b79170e108ca29895b122621e4a0681b303322e040c486212b32036c32488c101c906263619929088e062449141b396f22e1c35485f1169206cc5c081998f0606620d9cb79170e13ac310980900c203920ccc57f26fa062639680e482ef02740bb81798be605420bbc7670be602745ab4165813a17cc574415f8be61fcc04e85f5002902763f5809d2c4617c45a187e90d6a2d143ae877d0b66057c3e68959120a1e540b1c6532c4a2d0204ed6230be2057203fc07f013a2caa0afc15f01ca1064253415f82be107c04e807f03310276b11809c82bf05941c381af02ee057c1b69625325e18840a8997512ce11243bc87bf02ce24143b1838702c615f4c2a8fe512720e3ca908ef682ef05dc0b2836d02ca1efc329861902c663e40094177883e140458e416f818a176204bd60d012d050e0a1870102de075404b960d00d618ac3c5869d2c3605dc2fc817882ef1ad4c9485f91a71050e0b780972c1a050c35a870103aa1dac0bb81dd19b905de38081d50f16586c2fc8ca682df01ac04b8045067610f4073c3e3123a02142334097800e3154380809703aa17d403a4097800e05fc5728c25008a025c2e78c07186a25241f28c7e812f17ac625962318fe17fc03a4007800e01ae380803c800f001c3c5961b194e17c403a400785a21c0419f806b012e651c0d98006812f1a7420d842901cd01ae1f28097067e1ae4380869d01ce38544ad891b0d8205dc3c5961b0d3a2d14117806a81cf05bc0c4804503aa4e7c9ce983d08ba116ca2c80ac812f039c1f2869d012e0cfc35c97a512b6246cb1186c11b79039e159878b0e02039c0c483a90d3a01141b6814b147e0752073c2b3067e1e2c3b3824701ce093c2aa81d707c65edcb778e7483af1c0434e860702ef0754b118045168901d65b0807503d601140ec8e550bda301c71a407582ee353c2128075197e075c4a981f11caa0766b1181d91b9507c615b84490dce1f8a0ecc1eb008a0f942fb8e5480eb07ac6a798851caa07642f685f712b638d46e589131a9662c427580eb092a1324723993d04d6645497e807483d72fd42fd8e550f16586c2fc8dca83bb1b6415441d996c2075e0bb99331bfd0756006831e836306c4a2c93a281c7192c0714067970e019c01e40e391d24dcc331406787e610f4002815102c223543c38375049e038c5b799e90c96019a071c7c5062a038ccf595dc802b054400a8b8a83a702d4aed803c839b084c36d41b1858e5252074c4df1d31008e3e281b10045001e00380e8837b001c32f4051800e01420dbc0071dfd06ce0038254835f001c13340d9800e03620d6c0071f6d06ae003879c8353001c1b441a7800e08aa058c0070161038600380e0834b001ccd941a3800e3ca20cec00704bd066e0038b908137001c04d4199800e3df20cbc00728a1065600385b88327001c270418f800e3a020c5c00717ed06260038b888307001c73e417f800e31f20bec0071b5905e60038df082ef001c7294175800e30620b7c0071ad905ae0038b6c82d3001c5734167800e2d8a0b2c0071651058e0038b5482bf001c5bf415d800e2d1a0adc0071c59055e0038be882ab001c60e4151800e2e320a7c0071779051e0038c0e8287001c66d413f800e305209cc007195104de0038cde8267001c72b412d800e393a095c0071bd904460038e92820f001c64040f3800e111206ac0071a59031600385e68187001c36940b9800e302204bc0071c51022600385e480ab001c3ba404181ae5bbc02a81610081015602a8203041e470a02ad21b03ee4772020c9b5030e07bc1d08041000e1e2c33c983d2c360ca46588266808317140038fb704ce26d40c381ef0742035cb7787710112039402a869b0d461ab416182bd057e0d2c22c80710082020423382fb07d60efc75880970172091420f836d2b1e2d545b6983b16fd01560038fb704ce26d40c381ef0742035cb778771011265045c280c302220d4c1ae80ed020e02ac06286950dea14fc18184611bf21fd43c3805500a50316003833b04ce03941788b23005a577c1f58eb08187) (q (ReplayFast.packedGroup 6 0x6842f98e83002a05540dc87dd0d5253044ad8913135e2ee40aa81b90d5253044ae884d12a64bfc9688959110a256c4898015016e17dc0af84ef0f8a0b443bf86190ed21ee41b6993b080e24e415882bb057204b40378451173e0e640a58af50b061604a4381851c22002432b893c80df17dc0af84ef0af605e2010c02117250056037960d02aa06e435494c112ba21344ad940d0be617dc0af80150336088c0d08ba117260424c048bee82132e4c0cc81ed017604245f0419b9726088c0e181c504161924010d4ed17dd00562f983f9060e0054317819a802b0c1c2f9815503721aa4a60895b281a008400a8b930afe2fba0dec0c5014500860aa85f30bee057c16384ef0922008411181a10d6253044ad940d029e2e4c0de8bc9178e03fcc9f8bcc837b0554a60895d109a256c468842b017607a430785030d2210045f7402182aa1a3436c86df029e2e4c5e48021180506e62f98bae833700545dc418b86da066c203415582aa17cc0c540b180d6037a052c7010161025e3808096807b029401e41b78e02074a007c00f007906ce38081b68357167401e419991de00f20cad3ab0079006600c803c83270cc401e41918b7e00f20bdc4e3007905de380853a82d7142c01e4169875e00f20b1ca0500790576557803c82b3149c01e414f863600f20a3d3d1007904e6108803c825b147c01e40878e02021a095cff9007904a638084f8824b642c01e40598e020162091c41500790486402803c823b103c01e4115880600f2088c48b007904369e9803c81ff1fcc01e40fd8e1e00f207cc6f1007903be364803c81d715b401e40df8ac600f206cc7eb00790336380867681871c0406140cb8e4600f205fc7eb012d02e6c0184668163049c04b8ba70bea330a04bd39f309e025c9ce80b1007a1fa43c5983d083210d420580b9000e309205cd6250fca1f7405c81550bf204e205cc6b501721f446528959120a0bda05cc1bf0bf22e8a058d84f012e651c32d4097812e116cc1e4097817202c4183878b017e586c3f296250d46025c1be93a303623b2ca3a90b90057014c188802b0e7243aa05fc0bf2c8a0e0c3c588b6812f0c1c01e80b10fd2025cc9c833f008a58340b48adb037e2b8205fc78b073a0c1cb1298511f75007e00f81fb03fe0c3486140b181620c1c05c81ef06fa4e740d880ac81731174c1e40b1816202e401e86b50f161fa4006875d2c361f2c392815e817364e4b11803d0d6a1b7402280ff0ed21fa4313937512b6246c3608163168902c63ee8155317e588cc9c804502ba17ac0b540a5814a051a057c215039900a63e2802881472714077408b8ba201c203dccb10c7501de4e286d680bf263424c4057808a06f201ec0a300ae0f9401e8dfd007a17cc7134057808a2d4401ec0a3007a015c3c583a900bd015e03d803d2c46022c73285f100ae589420f836d1bc664aca5f4057807a588c2f883e519ed00f601e85f3007a4a8c051805f0146015c03d8c071a9a10945af405780f600f405194e712a601dc68680af180e35340f88cbd01b617dc6e484ef01d662c46a586fd26aa4bf444e84c90b0e015c3238192815f4a8c01e407781460e1c02f403d8146194403d8077292635ac5c3803d12b264ca01ece5100ee10f403d803d07e61d9c46e83b31ac101de72880a300ee35ac603873e80ef01ec63d876709fe256446e8d6102820f8c87c807681474a6c0518e79213d028e73c80f880cb15f43be878111c2019204ecc0704c901ee03d8111025a1e2cb0d85f1025501ee2f9812c80ef0dd4a13803c80e701dc90d821721c901b637c807a80d3115c05798508083118402080252c02004a020c0132c8a010447680e5270e5fcc066404183720064cc181593052524c27c401988b6010400c87eb0fe6119400986552c020092020c72108b60064354835b0c420d8c23280413232014c312994700d9010600c87f308b61aa41b1835b06ca0d9c2328041036a5c248d98125015e11844f880e52fe601a4066813503222a8c01280c5006a01cc06f409b826a04f455f83c906ae4dc203bc20332b501b611980d9089a014a034ca25218e0e3c05f405f808a2d7a01fcf91232500de399829b1ce900c647d94b508ba00c40c689c1047a028c087805f036a5bbc04e86a900d23c4c0af860b0a8a00fc05e965280631174232805f00621fa49e199192c4a18cc01b86a9000602e4c4281d50a6a0434958911725164d9c1888ba2806f4f0c10285ef000617d45ac403180ee117402f846500060814231809b0f1e00dc296806d016200c48c640b182f602c41ed975f070e0e3c14a96b922bd02c60908129024656f4899406d840a424c8dd91e3250244240bd83370be2032a01bc003040a52d447d846517ce04541af83f10826047401b92ab23764a042d180ca806f000c03681ab0162436c89991d901fa0c4401b40b187fa04a40a7842b07b5026e22e805f0006081423184650c6600f404d8be7022a13b420980b1023b4a848bc81db23c902c676e81bd0a6a4aaa04dc003040a14d401f40778026088c513405f804a088c009809b0e821d3c3a4837302ee0314274802905c6119403b811d022a017c0f18575016101de012809b0e821d3c3a48507018a13a4b2e807680bf0ba475d405d81361d3c0f783a1018a13dc012858901ae6094ae28a4f05d6083c101912501d2) (ReplayFast.packedGroup 6 0x58340cf86c315d1018e0098b65012a17d4004404180da004c03184332caa01041f180b91db901b6031806d04ca01fa036c3f90025018e005960d00da018c31080e500e2002c04b8ae930122de2031c06d0016025c039807500c6002203ad36b08b60102039c00b012e01b44a140718016025c037c1510be6059a036c5f309c9019e04b806a80cb008c004801313be033a02ec1cb004500c602697e5015204e2017d74701d1008e011802500ba019401780312dde00243fe83a100cd017602e800b00da008c00483b5142501b6011878b144d017605f805c80cb1f0c02ec023144d00be0118009006200947554023805e088c011402f80621f1400496ef044601940094023804600c4004882f0bb2017400940238062003c01182230015008e036816d0f8a00bc27784f50d421ab4171800900461d1c1e3983f01ea11740c3406dadde13a411181730026587404083f5018a1ff2034c6a30d5a5254049854280b701c405790cb0402466202bc2170406438a026c0ab0a725f92024c9a3199d007e21e84350015007604485d10f8a0c52007c0d7044a0022005c01f08ba007c232800f00de263400581af009a0074469849f0c9d007600581af003e119403799f10026118c00798810396002402481a729ba52d402d8057003a026c4ef405bac4a01b2024c00f0bf20022005c01f00de003c004804906e201340058472809b01bc7f8801e8093007c0378ff12c46003c00f846300de52d44c683c900925ebccbb89df08a2026a024c00f00de26347fb801f08c61194a5a8049001267c481d8215001646b488e8305208e46a4469832d080a040c183823f234e346c02d9658809367c40048473093e043c03d82610077045c01680298bf630ba00fc029001e01bcc4081cb0026002401d81af0092589400f8353236601b42fc81a6803f004c007800900de00a401d8049045e58944c68467263e298c6ec804d035201a4804801f03ca0d5200fc009061a007c1d08614809b0124007801300de00a401d81af131a129434940498052003c0378013001200ec2fd81ac807726340048073341202341d0812f05b900a622d808300fa01d4079800f00de072c4c680130012033c2e8802902920124d04808d02760d5408180d308ae4664025913f244a116c0a482d124220a5401d83071b42036c104404980ea004c22d808300520524007800900de033c07982d10e16011c12d90e7244a419489f80490122115c9088181052a203c40d804c808f080485a81df204d00a6007800908b600a405680750e1601bc0e580130106033c2e8807d01e60b44c40898d042e080c038901d2892023c02383bd078a14dc4c4834910f64fa4026c1650181011e0048071026a0ba4101825b042e116c056870b05a203343f483eb047602f429180c705ea0e1487890eb098a013486f8047060e537478282312a7607ca023c009008e0ee470d40cd88b602b422b806b04765894765869305ea050c3c980cd21e100a60078009040601bc046845b001e00246ec808300ea096cd04813b0396004c06785d30ba201f40799881131a0854822810301ba3b2c0d9806b0f4200a206ec2d1233e0d0c06d91a30e0613148ce8da12f120c1c762823081b7148c03596250199033ea1980b7042a023475a4083ad3201ba03ec457001e01bc03e9a090106003c03780d901e6072c4c6811d09de055a041c0a701da020c04d407d819e004c0078009045e01f2067c0d901e6003c037898d289206440ab40b78eb250ca03ec071021501d6007806f131a0e843f680b300120d54038c0af0406085c860406f801e00240378071136a0e840c3407180e201bc0078187001101c6009806f00e21ff4007805d001101c6007806f25ca035c004406f801e00c2032c18700120e8402e87fc8043130c6b440158bf60022007c0450025001e003817e801b041c19f8136801300240068c0b001200345f581550012003400a8c11001e155c60d80ff0c9667a4127859e802b0554004800d18161d9435d800f01b62e9c1f1837517f22facaeb895b12b221d446e8d6102823b7473a885f083210f412793330c922e5c03e8124801f00340048bf9176a055400a8bbf2c1a2e5c35492e312b22374007401582aa00840068009176a107c3b48015199d008607f800d00122ed41b68bf90d5200240068c1b176a05540328bea802b256446e86a917f2003e2cb8bea801b5894b11815f001a17c45f8400d81b2588c0af87e9001a06fc0aa400982aa003c01085f31ce200543bd87c500121f74354894902ea036c5f8850100ea0414aed400f801e00862f98be0801f005400781550042108c2f98b928043055400a94e712a607c400480ff0be6033c5d080db17e2155c5f7400f801e002200ad17b04ca002600a8155037200248bd89f51d1d00260dc8155001201bc03887690f9e256ca0685f32b3219240104071801205540dc807113ea17ccc978ba080e300548bd406f82aa03740dc4009802a00240d18e830efe06e42f9806f17720e2c5d0406f9d0605540dc8769002a00240d185f702be1dec27787c50be61dfc30c86fd00de0c643588bb917260db455c813f0af666a2037c4ef02aa1da43e7895325fe0ac416282c900e206840c58bb880131f745138e830efe186400a81b902aa17cc2fb815f09de00240d585dd0d6a2ee42bd8ab88013))) (q (ReplayFast.packedGroup 6 0x2d43c596232b56014400e978f22720f9a001c0450022022400180a703a2073c09e81b680230f9403586050055003e00a8457008a0dd422d845d01fe00a4baa8011001e0f2410f817102de069417186ad09ea00d40ca824d009a03c41d5802e801f003c1e383a8801f03fc22e97b7001e1d2401680c5119e64142de85c8805b09f4015c0c5038d0046baa83870112403400180a703a2073c09791291dfa152400880368053117497e8227003e1704c18956b018a088403c856a802f002c022800100110046183872e801b0b6c003801f002601141c383750e5e00acb95800d2f6e089401b83c90f1a06ecab583ab06420a0c0cc80812041003600996ef043e03a2003c6ed2dde031a000c1ef004600040f7800708c652d422e804e800f000434180bf00d607bc3e380010026099402d83a1000e0d54b068019001a0f24b26969901a200e4554814901a6040c14a92252332285c0259714801b07bc3e380010026099402d83a1000e4c7c22b89d28003000422e960d03de0994000818d08c610bcb2699f12f5e119400380bf007500060f780012c8a04d497082cd006a001cb06801726c24e0c04f80132dde274a000c01103de005c00682652c1a001c05f96ef005207bc6d0984b0026011c89f94330a9e03142fc85fb0002065c6558c4d085a03f2014d6ef000e5834c258013286602fc05880c4802f07bc003972d00a5004600692d708b60b1c05f8011066a010c07183c700aa0eda008c06b01f1003609a81ef04ca583400387c7124a03fcb26800d08ba116c05e80132dde00a40e48017020216443d38011065a00b4a198209018a143c0238f8f0eb500b63e380bd000e1174b06803c802f003409a81ef000e11743e396ef0052072405e960d002e00cc016803db096014a016c01308b61174b0681ef04ca2494b2680ff0f0e001c0a4943302a61e9c0528209067e5a243de822f143900a600981c501420094a1940178f8e5bbc00980bd081a117407f8925026a0df4b068007017e00d40e484f30b0e148c0088695009250cc10480c50a1e01b423c4011881a117407f960d000e017c0618011309614746444011802603fc00387c72866005c104400dac1a07bc13289252c9a0fac1be8007017e516c972802d007a1194bd781170051001e00680070011003617e8012800f0104008805b03de001c2e2960d0082003401ec03d14c6006e00c84668023001c2e2818f000e4b8434d9361001a07bc3e38459008202fc04385c51b42032ca3380f72c8a5834132805903de5b2c0348203042a00446ec803f231e464423583510b6e114a003c041001a02fc3e38433002a004c0048063081a001c00d805b2d965164a3380812646032403581150189006e00a96ef00c6004c0048041003602fc003806b0f8e0054b77806300261034004960d0082003402494750102523c05b85d30272058c0ab4049af5a0204a3a400780c6068400a800900261064006868301fe01240598fdf000e1ad43e8895d109a08bc0f44049924a1f1c00a86832dde018c09a8787081a0024009837d0082003405f80490a461e9c15086e500ae02dc03380170ba218f4a7a40678012151405b85d106dd015e3c38683076e038a024c0150d065bbc03180ff0012004c22d8041001a01246e9802500ae519c040807680af116c02b8203042e0e1202bc203042e43aa024c45b2c1a10cc492964d07d61f1c00a8683017a2ac407f8f31001202fc009800d2dde3774031840d083201042a78da10e16019c34a86a10daa02dc06280250a1e001c024895b12361c1402b806da66a05da02bcda1026200241178e1b07f607ccb8a805680cf36843e396ef026a002400980b7002f0314289801680c700540114059a13a5fcc233404188ba59140068041010a004c1798044808311742e28463296a013c0c69474802b10cc00a403d94c651d40948466801b4b5c22e94c3008258349de800d007a0574071802500b100f600680bf00d64ef496b801300820024a61868308ba4b9400dc0e31fbe009405b400d807a1f1c020801b00ce0df4a6192d708320034024895d109a1174163868307d64ef4b96852308b65834492964d15621e3c2c881a10026002405f80a3018a01b4b95832d0632000428c8d170682080c0f38a8f1e7617ec031406d80824b5c22d80bf0d32055a033c067007b00f407781bc80c7282c0a58a6480b3004c004805b2e565a640644041a98600560228012801b530c0098045001a02fc513400da986004c02280092c1a02fc02097b1001a01ac34189252dde593400a8197031208bc89a4015a986004c0228014801b530c1638013008a1644004960d0f8e00640ae8193029e03fc1d0964d02fa05fc34e80bb0306094c117905c800f01040f7960d000e1a0c006845d031a51d42e2400d817e58340208007124a1f140f786832dde1e1c1be801300da5b2c0d8805900c602f40e281c31b420edc3d3820b014a1134006819d0d5d018e1eb8063001901b605f806d03de0264006844d014901b622d92f92c96004c02d96ef03c1018e0f7844d024d01062fd960d017e07bc009809d01c2035401181a1045e065c0ad81e7109623743c081328027004c037804101b1004e03190790026018c3ee89c51065018e02080d91066010407f80631716010400c8b57018a16d40e08b49025619245c580130b86) (q (ReplayFast.packedGroup 4 0xc0b096ef029a129c13280231fee0de423283e300d6051c3d5400180060014004800100160f8c0b084a7000e002c004802300ba26340979a092dde154c2e88fa4800f01ac00d4005800601141f1846700321e1400286d100d5001633c86f30e29000e0018005000e1e2c3c3806a800f000c002878d0012007c20c80d901fe001c0cc82de800f002401181a10bf617d408c81ed18ca310461f92cc800b0024000800b08ba0174011898d06ea001422b88b70a360c74b7785d100c9000e001800f000e1f0c3e281b50162287a003c00f008a001c1f2806a800f003c2e080070006011400f80d90242287c22e904f003e05ac0e381590021001e22b8015001e1704001804506ea001422d845d003e00941f2806b000e5cac28a8229044e2f5401380a1090600341e3817a800f03bc01284e9070e116c22b845d003a00441838169028a056407d808b0b16044425684790a1e345c16d8027000e1cba008c01d024603bc00a845708ba007c00880eb01be00c4c8282272dde1422008c45b08ae1174008401d88b6115c22e80fd01f2004668b800d004d003e03080448007005422d845d001e000c00887e9008a031400e8605038d007602280c5003a154c7f5811f1dca044c7d7401d9b62089a008c015001e000c0228375000a07bc22e806b044e) (ReplayFast.packedGroup 1 0x130006005c1f1878500021194002808501ce576c1e48abf00d6090c3d58903023a0434cd180210235001600b800302c25bbcaed80170002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37668 : (runProg 6 (evenMask 217) (s37668,get4 s37668 0) p37668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [60] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h46 h47 h48 h64 h78 h91 h95 h96 h106 h107 h112 h114 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37668 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3327,Z6646,(R u1 Z4 1)⟩,⟨(R u47 Z714 47),(R Z4291 u114 114),Z7412,(R u47 Z714 47)⟩,⟨Z1469,Z5035,Z1469,Z1469⟩,⟨(R u47 Z2415 47),(R (R Z5759 u106 106) u107 107),(R u47 Z2415 47),(R u47 Z2415 47)⟩⟩,⟨⟨(R u68 Z168 68),Z3550,Z6824,(R u68 Z168 68)⟩,⟨(R u91 Z961 91),(R Z4616 u107 107),(R Z7648 u46 46),(R u91 Z961 91)⟩,⟨Z1726,Z5192,Z1726,Z1726⟩,⟨(R Z2718 u114 114),(R Z5862 u114 114),(R Z2718 u114 114),(R Z2718 u114 114)⟩⟩,⟨⟨(R u4 Z345 4),Z3775,Z6976,(R u4 Z345 4)⟩,⟨Z1126,(R Z4785 u78 78),Z1126,Z1126⟩,⟨(R Z1946 u46 46),(R Z5374 u106 106),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2859,Z6149,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z560 4),(R Z3996 u78 78),(R Z7159 u46 46),(R u4 Z560 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4897 u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 Z2091 57),(R Z5667 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3011 57),Z6378,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3380,Z6719,(R u65 Z23 65)⟩,⟨(R Z752 u95 95),Z4406,(R Z7449 u46 46),(R Z752 u95 95)⟩,⟨Z1508,(R Z5064 u107 107),Z1508,Z1508⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5782 u106 106),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z206 65),Z3596,Z6869,(R u65 Z206 65)⟩,⟨(R u68 Z1006 68),(R Z4690 u114 114),(R (R Z7737 u46 46) u95 95),(R u68 Z1006 68)⟩,⟨Z1791,(R Z5258 u106 106),Z1791,Z1791⟩,⟨(R u117 Z2744 117),Z5966,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z387,Z3805,Z7048,Z387⟩,⟨Z1155,(R Z4818 u78 78),Z1155,Z1155⟩,⟨Z1972,Z5409,Z1972,Z1972⟩,⟨(R u128 Z2905 128),Z6212,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z599,Z4050,(R Z7198 u46 46),Z599⟩,⟨Z1325,(R Z4928 u107 107),Z1325,Z1325⟩,⟨(R u47 Z2194 47),(R Z5695 u114 114),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u128 Z3084 128),Z6462,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3428,Z6743,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u1 Z814 1),(R Z4517 u107 107),(R Z7484 u46 46),(R u1 Z814 1)⟩,⟨(R u96 Z1541 96),Z5135,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2658,(R (R Z5805 u107 107) u114 114),Z2658,Z2658⟩⟩,⟨⟨Z251,Z3645,Z6902,Z251⟩,⟨(R u117 Z1058 117),Z4727,Z7835,(R u117 Z1058 117)⟩,⟨(R u4 Z1836 4),(R Z5283 u107 107),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2761 53),Z6022,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z440,Z3854,Z7076,Z440⟩,⟨Z1189,(R Z4854 u78 78),Z1189,Z1189⟩,⟨Z2016,(R (R Z5545 u106 106) u114 114),Z2016,Z2016⟩,⟨(R u121 Z2933 121),Z6266,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z641,Z4142,Z7295,Z641⟩,⟨(R u91 Z1376 91),Z4991,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R (R Z2289 u106 106) u107 107) u112 112),(R Z5716 u106 106),(R (R (R Z2289 u106 106) u107 107) u112 112),(R (R (R Z2289 u106 106) u107 107) u112 112)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6526,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3495,Z6781,(R u4 Z149 4)⟩,⟨Z911,(R Z4582 u106 106),(R Z7533 u95 95),Z911⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5162 u107 107),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2679,Z5829,Z2679,Z2679⟩⟩,⟨⟨Z316,Z3713,Z6934,Z316⟩,⟨Z1101,(R Z4763 u78 78),Z1101,Z1101⟩,⟨(R u53 Z1885 53),Z5328,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2818 53),Z6082,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z493,Z3880,(R Z7119 u95 95),Z493⟩,⟨(R u96 Z1222 96),(R (R Z4873 u78 78) u107 107),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2057,(R Z5574 u114 114),Z2057,Z2057⟩,⟨(R u57 Z2949 57),Z6322,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z664,(R Z4218 u107 107),Z7357,Z664⟩,⟨(R Z1420 u32 32),(R (R Z5012 u106 106) u107 107),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),(R Z5742 u114 114),(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨(R u47 Z3231 47),(R Z6578 u95 95),(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3341,(R Z6660 u46 46),(R u1 Z9 1)⟩,⟨(R u47 Z718 47),Z4310,Z7428,(R u47 Z718 47)⟩,⟨Z1473,(R Z5045 u114 114),Z1473,Z1473⟩,⟨(R u47 Z2421 47),(R Z5764 u106 106),(R u47 Z2421 47),(R u47 Z2421 47)⟩⟩,⟨⟨(R u68 Z172 68),Z3570,Z6833,(R u68 Z172 68)⟩,⟨(R u4 Z976 4),(R Z4620 u107 107),Z7676,(R u4 Z976 4)⟩,⟨Z1736,Z5206,Z1736,Z1736⟩,⟨(R u53 Z2725 53),Z5866,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3782,(R Z6997 u46 46),(R u4 Z352 4)⟩,⟨Z1130,(R (R Z4790 u78 78) u107 107),Z1130,Z1130⟩,⟨Z1952,(R Z5382 u107 107),Z1952,Z1952⟩,⟨(R Z2883 u64 64),(R Z6156 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4026 u78 78) u114 114),Z7173,(R u4 Z566 4)⟩,⟨Z1291,(R Z4901 u78 78),Z1291,Z1291⟩,⟨(R u121 Z2128 121),(R Z5671 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3036 121),(R Z6386 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3386,Z6724,(R u65 Z28 65)⟩,⟨(R (R Z756 u95 95) u111 111),Z4470,(R Z7456 u95 95),(R (R Z756 u95 95) u111 111)⟩,⟨Z1518,(R Z5079 u107 107),Z1518,Z1518⟩,⟨Z2581,(R Z5786 u106 106),Z2581,Z2581⟩⟩,⟨⟨(R u65 Z213 65),Z3606,Z6884,(R u65 Z213 65)⟩,⟨(R u68 Z1013 68),Z4698,Z7757,(R u68 Z1013 68)⟩,⟨Z1814,Z5266,Z1814,Z1814⟩,⟨(R u117 Z2749 117),Z5982,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3826,Z7058,(R u1 Z398 1)⟩,⟨Z1165,(R Z4824 u78 78),Z1165,Z1165⟩,⟨Z1976,Z5414,Z1976,Z1976⟩,⟨(R u57 Z2917 57),Z6226,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z607,(R Z4086 u107 107),Z7228,Z607⟩,⟨Z1329,Z4938,Z1329,Z1329⟩,⟨(R u47 Z2207 47),Z5703,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u128 Z3090 128),Z6471,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3452,(R Z6755 u95 95),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u65 Z849 65),(R Z4530 u114 114),Z7506,(R u65 Z849 65)⟩,⟨Z1568,Z5144,Z1568,Z1568⟩,⟨Z2666,(R Z5809 u107 107),Z2666,Z2666⟩⟩,⟨⟨Z270,Z3665,Z6907,Z270⟩,⟨(R u117 Z1065 117),(R Z4734 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1851 68),Z5291,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2782 117),Z6042,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z456,Z3861,Z7085,Z456⟩,⟨(R Z1203 u32 32),(R Z4858 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2027 u111 111),(R (R Z5553 u107 107) u114 114),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2937 121),(R Z6278 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z647 u78 78),Z4158,Z7300,(R Z647 u78 78)⟩,⟨(R (R u91 Z1388 91) u95 95),Z4997,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R (R Z2293 u107 107) u112 112),(R Z5721 u107 107),(R (R Z2293 u107 107) u112 112),(R (R Z2293 u107 107) u112 112)⟩,⟨Z3158,Z6541,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3503,Z6788,(R u4 Z155 4)⟩,⟨(R Z916 u114 114),(R Z4590 u107 107),Z7552,(R Z916 u114 114)⟩,⟨(R u1 Z1663 1),Z5171,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2690,Z5833,Z2690,Z2690⟩⟩,⟨⟨Z323,Z3735,Z6939,Z323⟩,⟨Z1108,(R Z4767 u78 78),Z1108,Z1108⟩,⟨(R u117 Z1905 117),Z5336,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2822 53),Z6106,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z518 u27 27),Z3884,Z7126,(R Z518 u27 27)⟩,⟨Z1231,(R Z4879 u78 78),Z1231,Z1231⟩,⟨Z2066,Z5582,Z2066,Z2066⟩,⟨(R u57 Z2953 57),(R Z6334 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z676 u46 46),Z4238,(R Z7379 u46 46),(R Z676 u46 46)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5019 u106 106),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u48 (R u47 Z2402 47) 48),Z5746,(R u48 (R u47 Z2402 47) 48),(R u48 (R u47 Z2402 47) 48)⟩,⟨(R u128 (R u96 Z3297 96) 128),(R (R Z6586 u46 46) u95 95),(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3355,(R Z6674 u46 46),(R u1 Z13 1)⟩,⟨Z722,Z4378,(R Z7435 u95 95),Z722⟩,⟨(R Z1496 u95 95),Z5050,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u48 Z2472 48),(R (R Z5774 u106 106) u114 114),(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u1 Z176 1),Z3585,Z6843,(R u1 Z176 1)⟩,⟨(R u4 Z984 4),(R Z4674 u114 114),Z7691,(R u4 Z984 4)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5226 u107 107),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u53 Z2735 53),Z5870,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3787,(R Z7018 u46 46),(R u68 Z366 68)⟩,⟨Z1137,(R Z4795 u78 78),Z1137,Z1137⟩,⟨Z1963,(R Z5388 u107 107),Z1963,Z1963⟩,⟨(R u128 Z2894 128),Z6178,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4038 u78 78),Z7189,(R u68 Z581 68)⟩,⟨Z1302,Z4907,Z1302,Z1302⟩,⟨Z2145,(R Z5676 u107 107),Z2145,Z2145⟩,⟨Z3060,Z6422,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3415,Z6732,(R u65 Z32 65)⟩,⟨(R u48 Z767 48),Z4482,(R Z7464 u46 46),(R u48 Z767 48)⟩,⟨(R Z1526 u32 32),Z5103,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2623,(R Z5791 u107 107),Z2623,Z2623⟩⟩,⟨⟨Z225,Z3632,Z6890,Z225⟩,⟨Z1023,Z4714,(R (R Z7787 u46 46) u95 95),Z1023⟩,⟨Z1818,(R (R Z5271 u106 106) u114 114),Z1818,Z1818⟩,⟨Z2753,(R Z5994 u95 95),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z421 65),Z3830,Z7063,(R u65 Z421 65)⟩,⟨(R Z1177 u95 95),(R Z4845 u78 78),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u47 Z1986 47),Z5531,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u57 Z2922 57),Z6242,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z619,Z4106,(R Z7248 u95 95),Z619⟩,⟨Z1336,Z4949,Z1336,Z1336⟩,⟨Z2245,Z5707,Z2245,Z2245⟩,⟨(R u128 Z3096 128),Z6486,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3469,Z6769,(R u68 (R u65 Z115 65) 68)⟩,⟨Z879,Z4550,(R Z7513 u95 95),Z879⟩,⟨(R (R Z1578 u27 27) u32 32),(R Z5149 u106 106),(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨Z2670,(R Z5813 u107 107),Z2670,Z2670⟩⟩,⟨⟨(R Z279 u78 78),Z3675,Z6915,(R Z279 u78 78)⟩,⟨Z1076,(R (R Z4745 u78 78) u114 114),Z1076,Z1076⟩,⟨(R u68 Z1859 68),(R Z5302 u114 114),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2789 117),Z6058,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z464,Z3868,(R Z7091 u46 46),Z464⟩,⟨(R Z1208 u32 32),(R (R Z4864 u78 78) u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u48 Z2032 48),(R Z5557 u107 107),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u121 Z2941 121),Z6298,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z651,Z4182,(R Z7316 u46 46),Z651⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z5002 u106 106),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2328,Z5728,Z2328,Z2328⟩,⟨(R (R Z3182 u46 46) u64 64),Z6550,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3528,(R Z6797 u95 95),(R u68 Z160 68)⟩,⟨(R Z941 u27 27),(R Z4602 u107 107),Z7576,(R Z941 u27 27)⟩,⟨(R u65 Z1694 65),(R Z5181 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2699,(R Z5853 u114 114),Z2699,Z2699⟩⟩,⟨⟨Z330,Z3756,Z6944,Z330⟩,⟨Z1115,(R (R Z4775 u78 78) u107 107),Z1115,Z1115⟩,⟨(R u117 Z1913 117),Z5362,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2836 117),Z6126,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u91 Z531 91),(R Z3974 u78 78),(R Z7133 u46 46),(R u91 Z531 91)⟩,⟨(R u57 Z1254 57),(R (R Z4889 u78 78) u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2078 u112 112),Z5586,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2976 121),Z6354,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z706,Z4258,Z7398,Z706⟩,⟨(R u96 Z1431 96),(R Z5024 u107 107),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u48 (R u47 Z2406 47) 48),Z5750,(R u48 (R u47 Z2406 47) 48),(R u48 (R u47 Z2406 47) 48)⟩,⟨(R u128 (R u96 Z3305 96) 128),Z6606,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3373,(R Z6694 u46 46),(R u1 Z18 1)⟩,⟨Z732,(R Z4387 u107 107),Z7442,Z732⟩,⟨Z1500,Z5054,Z1500,Z1500⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5778 u106 106) u114 114),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z186 1),Z3591,(R (R Z6852 u46 46) u95 95),(R u1 Z186 1)⟩,⟨(R u4 Z990 4),(R Z4679 u114 114),Z7718,(R u4 Z990 4)⟩,⟨Z1787,(R Z5248 u106 106),Z1787,Z1787⟩,⟨(R u117 Z2740 117),Z5947,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3799,Z7038,(R u68 Z373 68)⟩,⟨Z1150,(R Z4814 u78 78),Z1150,Z1150⟩,⟨Z1967,(R Z5404 u114 114),Z1967,Z1967⟩,⟨Z2901,Z6194,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z589 68),(R Z4045 u78 78),(R Z7193 u95 95),(R u68 Z589 68)⟩,⟨Z1311,Z4921,Z1311,Z1311⟩,⟨(R Z2159 u46 46),Z5684,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3075 u64 64),Z6450,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3422,Z6736,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u96 Z790 96),Z4506,(R Z7475 u46 46),(R u96 Z790 96)⟩,⟨Z1531,Z5114,Z1531,Z1531⟩,⟨Z2637,(R Z5795 u107 107),Z2637,Z2637⟩⟩,⟨⟨Z243,Z3639,Z6895,Z243⟩,⟨(R u53 Z1041 53),Z4720,(R Z7808 u46 46),(R u53 Z1041 53)⟩,⟨(R u4 Z1828 4),(R (R Z5279 u107 107) u114 114),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2757 53),Z6010,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3837,Z7070,(R u65 Z428 65)⟩,⟨(R Z1181 u95 95),(R (R Z4849 u78 78) u106 106),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2007,Z5539,Z2007,Z2007⟩,⟨(R u57 Z2929 57),Z6254,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z637,Z4122,Z7252,Z637⟩,⟨Z1340,(R Z4970 u107 107),Z1340,Z1340⟩,⟨Z2256,(R Z5712 u106 106),Z2256,Z2256⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6502,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3488,Z6774,(R u4 Z143 4)⟩,⟨Z888,(R (R Z4566 u106 106) u114 114),(R Z7522 u95 95),Z888⟩,⟨(R u96 Z1646 96),(R Z5157 u107 107),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2674,(R Z5823 u114 114),Z2674,Z2674⟩⟩,⟨⟨Z302,Z3707,(R Z6923 u95 95),Z302⟩,⟨Z1093,(R Z4754 u78 78),Z1093,Z1093⟩,⟨(R u68 Z1864 68),Z5309,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2808 53),Z6070,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3876,Z7108,(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 Z1216 96),(R (R Z4868 u78 78) u107 107),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u48 Z2044 48),Z5564,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 Z2945 121),Z6310,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z657,Z4198,(R Z7339 u46 46),Z657⟩,⟨(R (R Z1415 u27 27) u32 32),Z5008,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R Z2345 u111 111),(R Z5738 u114 114),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u128 Z3200 128),Z6561,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3540,(R Z6809 u95 95),(R u68 Z164 68)⟩,⟨(R u91 Z948 91),(R Z4612 u107 107),Z7641,(R u91 Z948 91)⟩,⟨Z1706,Z5186,Z1706,Z1706⟩,⟨(R Z2714 u114 114),(R Z5858 u114 114),(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨(R u4 Z335 4),Z3761,Z6964,(R u4 Z335 4)⟩,⟨Z1120,(R Z4780 u78 78),Z1120,Z1120⟩,⟨Z1928,Z5370,Z1928,Z1928⟩,⟨(R u117 Z2846 117),(R Z6134 u95 95),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z3986 u78 78),(R (R Z7141 u46 46) u95 95),(R u4 Z551 4)⟩,⟨(R u121 Z1270 121),(R (R Z4893 u78 78) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2082 u112 112),Z5660,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z3000 57),(R Z6366 u95 95),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z710,(R Z4278 u107 107),(R Z7402 u95 95),Z710⟩,⟨Z1447,(R Z5028 u107 107),Z1447,Z1447⟩,⟨(R u48 (R u47 Z2410 47) 48),(R (R (R Z5755 u106 106) u107 107) u114 114),(R u48 (R u47 Z2410 47) 48),(R u48 (R u47 Z2410 47) 48)⟩,⟨Z3319,Z6622,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3331,Z6654,(R u1 Z5 1)⟩,⟨(R u47 Z715 47),Z4298,Z7421,(R u47 Z715 47)⟩,⟨Z1470,(R Z5042 u114 114),Z1470,Z1470⟩,⟨(R u47 Z2418 47),(R (R Z5760 u106 106) u107 107),(R u47 Z2418 47),(R u47 Z2418 47)⟩⟩,⟨⟨(R u68 Z169 68),Z3553,(R Z6825 u46 46),(R u68 Z169 68)⟩,⟨Z966,(R Z4617 u107 107),Z7650,Z966⟩,⟨Z1729,Z5194,Z1729,Z1729⟩,⟨(R u53 Z2721 53),Z5863,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3776,Z6986,(R u4 Z346 4)⟩,⟨Z1127,(R Z4787 u78 78),Z1127,Z1127⟩,⟨(R Z1948 u46 46),(R (R Z5376 u106 106) u114 114),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2878,Z6150,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z561 4),(R Z4002 u78 78),(R Z7163 u46 46),(R u4 Z561 4)⟩,⟨(R u121 Z1279 121),(R Z4898 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2093 57),(R Z5668 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3013 57),Z6379,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3382,Z6720,(R u65 Z24 65)⟩,⟨(R Z753 u111 111),Z4410,(R Z7453 u95 95),(R Z753 u111 111)⟩,⟨Z1509,(R Z5067 u114 114),Z1509,Z1509⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5783 u106 106),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z207 65),Z3599,(R Z6870 u46 46),(R u65 Z207 65)⟩,⟨(R u68 Z1008 68),(R Z4691 u114 114),(R Z7739 u95 95),(R u68 Z1008 68)⟩,⟨Z1797,(R Z5259 u107 107),Z1797,Z1797⟩,⟨(R u117 Z2745 117),Z5970,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3806,(R Z7049 u46 46),(R u1 Z389 1)⟩,⟨Z1158,(R (R Z4820 u78 78) u114 114),Z1158,Z1158⟩,⟨Z1973,Z5411,Z1973,Z1973⟩,⟨Z2908,Z6214,Z2908,Z2908⟩⟩,⟨⟨Z602,Z4058,Z7200,Z602⟩,⟨Z1326,Z4932,Z1326,Z1326⟩,⟨(R u47 Z2196 47),(R Z5697 u114 114),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3086,Z6466,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3430,(R Z6744 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u65 Z840 65),(R Z4518 u107 107),Z7501,(R u65 Z840 65)⟩,⟨Z1544,Z5136,Z1544,Z1544⟩,⟨Z2660,(R (R Z5806 u107 107) u114 114),Z2660,Z2660⟩⟩,⟨⟨Z254,Z3647,Z6904,Z254⟩,⟨(R u117 Z1059 117),Z4728,(R Z7844 u46 46),(R u117 Z1059 117)⟩,⟨(R u4 Z1837 4),(R Z5284 u107 107),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2762 53),Z6030,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z447,Z3858,Z7077,Z447⟩,⟨Z1192,(R Z4855 u78 78),Z1192,Z1192⟩,⟨(R Z2024 u111 111),(R Z5548 u106 106),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2934 121),Z6270,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z644,Z4146,Z7297,Z644⟩,⟨(R u91 Z1377 91),(R Z4993 u107 107),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R (R Z2290 u106 106) u107 107) u112 112),(R Z5717 u107 107),(R (R (R Z2290 u106 106) u107 107) u112 112),(R (R (R Z2290 u106 106) u107 107) u112 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6533 u95 95),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3498,Z6783,(R u4 Z152 4)⟩,⟨(R Z913 u114 114),(R Z4586 u106 106),(R Z7537 u95 95),(R Z913 u114 114)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5163 u107 107),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2680,Z5830,Z2680,Z2680⟩⟩,⟨⟨Z317,Z3719,Z6935,Z317⟩,⟨Z1103,(R Z4764 u78 78),Z1103,Z1103⟩,⟨Z1893,Z5329,Z1893,Z1893⟩,⟨(R u53 Z2819 53),(R Z6086 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z514 u27 27),Z3881,Z7122,(R Z514 u27 27)⟩,⟨(R u96 Z1223 96),(R (R Z4874 u78 78) u107 107),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2059,(R Z5576 u114 114),Z2059,Z2059⟩,⟨(R u57 Z2950 57),Z6326,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z666,(R Z4220 u107 107),(R Z7358 u46 46),Z666⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5013 u106 106),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),Z5743,(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨(R Z3233 u64 64),(R Z6580 u95 95),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3351,Z6666,(R u1 Z10 1)⟩,⟨Z719,Z4311,Z7429,Z719⟩,⟨Z1479,(R Z5046 u114 114),Z1479,Z1479⟩,⟨(R u48 (R u47 Z2459 47) 48),(R Z5765 u106 106),(R u48 (R u47 Z2459 47) 48),(R u48 (R u47 Z2459 47) 48)⟩⟩,⟨⟨(R u68 Z173 68),Z3581,(R Z6835 u46 46),(R u68 Z173 68)⟩,⟨(R u4 Z978 4),(R Z4626 u114 114),(R Z7678 u46 46),(R u4 Z978 4)⟩,⟨Z1739,Z5207,Z1739,Z1739⟩,⟨(R u53 Z2728 53),Z5867,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3783,(R (R Z7005 u46 46) u95 95),(R u4 Z353 4)⟩,⟨Z1132,(R Z4791 u78 78),Z1132,Z1132⟩,⟨Z1954,(R Z5385 u107 107),Z1954,Z1954⟩,⟨(R Z2884 u64 64),Z6162,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4032 u78 78),(R Z7179 u95 95),(R u68 Z574 68)⟩,⟨Z1296,(R Z4902 u78 78),Z1296,Z1296⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5672 u107 107),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6394,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3388,Z6725,(R u65 Z29 65)⟩,⟨(R (R Z757 u95 95) u111 111),(R Z4474 u106 106),(R (R Z7457 u46 46) u95 95),(R (R Z757 u95 95) u111 111)⟩,⟨Z1519,Z5084,Z1519,Z1519⟩,⟨Z2582,(R Z5787 u106 106),Z2582,Z2582⟩⟩,⟨⟨(R u65 Z214 65),Z3610,Z6886,(R u65 Z214 65)⟩,⟨(R u68 Z1015 68),Z4705,(R Z7759 u46 46),(R u68 Z1015 68)⟩,⟨(R Z1815 u107 107),Z5267,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2750 117),Z5986,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3827,(R Z7059 u95 95),(R u1 Z404 1)⟩,⟨Z1167,(R Z4825 u78 78),Z1167,Z1167⟩,⟨Z1977,Z5416,Z1977,Z1977⟩,⟨(R u57 Z2918 57),Z6234,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z609,(R Z4088 u107 107),(R Z7229 u95 95),Z609⟩,⟨Z1331,Z4940,Z1331,Z1331⟩,⟨Z2213,Z5704,Z2213,Z2213⟩,⟨Z3092,Z6474,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3454,(R Z6760 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u65 Z854 65),Z4538,Z7507,(R u65 Z854 65)⟩,⟨Z1569,Z5145,Z1569,Z1569⟩,⟨Z2667,(R Z5810 u107 107),Z2667,Z2667⟩⟩,⟨⟨(R Z275 u78 78),Z3671,(R Z6908 u95 95),(R Z275 u78 78)⟩,⟨(R u117 Z1067 117),(R Z4737 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1853 68),(R Z5298 u114 114),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2783 117),Z6046,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z459,Z3862,(R Z7086 u95 95),Z459⟩,⟨Z1205,(R (R (R Z4859 u78 78) u106 106) u107 107),Z1205,Z1205⟩,⟨(R Z2028 u111 111),(R Z5554 u107 107),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2938 121),(R Z6280 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z648 u78 78),(R Z4166 u114 114),Z7301,(R Z648 u78 78)⟩,⟨(R (R u91 Z1389 91) u95 95),Z4998,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z5722 u107 107),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6545,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3505,(R Z6789 u46 46),(R u4 Z156 4)⟩,⟨Z917,(R Z4592 u107 107),(R Z7553 u46 46),Z917⟩,⟨(R u1 Z1666 1),(R Z5178 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2692,Z5834,Z2692,Z2692⟩⟩,⟨⟨Z327,Z3737,Z6940,Z327⟩,⟨Z1110,(R Z4772 u78 78),Z1110,Z1110⟩,⟨(R u117 Z1907 117),Z5338,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2833 117),Z6110,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z519 u27 27),Z3885,(R Z7128 u95 95),(R Z519 u27 27)⟩,⟨Z1235,(R Z4880 u78 78),Z1235,Z1235⟩,⟨Z2068,Z5583,Z2068,Z2068⟩,⟨(R u57 Z2954 57),(R Z6336 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z677 u46 46),Z4242,Z7383,(R Z677 u46 46)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z5020 u106 106),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u48 (R u47 Z2403 47) 48),Z5747,(R u48 (R u47 Z2403 47) 48),(R u48 (R u47 Z2403 47) 48)⟩,⟨(R u128 (R u96 Z3299 96) 128),(R (R Z6588 u46 46) u95 95),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3357,(R Z6675 u46 46),(R u1 Z15 1)⟩,⟨(R u47 Z723 47),(R Z4382 u106 106),Z7438,(R u47 Z723 47)⟩,⟨(R Z1497 u95 95),Z5051,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R Z5775 u106 106) u114 114),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩⟩,⟨⟨(R u1 Z180 1),Z3586,(R Z6844 u46 46),(R u1 Z180 1)⟩,⟨(R u4 Z986 4),(R Z4676 u114 114),(R Z7693 u46 46),(R u4 Z986 4)⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5229 u114 114),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u53 Z2736 53),Z5871,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3789,Z7022,(R u68 Z367 68)⟩,⟨Z1138,(R Z4796 u78 78),Z1138,Z1138⟩,⟨Z1964,(R Z5389 u107 107),Z1964,Z1964⟩,⟨Z2895,Z6182,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z583 68),(R Z4040 u78 78),Z7190,(R u68 Z583 68)⟩,⟨Z1305,(R Z4912 u107 107),Z1305,Z1305⟩,⟨Z2151,(R Z5677 u107 107),Z2151,Z2151⟩,⟨Z3072,Z6426,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3417,Z6733,(R u65 Z33 65)⟩,⟨(R u48 Z771 48),(R Z4490 u114 114),Z7468,(R u48 Z771 48)⟩,⟨(R u96 Z1527 96),(R Z5106 u107 107),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2634,(R Z5792 u107 107),Z2634,Z2634⟩⟩,⟨⟨Z228,Z3633,Z6891,Z228⟩,⟨(R u53 Z1027 53),Z4717,Z7797,(R u53 Z1027 53)⟩,⟨(R u4 Z1822 4),(R Z5274 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2754 53),Z5998,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3832,(R Z7064 u46 46),(R u65 Z422 65)⟩,⟨Z1178,(R Z4846 u78 78),Z1178,Z1178⟩,⟨(R u47 Z1995 47),(R Z5533 u107 107),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z2926 57),Z6246,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z621,Z4118,Z7249,Z621⟩,⟨Z1337,Z4950,Z1337,Z1337⟩,⟨(R u48 Z2248 48),(R (R Z5708 u106 106) u107 107),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u128 Z3097 128),Z6493,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3470,(R Z6770 u95 95),(R u68 (R u65 Z116 65) 68)⟩,⟨Z882,Z4552,Z7516,Z882⟩,⟨(R u96 Z1643 96),(R (R Z5151 u106 106) u114 114),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2671,(R Z5814 u107 107),Z2671,Z2671⟩⟩,⟨⟨(R Z280 u78 78),Z3677,Z6917,(R Z280 u78 78)⟩,⟨Z1087,(R Z4747 u78 78),Z1087,Z1087⟩,⟨(R u68 Z1860 68),Z5304,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2805 u114 114),Z6061,(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨Z466,Z3873,Z7093,Z466⟩,⟨(R u96 Z1210 96),(R (R Z4865 u78 78) u106 106),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2033,(R Z5558 u107 107),Z2033,Z2033⟩,⟨(R u121 Z2942 121),Z6302,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z653,Z4186,Z7320,Z653⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z5003 u107 107),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2330,Z5729,Z2330,Z2330⟩,⟨(R u128 Z3197 128),(R Z6553 u46 46),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3530,Z6800,(R u68 Z161 68)⟩,⟨(R Z942 u27 27),(R Z4604 u107 107),Z7586,(R Z942 u27 27)⟩,⟨(R u65 Z1698 65),(R Z5182 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2700,(R Z5854 u114 114),Z2700,Z2700⟩⟩,⟨⟨Z332,Z3758,Z6953,Z332⟩,⟨Z1116,(R Z4776 u78 78),Z1116,Z1116⟩,⟨(R u117 Z1914 117),(R Z5364 u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2843 117),Z6129,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z541 u107 107),(R Z3980 u78 78),Z7135,(R Z541 u107 107)⟩,⟨(R Z1256 u27 27),(R (R Z4890 u78 78) u114 114),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2079,(R Z5653 u106 106),Z2079,Z2079⟩,⟨(R u121 Z2979 121),Z6358,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z707,Z4266,Z7399,Z707⟩,⟨(R u96 Z1433 96),(R Z5025 u107 107),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u48 (R u47 Z2407 47) 48),Z5751,(R u48 (R u47 Z2407 47) 48),(R u48 (R u47 Z2407 47) 48)⟩,⟨(R u128 (R u96 Z3308 96) 128),Z6608,(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,Z6713,(R u65 Z20 65)⟩,⟨Z733,(R Z4388 u107 107),(R Z7444 u95 95),Z733⟩,⟨Z1505,Z5055,Z1505,Z1505⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5779 u106 106),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u1 Z192 1),Z3593,(R Z6854 u95 95),(R u1 Z192 1)⟩,⟨(R u68 Z999 68),(R Z4682 u114 114),(R Z7733 u95 95),(R u68 Z999 68)⟩,⟨Z1788,(R Z5249 u107 107),Z1788,Z1788⟩,⟨(R u117 Z2741 117),Z5954,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3800,Z7042,(R u68 Z377 68)⟩,⟨Z1151,(R Z4815 u78 78),Z1151,Z1151⟩,⟨Z1968,(R Z5405 u114 114),Z1968,Z1968⟩,⟨(R u128 Z2902 128),Z6202,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4046 u78 78),Z7195,(R u68 Z590 68)⟩,⟨Z1313,Z4923,Z1313,Z1313⟩,⟨(R Z2161 u46 46),Z5686,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3076,Z6453,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3424,Z6738,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u96 Z792 96),Z4510,Z7477,(R u96 Z792 96)⟩,⟨Z1535,Z5127,Z1535,Z1535⟩,⟨Z2639,(R (R Z5802 u107 107) u114 114),Z2639,Z2639⟩⟩,⟨⟨Z248,Z3641,Z6896,Z248⟩,⟨(R u53 Z1043 53),Z4722,Z7810,(R u53 Z1043 53)⟩,⟨(R u4 Z1831 4),(R Z5280 u107 107),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2758 53),(R Z6013 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3839,Z7071,(R u65 Z430 65)⟩,⟨Z1182,(R (R Z4850 u78 78) u107 107),Z1182,Z1182⟩,⟨Z2009,Z5540,Z2009,Z2009⟩,⟨(R u121 Z2930 121),(R Z6258 u95 95),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z638,Z4126,(R Z7253 u46 46),Z638⟩,⟨(R u91 Z1369 91),(R Z4973 u114 114),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2258,(R Z5713 u106 106),Z2258,Z2258⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6510,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3489,(R Z6775 u46 46),(R u4 Z144 4)⟩,⟨Z890,(R Z4570 u106 106),Z7525,Z890⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R Z5159 u107 107) u114 114),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2675,(R Z5824 u114 114),Z2675,Z2675⟩⟩,⟨⟨Z303,Z3708,(R Z6928 u46 46),Z303⟩,⟨Z1098,(R Z4757 u78 78),Z1098,Z1098⟩,⟨Z1871,Z5310,Z1871,Z1871⟩,⟨(R u53 Z2809 53),Z6074,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3877,(R Z7109 u95 95),(R Z490 u106 106)⟩,⟨(R u96 Z1217 96),(R (R (R Z4870 u78 78) u107 107) u114 114),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u48 Z2047 48),Z5565,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2946,(R Z6314 u95 95),Z2946,Z2946⟩⟩,⟨⟨Z658,Z4206,(R Z7349 u46 46),Z658⟩,⟨(R (R Z1417 u27 27) u32 32),Z5009,(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2346,(R Z5739 u114 114),Z2346,Z2346⟩,⟨Z3209,Z6562,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3546,Z6819,(R u68 Z165 68)⟩,⟨(R u91 Z952 91),(R Z4613 u107 107),(R Z7643 u95 95),(R u91 Z952 91)⟩,⟨Z1712,Z5189,Z1712,Z1712⟩,⟨(R Z2715 u114 114),(R Z5859 u114 114),(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u4 Z339 4),Z3762,Z6965,(R u4 Z339 4)⟩,⟨Z1123,(R Z4781 u78 78),Z1123,Z1123⟩,⟨Z1931,Z5371,Z1931,Z1931⟩,⟨(R u117 Z2847 117),Z6138,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z3987 u78 78),(R Z7143 u95 95),(R u4 Z554 4)⟩,⟨(R u121 Z1271 121),(R Z4894 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2083,Z5662,Z2083,Z2083⟩,⟨(R u57 Z3001 57),Z6370,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z711,(R Z4280 u107 107),Z7406,Z711⟩,⟨Z1448,(R Z5030 u114 114),Z1448,Z1448⟩,⟨(R u48 (R u47 Z2411 47) 48),(R (R Z5756 u106 106) u107 107),(R u48 (R u47 Z2411 47) 48),(R u48 (R u47 Z2411 47) 48)⟩,⟨Z3321,Z6630,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3333,Z6656,(R u1 Z7 1)⟩,⟨Z716,Z4302,Z7423,Z716⟩,⟨Z1471,(R Z5043 u114 114),Z1471,Z1471⟩,⟨(R u47 Z2419 47),(R (R Z5762 u106 106) u114 114),(R u47 Z2419 47),(R u47 Z2419 47)⟩⟩,⟨⟨(R u68 Z170 68),Z3566,Z6827,(R u68 Z170 68)⟩,⟨Z970,(R Z4618 u107 107),Z7673,Z970⟩,⟨Z1734,(R Z5199 u107 107),Z1734,Z1734⟩,⟨(R u53 Z2722 53),Z5864,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3778,(R Z6992 u95 95),(R u4 Z347 4)⟩,⟨Z1128,(R Z4788 u78 78),Z1128,Z1128⟩,⟨(R Z1949 u46 46),(R Z5379 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2880 u64 64),(R Z6153 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4003 u78 78),Z7165,(R u4 Z563 4)⟩,⟨(R u121 Z1280 121),(R Z4899 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),(R Z5669 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3027 121),Z6380,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3384,Z6721,(R u65 Z25 65)⟩,⟨(R (R Z754 u95 95) u111 111),Z4414,(R Z7454 u95 95),(R (R Z754 u95 95) u111 111)⟩,⟨Z1510,Z5070,Z1510,Z1510⟩,⟨Z2576,(R Z5784 u106 106),Z2576,Z2576⟩⟩,⟨⟨(R u65 Z208 65),Z3601,(R Z6874 u46 46),(R u65 Z208 65)⟩,⟨(R u68 Z1010 68),(R Z4692 u114 114),Z7754,(R u68 Z1010 68)⟩,⟨Z1803,Z5263,Z1803,Z1803⟩,⟨(R u117 Z2747 117),Z5974,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3809,Z7053,(R u1 Z392 1)⟩,⟨Z1161,(R Z4822 u78 78),Z1161,Z1161⟩,⟨Z1974,Z5412,Z1974,Z1974⟩,⟨(R u57 Z2914 57),(R Z6218 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z603,Z4066,Z7204,Z603⟩,⟨Z1327,Z4935,Z1327,Z1327⟩,⟨Z2198,Z5699,Z2198,Z2198⟩,⟨Z3088,Z6469,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3441,Z6749,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u65 Z843 65),(R Z4519 u107 107),Z7502,(R u65 Z843 65)⟩,⟨(R Z1551 u78 78),Z5137,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2661,(R Z5807 u107 107),Z2661,Z2661⟩⟩,⟨⟨Z257,Z3649,Z6905,Z257⟩,⟨(R u117 Z1062 117),Z4730,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1838 4),(R Z5286 u114 114),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2763 53),Z6034,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z452,Z3859,(R Z7078 u46 46),Z452⟩,⟨Z1195,(R Z4856 u78 78),Z1195,Z1195⟩,⟨(R Z2025 u111 111),(R Z5550 u106 106),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2935 121),Z6273,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z645,(R Z4150 u106 106),(R Z7298 u95 95),Z645⟩,⟨(R u91 Z1381 91),Z4994,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R (R Z2291 u106 106) u107 107) u112 112),(R (R Z5719 u107 107) u114 114),(R (R (R Z2291 u106 106) u107 107) u112 112),(R (R (R Z2291 u106 106) u107 107) u112 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6537,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3500,(R Z6784 u95 95),(R u4 Z153 4)⟩,⟨(R Z914 u114 114),(R Z4587 u106 106),Z7544,(R Z914 u114 114)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5164 u107 107),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2681,Z5831,Z2681,Z2681⟩⟩,⟨⟨Z321,Z3729,Z6936,Z321⟩,⟨Z1105,(R Z4765 u78 78),Z1105,Z1105⟩,⟨(R u117 Z1900 117),(R Z5330 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2820 53),(R Z6088 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z515,Z3882,Z7123,Z515⟩,⟨(R u96 Z1226 96),(R (R Z4875 u78 78) u107 107),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2060,Z5580,Z2060,Z2060⟩,⟨(R u57 Z2951 57),Z6330,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z669,(R Z4230 u114 114),(R (R Z7366 u46 46) u95 95),Z669⟩,⟨(R u91 Z1424 91),(R Z5016 u106 106),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2398 u78 78) u112 112),Z5744,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨(R (R Z3263 u95 95) u111 111),(R Z6581 u95 95),(R (R Z3263 u95 95) u111 111),(R (R Z3263 u95 95) u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3352,Z6668,(R u1 Z11 1)⟩,⟨(R u47 Z720 47),Z4312,(R Z7430 u46 46),(R u47 Z720 47)⟩,⟨Z1481,Z5048,Z1481,Z1481⟩,⟨(R u48 (R u47 Z2461 47) 48),(R Z5766 u106 106),(R u48 (R u47 Z2461 47) 48),(R u48 (R u47 Z2461 47) 48)⟩⟩,⟨⟨(R u68 Z174 68),Z3582,(R Z6839 u95 95),(R u68 Z174 68)⟩,⟨(R u4 Z980 4),Z4634,Z7680,(R u4 Z980 4)⟩,⟨(R Z1760 u106 106),Z5224,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2729 53),Z5868,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3784,Z7009,(R u68 Z361 68)⟩,⟨Z1134,(R (R Z4793 u78 78) u114 114),Z1134,Z1134⟩,⟨Z1959,(R Z5386 u107 107),Z1959,Z1959⟩,⟨(R Z2885 u64 64),Z6170,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4034 u78 78),(R Z7184 u46 46),(R u68 Z577 68)⟩,⟨Z1299,(R Z4903 u78 78),Z1299,Z1299⟩,⟨Z2138,(R (R Z5674 u107 107) u114 114),Z2138,Z2138⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6409,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3412,Z6726,(R u65 Z30 65)⟩,⟨Z758,(R Z4478 u107 107),(R Z7459 u95 95),Z758⟩,⟨Z1520,Z5086,Z1520,Z1520⟩,⟨Z2585,(R Z5788 u106 106),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z218 65),Z3613,Z6887,(R u65 Z218 65)⟩,⟨(R u68 Z1016 68),Z4706,(R Z7782 u95 95),(R u68 Z1016 68)⟩,⟨(R Z1816 u107 107),(R (R Z5268 u106 106) u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2751 117),Z5989,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3828,Z7061,(R u65 Z415 65)⟩,⟨Z1174,(R Z4838 u78 78),Z1174,Z1174⟩,⟨(R u47 Z1982 47),Z5417,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u57 Z2920 57),Z6236,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z615,(R Z4098 u114 114),Z7238,Z615⟩,⟨Z1332,Z4941,Z1332,Z1332⟩,⟨Z2242,Z5705,Z2242,Z2242⟩,⟨Z3094,(R Z6478 u46 46),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3456,Z6764,(R u4 (R u1 Z91 1) 4)⟩,⟨Z859,Z4542,(R Z7508 u46 46),Z859⟩,⟨Z1573,Z5147,Z1573,Z1573⟩,⟨Z2668,(R Z5811 u107 107),Z2668,Z2668⟩⟩,⟨⟨(R Z276 u78 78),Z3672,Z6912,(R Z276 u78 78)⟩,⟨(R u117 Z1069 117),(R Z4740 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1854 68),(R Z5299 u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2787 117),Z6050,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z461,Z3863,Z7089,Z461⟩,⟨(R Z1206 u32 32),(R (R Z4860 u78 78) u106 106),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2029 u111 111),(R Z5555 u107 107),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2939 121),Z6286,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z649 u78 78),Z4174,Z7302,(R Z649 u78 78)⟩,⟨(R (R u91 Z1390 91) u95 95),Z4999,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2295,(R Z5723 u107 107),Z2295,Z2295⟩,⟨(R Z3180 u64 64),Z6546,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3506,Z6794,(R u4 Z157 4)⟩,⟨(R Z938 u27 27),(R (R Z4598 u107 107) u114 114),Z7567,(R Z938 u27 27)⟩,⟨(R u65 Z1689 65),(R Z5179 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2697,Z5836,Z2697,Z2697⟩⟩,⟨⟨Z328,Z3738,Z6941,Z328⟩,⟨Z1113,(R Z4773 u78 78),Z1113,Z1113⟩,⟨(R u117 Z1909 117),Z5339,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2834 117),Z6114,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u91 Z522 91),Z3907,Z7131,(R u91 Z522 91)⟩,⟨(R u57 Z1242 57),(R Z4881 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2072,Z5584,Z2072,Z2072⟩,⟨(R u57 Z2955 57),Z6342,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z678 u46 46),Z4246,(R Z7384 u46 46),(R Z678 u46 46)⟩,⟨(R u91 Z1429 91),(R Z5021 u107 107),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u48 (R u47 Z2404 47) 48),Z5748,(R u48 (R u47 Z2404 47) 48),(R u48 (R u47 Z2404 47) 48)⟩,⟨(R u128 Z3301 128),(R Z6594 u95 95),(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3359,(R Z6676 u46 46),(R u1 Z16 1)⟩,⟨(R u47 Z724 47),(R Z4385 u107 107),Z7439,(R u47 Z724 47)⟩,⟨Z1498,Z5052,Z1498,Z1498⟩,⟨Z2507,(R (R Z5776 u106 106) u114 114),Z2507,Z2507⟩⟩,⟨⟨(R u1 Z181 1),Z3587,Z6846,(R u1 Z181 1)⟩,⟨(R u4 Z987 4),(R Z4677 u114 114),Z7695,(R u4 Z987 4)⟩,⟨Z1765,Z5233,Z1765,Z1765⟩,⟨(R u117 Z2737 117),Z5872,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3793,(R Z7023 u46 46),(R u68 Z371 68)⟩,⟨Z1143,(R Z4797 u78 78),Z1143,Z1143⟩,⟨Z1965,Z5396,Z1965,Z1965⟩,⟨(R u128 Z2899 128),Z6186,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4042 u78 78),Z7191,(R u68 Z586 68)⟩,⟨Z1308,Z4919,Z1308,Z1308⟩,⟨(R Z2157 u46 46),(R Z5678 u107 107),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3073 u64 64),(R Z6434 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3418,Z6734,(R u65 Z34 65)⟩,⟨(R u48 Z773 48),Z4498,(R Z7470 u46 46),(R u48 Z773 48)⟩,⟨(R u96 Z1528 96),Z5112,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2635,(R Z5793 u107 107),Z2635,Z2635⟩⟩,⟨⟨Z230,Z3635,(R Z6892 u95 95),Z230⟩,⟨(R u53 Z1032 53),Z4718,Z7803,(R u53 Z1032 53)⟩,⟨(R u4 Z1825 4),(R Z5276 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2755 53),Z6002,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3833,Z7068,(R u65 Z424 65)⟩,⟨(R Z1179 u95 95),(R Z4847 u78 78),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2000,Z5537,Z2000,Z2000⟩,⟨(R u57 Z2927 57),Z6250,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z622,Z4119,Z7250,Z622⟩,⟨Z1338,Z4951,Z1338,Z1338⟩,⟨(R u48 Z2254 48),(R Z5709 u106 106),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3098,Z6494,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3471,Z6772,(R u68 (R u65 Z117 65) 68)⟩,⟨Z885,(R (R Z4554 u106 106) u107 107),(R Z7518 u46 46),Z885⟩,⟨(R u96 Z1644 96),(R Z5154 u106 106),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2672,(R Z5815 u107 107),Z2672,Z2672⟩⟩,⟨⟨Z281,Z3684,Z6919,Z281⟩,⟨Z1088,(R Z4750 u78 78),Z1088,Z1088⟩,⟨(R u68 Z1862 68),Z5306,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2806,Z6062,Z2806,Z2806⟩⟩,⟨⟨Z469,Z3874,(R Z7098 u95 95),Z469⟩,⟨Z1212,(R (R Z4866 u78 78) u106 106),Z1212,Z1212⟩,⟨(R u48 Z2038 48),(R Z5560 u114 114),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u121 Z2943 121),Z6306,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z654,Z4188,(R Z7323 u95 95),Z654⟩,⟨Z1394,Z5004,Z1394,Z1394⟩,⟨(R Z2342 u111 111),Z5730,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u128 Z3198 128),(R Z6554 u46 46),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3531,Z6801,(R u68 Z162 68)⟩,⟨(R Z943 u27 27),(R Z4606 u107 107),Z7633,(R Z943 u27 27)⟩,⟨(R u65 Z1700 65),Z5183,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2701,(R Z5855 u114 114),Z2701,Z2701⟩⟩,⟨⟨Z333,Z3759,Z6960,Z333⟩,⟨Z1118,(R (R Z4778 u78 78) u114 114),Z1118,Z1118⟩,⟨(R u117 Z1917 117),Z5368,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2844 117),Z6130,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z546,(R Z3982 u78 78),(R Z7139 u95 95),Z546⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4891 u78 78) u114 114),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2080 u112 112),(R Z5654 u107 107),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R (R Z2998 u106 106) u114 114),Z6361,(R (R Z2998 u106 106) u114 114),(R (R Z2998 u106 106) u114 114)⟩⟩,⟨⟨Z708,Z4270,Z7400,Z708⟩,⟨(R u96 Z1438 96),(R Z5026 u107 107),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u48 (R u47 Z2408 47) 48),Z5752,(R u48 (R u47 Z2408 47) 48),(R u48 (R u47 Z2408 47) 48)⟩,⟨(R u128 (R Z3311 u112 112) 128),Z6610,(R u128 (R Z3311 u112 112) 128),(R u128 (R Z3311 u112 112) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3376,Z6716,(R u65 Z21 65)⟩,⟨Z736,Z4390,Z7447,Z736⟩,⟨Z1506,Z5056,Z1506,Z1506⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5780 u106 106),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u1 Z193 1),Z3594,Z6856,(R u1 Z193 1)⟩,⟨(R u68 Z1002 68),(R Z4686 u114 114),(R Z7735 u95 95),(R u68 Z1002 68)⟩,⟨Z1789,(R Z5252 u114 114),Z1789,Z1789⟩,⟨(R u117 Z2742 117),Z5958,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3801,Z7043,(R u68 Z378 68)⟩,⟨Z1152,(R (R Z4816 u78 78) u106 106),Z1152,Z1152⟩,⟨Z1970,(R Z5407 u114 114),Z1970,Z1970⟩,⟨(R u128 Z2903 128),Z6206,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4047 u78 78),Z7196,(R u68 Z592 68)⟩,⟨Z1314,Z4925,Z1314,Z1314⟩,⟨(R Z2162 u46 46),(R Z5693 u114 114),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3078 u64 64),Z6454,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3425,(R Z6739 u95 95),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z806 u78 78) u112 112),Z4512,(R Z7479 u46 46),(R (R Z806 u78 78) u112 112)⟩,⟨(R u96 Z1537 96),(R Z5129 u107 107),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2646,(R (R Z5803 u107 107) u114 114),Z2646,Z2646⟩⟩,⟨⟨Z249,Z3642,(R Z6897 u46 46),Z249⟩,⟨(R u117 Z1053 117),Z4725,(R Z7819 u46 46),(R u117 Z1053 117)⟩,⟨(R u4 Z1833 4),(R Z5281 u107 107),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2759 53),(R Z6014 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3840,Z7072,(R u65 Z431 65)⟩,⟨Z1183,(R Z4851 u78 78),Z1183,Z1183⟩,⟨Z2010,Z5541,Z2010,Z2010⟩,⟨(R u121 Z2931 121),(R Z6260 u95 95),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z639,Z4127,Z7255,Z639⟩,⟨(R u91 Z1370 91),Z4977,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u48 Z2259 48),(R Z5714 u106 106),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6514,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3491,Z6779,(R u4 Z145 4)⟩,⟨Z895,(R Z4574 u106 106),Z7526,Z895⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5160 u107 107),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2677,(R Z5825 u114 114),Z2677,Z2677⟩⟩,⟨⟨Z306,Z3710,Z6932,Z306⟩,⟨Z1099,(R (R Z4759 u78 78) u107 107),Z1099,Z1099⟩,⟨(R u53 Z1874 53),Z5311,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2810 53),Z6077,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3878,Z7112,(R (R Z491 u78 78) u106 106)⟩,⟨(R u96 Z1219 96),(R (R Z4871 u78 78) u107 107),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u48 Z2050 48),(R Z5572 u114 114),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 Z2947 57),(R Z6316 u95 95),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z660,Z4210,(R Z7353 u95 95),Z660⟩,⟨(R Z1418 u27 27),Z5010,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2347 u111 111),(R Z5740 u114 114),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3211,(R Z6570 u95 95),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3547,(R Z6820 u95 95),(R u68 Z166 68)⟩,⟨(R u91 Z954 91),(R Z4614 u107 107),Z7644,(R u91 Z954 91)⟩,⟨Z1720,Z5190,Z1720,Z1720⟩,⟨(R Z2716 u114 114),(R Z5860 u114 114),(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R u4 Z340 4),Z3763,Z6972,(R u4 Z340 4)⟩,⟨Z1124,(R Z4782 u78 78),Z1124,Z1124⟩,⟨Z1937,Z5372,Z1937,Z1937⟩,⟨(R u117 Z2848 117),Z6145,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z555 4),(R Z3988 u78 78),(R Z7148 u46 46),(R u4 Z555 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4895 u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 Z2086 57),(R (R Z5663 u106 106) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3002 57),Z6374,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u47 Z712 47),Z4282,(R Z7407 u46 46),(R u47 Z712 47)⟩,⟨Z1450,Z5032,Z1450,Z1450⟩,⟨(R u47 Z2412 47),(R (R Z5757 u106 106) u107 107),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3323,Z6634,Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3337,(R Z6658 u46 46),(R u1 Z8 1)⟩,⟨Z717,Z4306,(R Z7425 u95 95),Z717⟩,⟨Z1472,(R Z5044 u114 114),Z1472,Z1472⟩,⟨(R u47 Z2420 47),(R Z5763 u106 106),(R u47 Z2420 47),(R u47 Z2420 47)⟩⟩,⟨⟨(R u68 Z171 68),Z3568,Z6829,(R u68 Z171 68)⟩,⟨(R u4 Z973 4),(R Z4619 u107 107),(R Z7674 u46 46),(R u4 Z973 4)⟩,⟨Z1735,Z5204,Z1735,Z1735⟩,⟨(R u53 Z2724 53),Z5865,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3780,Z6995,(R u4 Z351 4)⟩,⟨Z1129,(R (R Z4789 u78 78) u106 106),Z1129,Z1129⟩,⟨(R Z1950 u46 46),(R Z5381 u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2881 u64 64),(R Z6154 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4016 u78 78) u107 107),(R Z7168 u46 46),(R u4 Z564 4)⟩,⟨Z1288,(R Z4900 u78 78),Z1288,Z1288⟩,⟨(R u121 Z2126 121),(R Z5670 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6382,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3385,(R Z6722 u95 95),(R u65 Z26 65)⟩,⟨(R (R Z755 u95 95) u111 111),Z4418,(R Z7455 u95 95),(R (R Z755 u95 95) u111 111)⟩,⟨Z1517,Z5074,Z1517,Z1517⟩,⟨Z2580,(R Z5785 u106 106),Z2580,Z2580⟩⟩,⟨⟨(R u65 Z212 65),Z3602,(R Z6879 u46 46),(R u65 Z212 65)⟩,⟨(R u68 Z1012 68),Z4694,(R Z7755 u46 46),(R u68 Z1012 68)⟩,⟨(R Z1813 u107 107),Z5265,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2748 117),Z5978,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3823,Z7056,(R u1 Z395 1)⟩,⟨Z1162,(R Z4823 u78 78),Z1162,Z1162⟩,⟨Z1975,Z5413,Z1975,Z1975⟩,⟨(R u57 Z2916 57),(R Z6220 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z605,Z4080,Z7205,Z605⟩,⟨Z1328,Z4936,Z1328,Z1328⟩,⟨(R u47 Z2200 47),Z5701,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨(R u128 Z3089 128),Z6470,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3446,Z6754,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u65 Z845 65),(R Z4520 u107 107),(R Z7503 u95 95),(R u65 Z845 65)⟩,⟨Z1567,(R Z5139 u107 107),Z1567,Z1567⟩,⟨Z2665,(R Z5808 u107 107),Z2665,Z2665⟩⟩,⟨⟨Z264,Z3651,Z6906,Z264⟩,⟨(R u117 Z1064 117),Z4732,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1848 68),Z5289,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2781 117),Z6038,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z453,Z3860,Z7083,Z453⟩,⟨Z1198,(R Z4857 u78 78),Z1198,Z1198⟩,⟨Z2026,(R Z5551 u107 107),Z2026,Z2026⟩,⟨(R u121 Z2936 121),Z6274,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4154 u107 107),Z7299,(R Z646 u78 78)⟩,⟨(R u91 Z1387 91),(R Z4996 u114 114),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2292 u106 106) u107 107),(R Z5720 u107 107),(R (R Z2292 u106 106) u107 107),(R (R Z2292 u106 106) u107 107)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6538,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3501,Z6787,(R u4 Z154 4)⟩,⟨(R Z915 u114 114),(R Z4588 u106 106),Z7546,(R Z915 u114 114)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5169,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2689,Z5832,Z2689,Z2689⟩⟩,⟨⟨Z322,Z3733,(R Z6937 u95 95),Z322⟩,⟨Z1107,(R Z4766 u78 78),Z1107,Z1107⟩,⟨(R u117 Z1903 117),(R Z5331 u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2821 53),Z6094,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z517 u27 27),Z3883,(R Z7124 u46 46),(R Z517 u27 27)⟩,⟨(R u96 Z1228 96),(R (R Z4877 u78 78) u114 114),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2062,Z5581,Z2062,Z2062⟩,⟨(R u57 Z2952 57),(R Z6333 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z675 u46 46),Z4234,(R Z7373 u46 46),(R Z675 u46 46)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5018 u106 106),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),Z5745,(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z6582 u95 95),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3353,(R Z6673 u46 46),(R u1 Z12 1)⟩,⟨(R u47 Z721 47),Z4374,Z7434,(R u47 Z721 47)⟩,⟨(R Z1495 u95 95),Z5049,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u48 (R u47 Z2463 47) 48),(R Z5767 u106 106),(R u48 (R u47 Z2463 47) 48),(R u48 (R u47 Z2463 47) 48)⟩⟩,⟨⟨Z175,Z3583,Z6842,Z175⟩,⟨(R u4 Z982 4),Z4646,(R Z7688 u95 95),(R u4 Z982 4)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5225 u106 106),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u53 Z2732 53),Z5869,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3786,Z7010,(R u68 Z365 68)⟩,⟨Z1135,(R Z4794 u78 78),Z1135,Z1135⟩,⟨Z1961,(R Z5387 u107 107),Z1961,Z1961⟩,⟨(R u128 Z2893 128),Z6174,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4036 u78 78),Z7188,(R u68 Z580 68)⟩,⟨Z1300,Z4905,Z1300,Z1300⟩,⟨Z2140,(R Z5675 u107 107),Z2140,Z2140⟩,⟨Z3052,Z6418,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3413,(R Z6727 u46 46),(R u65 Z31 65)⟩,⟨(R u48 Z762 48),(R Z4480 u107 107),Z7463,(R u48 Z762 48)⟩,⟨(R Z1521 u32 32),Z5087,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2613,(R (R Z5790 u107 107) u114 114),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z219 65),Z3620,Z6888,(R u65 Z219 65)⟩,⟨Z1018,Z4707,(R (R Z7783 u46 46) u95 95),Z1018⟩,⟨(R Z1817 u107 107),(R Z5269 u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2752 117),Z5990,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3829,Z7062,(R u65 Z418 65)⟩,⟨(R Z1176 u95 95),(R (R Z4840 u78 78) u107 107),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1984,(R Z5523 u107 107),Z1984,Z1984⟩,⟨(R u57 Z2921 57),Z6238,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z618,Z4103,(R Z7239 u95 95),Z618⟩,⟨Z1335,(R Z4943 u107 107),Z1335,Z1335⟩,⟨(R u48 Z2243 48),Z5706,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u128 Z3095 128),(R Z6480 u46 46),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3458,Z6767,(R u4 (R u1 Z92 1) 4)⟩,⟨Z864,Z4546,Z7510,Z864⟩,⟨(R (R Z1576 u27 27) u32 32),(R (R Z5148 u106 106) u107 107),(R (R Z1576 u27 27) u32 32),(R (R Z1576 u27 27) u32 32)⟩,⟨Z2669,(R Z5812 u107 107),Z2669,Z2669⟩⟩,⟨⟨Z277,Z3674,(R Z6913 u46 46),Z277⟩,⟨Z1070,(R (R Z4742 u78 78) u107 107),Z1070,Z1070⟩,⟨(R u68 Z1857 68),(R Z5300 u114 114),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2788 117),Z6054,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z462,Z3866,Z7090,Z462⟩,⟨(R Z1207 u32 32),(R (R (R Z4862 u78 78) u106 106) u114 114),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2030,(R Z5556 u107 107),Z2030,Z2030⟩,⟨(R u121 Z2940 121),Z6294,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4178,(R Z7303 u46 46),(R Z650 u78 78)⟩,⟨(R u91 Z1391 91),Z5001,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2320 u46 46),(R Z5724 u107 107),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6549,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3527,Z6796,(R u4 Z158 4)⟩,⟨Z940,(R (R Z4600 u107 107) u114 114),Z7568,Z940⟩,⟨(R u65 Z1692 65),(R Z5180 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2698,Z5837,Z2698,Z2698⟩⟩,⟨⟨Z329,Z3741,(R Z6942 u46 46),Z329⟩,⟨Z1114,(R (R Z4774 u78 78) u106 106),Z1114,Z1114⟩,⟨(R u117 Z1911 117),(R Z5354 u107 107),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2835 117),Z6122,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u91 Z525 91),Z3967,Z7132,(R u91 Z525 91)⟩,⟨(R u57 Z1253 57),(R Z4882 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2077 u112 112),Z5585,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u57 Z2956 57),Z6350,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z705,Z4250,(R Z7388 u46 46),Z705⟩,⟨(R u91 Z1430 91),(R (R Z5023 u107 107) u114 114),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u48 (R u47 Z2405 47) 48),Z5749,(R u48 (R u47 Z2405 47) 48),(R u48 (R u47 Z2405 47) 48)⟩,⟨(R u128 (R u96 Z3303 96) 128),Z6602,(R u128 (R u96 Z3303 96) 128),(R u128 (R u96 Z3303 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3372,Z6682,(R u1 Z17 1)⟩,⟨(R u47 Z725 47),(R Z4386 u107 107),(R Z7440 u46 46),(R u47 Z725 47)⟩,⟨(R Z1499 u95 95),Z5053,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5777 u106 106) u114 114),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u1 Z182 1),Z3589,(R Z6850 u95 95),(R u1 Z182 1)⟩,⟨(R u4 Z989 4),(R Z4678 u114 114),(R Z7700 u95 95),(R u4 Z989 4)⟩,⟨Z1782,Z5234,Z1782,Z1782⟩,⟨(R u117 Z2738 117),Z5914,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3797,(R Z7027 u46 46),(R u68 Z372 68)⟩,⟨Z1146,(R Z4798 u78 78),Z1146,Z1146⟩,⟨Z1966,(R Z5403 u114 114),Z1966,Z1966⟩,⟨(R u128 Z2900 128),Z6193,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4044 u78 78),Z7192,(R u68 Z587 68)⟩,⟨Z1310,Z4920,Z1310,Z1310⟩,⟨(R Z2158 u46 46),(R Z5679 u107 107),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R Z3074 u64 64),Z6442,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3420,Z6735,Z35⟩,⟨(R Z779 u32 32),Z4502,Z7474,(R Z779 u32 32)⟩,⟨(R u96 Z1530 96),Z5113,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2636,(R Z5794 u107 107),Z2636,Z2636⟩⟩,⟨⟨Z238,Z3637,Z6893,Z238⟩,⟨(R u53 Z1038 53),Z4719,Z7806,(R u53 Z1038 53)⟩,⟨(R u4 Z1827 4),(R Z5277 u107 107),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2756 53),Z6006,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3835,Z7069,(R u65 Z427 65)⟩,⟨(R Z1180 u95 95),(R Z4848 u78 78),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2004,Z5538,Z2004,Z2004⟩,⟨(R u57 Z2928 57),Z6253,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z623,Z4120,Z7251,Z623⟩,⟨Z1339,Z4967,Z1339,Z1339⟩,⟨(R u48 Z2255 48),(R (R Z5711 u106 106) u114 114),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3102,(R Z6498 u95 95),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3472,Z6773,(R u68 (R u65 Z118 65) 68)⟩,⟨Z887,(R Z4558 u106 106),Z7520,Z887⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5156 u106 106),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2673,(R Z5816 u107 107),Z2673,Z2673⟩⟩,⟨⟨Z291,Z3691,Z6920,Z291⟩,⟨Z1090,(R Z4752 u78 78),Z1090,Z1090⟩,⟨(R u68 Z1863 68),Z5307,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2807 53),(R Z6066 u95 95),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3875,Z7107,(R Z487 u78 78)⟩,⟨(R u96 Z1213 96),(R (R Z4867 u78 78) u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u48 Z2039 48),Z5563,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u121 Z2944 121),Z6309,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z655,Z4190,(R Z7328 u46 46),Z655⟩,⟨Z1410,Z5007,Z1410,Z1410⟩,⟨(R Z2344 u111 111),Z5731,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u128 Z3199 128),(R Z6556 u46 46),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3534,(R Z6802 u46 46),(R u68 Z163 68)⟩,⟨(R u91 Z945 91),(R Z4610 u107 107),(R Z7639 u46 46),(R u91 Z945 91)⟩,⟨(R u65 Z1703 65),Z5184,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2713 u114 114),(R Z5856 u114 114),(R Z2713 u114 114),(R Z2713 u114 114)⟩⟩,⟨⟨Z334,Z3760,Z6961,Z334⟩,⟨Z1119,(R Z4779 u78 78),Z1119,Z1119⟩,⟨Z1924,Z5369,Z1924,Z1924⟩,⟨(R u117 Z2845 117),(R Z6133 u95 95),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z3984 u78 78),(R Z7140 u95 95),(R u4 Z548 4)⟩,⟨(R u121 Z1268 121),(R (R Z4892 u78 78) u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2081 u112 112),(R Z5657 u114 114),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z2999,Z6362,Z2999,Z2999⟩⟩,⟨⟨(R u47 Z709 47),(R Z4274 u106 106),Z7401,(R u47 Z709 47)⟩,⟨(R u96 Z1439 96),(R Z5027 u107 107),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u48 (R u47 Z2409 47) 48),(R (R Z5753 u106 106) u107 107),(R u48 (R u47 Z2409 47) 48),(R u48 (R u47 Z2409 47) 48)⟩,⟨Z3317,(R Z6614 u46 46),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,Z6718,(R u65 Z22 65)⟩,⟨Z742,(R Z4398 u114 114),Z7448,Z742⟩,⟨Z1507,(R Z5063 u106 106),Z1507,Z1507⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5781 u106 106),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z202 65),Z3595,(R Z6859 u46 46),(R u65 Z202 65)⟩,⟨(R u68 Z1004 68),(R Z4689 u114 114),(R Z7736 u95 95),(R u68 Z1004 68)⟩,⟨Z1790,Z5257,Z1790,Z1790⟩,⟨(R u117 Z2743 117),Z5962,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3803,(R Z7044 u95 95),(R u68 Z379 68)⟩,⟨Z1154,(R (R Z4817 u78 78) u107 107),Z1154,Z1154⟩,⟨Z1971,Z5408,Z1971,Z1971⟩,⟨Z2904,Z6210,Z2904,Z2904⟩⟩,⟨⟨Z595,(R Z4048 u78 78),Z7197,Z595⟩,⟨Z1319,(R Z4927 u106 106),Z1319,Z1319⟩,⟨Z2191,(R Z5694 u114 114),Z2191,Z2191⟩,⟨(R u128 Z3083 128),(R Z6457 u95 95),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3427,Z6742,(R u4 (R u1 Z39 1) 4)⟩,⟨Z811,(R Z4514 u106 106),Z7481,Z811⟩,⟨(R u96 Z1539 96),(R Z5132 u114 114),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2649,(R (R Z5804 u107 107) u114 114),Z2649,Z2649⟩⟩,⟨⟨Z250,Z3644,Z6901,Z250⟩,⟨(R u117 Z1056 117),Z4726,(R Z7833 u46 46),(R u117 Z1056 117)⟩,⟨(R u4 Z1834 4),(R Z5282 u107 107),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2760 53),(R Z6016 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z436,Z3841,(R Z7073 u95 95),Z436⟩,⟨Z1186,(R (R Z4853 u78 78) u114 114),Z1186,Z1186⟩,⟨Z2013,(R (R Z5542 u106 106) u107 107),Z2013,Z2013⟩,⟨(R u121 Z2932 121),Z6262,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z640,Z4134,(R (R Z7261 u46 46) u95 95),Z640⟩,⟨(R u91 Z1375 91),Z4978,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2266,(R Z5715 u106 106),Z2266,Z2266⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6518 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3493,Z6780,(R u4 Z147 4)⟩,⟨Z901,(R Z4579 u106 106),(R Z7527 u46 46),Z901⟩,⟨(R u96 Z1649 96),(R Z5161 u107 107),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2678,(R Z5827 u114 114),Z2678,Z2678⟩⟩,⟨⟨Z315,Z3712,Z6933,Z315⟩,⟨Z1100,(R Z4760 u78 78),Z1100,Z1100⟩,⟨(R u53 Z1879 53),Z5312,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2817 53),Z6078,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3879,(R Z7114 u46 46),(R (R Z492 u78 78) u106 106)⟩,⟨Z1221,(R (R Z4872 u78 78) u107 107),Z1221,Z1221⟩,⟨Z2053,(R Z5573 u114 114),Z2053,Z2053⟩,⟨(R u57 Z2948 57),Z6318,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z663,(R Z4214 u106 106),Z7356,Z663⟩,⟨(R (R Z1419 u27 27) u32 32),Z5011,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2382,(R Z5741 u114 114),Z2382,Z2382⟩,⟨(R u47 Z3230 47),(R Z6577 u95 95),(R u47 Z3230 47),(R u47 Z3230 47)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3548,Z6823,(R u68 Z167 68)⟩,⟨(R u91 Z958 91),(R Z4615 u107 107),Z7647,(R u91 Z958 91)⟩,⟨Z1723,Z5191,Z1723,Z1723⟩,⟨Z2717,(R Z5861 u114 114),Z2717,Z2717⟩⟩,⟨⟨(R u4 Z341 4),Z3764,(R Z6973 u95 95),(R u4 Z341 4)⟩,⟨Z1125,(R Z4783 u78 78),Z1125,Z1125⟩,⟨(R Z1945 u46 46),(R (R Z5373 u106 106) u107 107),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2857,Z6146,Z2857,Z2857⟩⟩,⟨⟨(R u4 Z557 4),(R Z3994 u78 78),Z7152,(R u4 Z557 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4896 u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2089 57),(R (R Z5666 u106 106) u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3010 57),Z6377,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z713,(R Z4290 u114 114),Z7411,Z713⟩,⟨Z1459,Z5034,Z1459,Z1459⟩,⟨(R u47 Z2413 47),(R (R Z5758 u106 106) u107 107),(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3325,(R Z6638 u46 46),Z3325,Z3325⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37668 ok37668)
