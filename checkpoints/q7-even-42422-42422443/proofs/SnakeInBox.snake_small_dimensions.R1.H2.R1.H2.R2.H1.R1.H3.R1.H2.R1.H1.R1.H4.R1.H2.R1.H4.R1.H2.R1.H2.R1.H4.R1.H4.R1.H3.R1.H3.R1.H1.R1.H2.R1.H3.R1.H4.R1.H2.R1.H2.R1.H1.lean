import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s37834 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178813) (lf 7674638246268285353998) (lf 90117)) (node (lf 1368103) (lf 119854821228549) (lf 999913472794427452) (lf 1368103)) (node (lf 6107521035) (lf 8855446060660679245876) (lf 6107521035) (lf 6107521035)) (node (lf 1080992018976014504) (lf 138003474399246) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1646745) (lf 3441003) (lf 999880487445446676) (lf 1646745)) (node (lf 129754184581260) (lf 837768490630152220) (lf 129754184581260) (lf 129754184581260)) (node (lf 14698569923) (lf 1135033558256894006) (lf 14698569923) (lf 14698569923)) (node (lf 132507192074449) (lf 1022418281220735008) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013707411) (lf 126450682527749) (lf 990899680496353306) (lf 12013707411)) (node (lf 101716973740197) (lf 1135032458745249820) (lf 101716973740197) (lf 101716973740197)) (node (lf 1008925627905540248) (lf 1144034160575987788) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16577781975) (lf 114357464334396) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143888236557) (lf 123154228576310) (lf 8560118003799113007142) (lf 18143888236557)) (node (lf 12416589985) (lf 9371927869829187059758) (lf 12416589985) (lf 12416589985)) (node (lf 123709890896033) (lf 9298185957018279116896) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326221) (lf 5903651734897633214476) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1204359) (lf 3293511) (lf 999920073085534222) (lf 1204359)) (node (lf 2751782949) (lf 123153356161031) (lf 990910679236673616) (lf 2751782949)) (node (lf 14966988999) (lf 9372080995515052818484) (lf 14966988999) (lf 14966988999)) (node (lf 1941675) (lf 137998641905684) (lf 1941675) (lf 1941675))) (node (node (lf 7453250302387237781643) (lf 3375481) (lf 747680005542428694) (lf 7453250302387237781643)) (node (lf 97318524477583) (lf 125351036895260) (lf 97318524477583) (lf 97318524477583)) (node (lf 1098997070428668052) (lf 1144016568389828666) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 974947) (lf 1022424878559035428) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 139647037456412) (lf 990888685782564896) (lf 1237015)) (node (lf 31339772698647) (lf 8043591159733843034158) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029609626) (lf 139646433427532) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056379) (lf 127558583386174) (lf 2056379) (lf 2056379))) (node (node (lf 10805764239) (lf 102263507484730) (lf 828759092486406192) (lf 10805764239)) (node (lf 11953832472922519257092) (lf 1080959576134516782) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 59930430971973) (lf 9298240002412830916708) (lf 59930430971973) (lf 59930430971973)) (node (lf 3277079) (lf 8191093036038052151308) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1351813) (lf 3277145) (lf 720657308400746516) (lf 1351813)) (node (lf 15637749925) (lf 126451891093509) (lf 15637749925) (lf 15637749925)) (node (lf 1071978771065127054) (lf 131948912148534) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7315693645) (lf 137998776123414) (lf 7315693645) (lf 7315693645))) (node (node (lf 1171595) (lf 3408255) (lf 120956345892886) (lf 1171595)) (node (lf 16174686383) (lf 117653516156956) (lf 16174686383) (lf 16174686383)) (node (lf 122610110882003) (lf 8855446063959214129210) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056403) (lf 1044959919260631078) (lf 2056403) (lf 2056403))) (node (node (lf 3825410069) (lf 95666438078510) (lf 7674728328156437577760) (lf 3825410069)) (node (lf 94300641405253634983526424) (lf 1135002771930923054) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 15101321435) (lf 9298194958719975735382) (lf 15101321435) (lf 15101321435)) (node (lf 115457101795695841518534718) (lf 1130525566220091472) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1297054836503805968) (lf 119855693643852) (lf 1044931877553029168) (lf 1297054836503805968)) (node (lf 14430036163) (lf 1144013269854765108) (lf 14430036163) (lf 14430036163)) (node (lf 108203214782563847118798886) (lf 1022398488668962828) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309861) (lf 999876089398919180) (lf 3309861) (lf 3309861)))) (node (node (node (lf 335897) (lf 3490145) (lf 7674638249566820237332) (lf 335897)) (node (lf 11745452195) (lf 139647037456504) (lf 11745452195) (lf 11745452195)) (node (lf 132506252353737) (lf 119854821228598) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974511) (lf 1130504671874973722) (lf 1974511) (lf 1974511))) (node (node (lf 11879456911) (lf 102258473926663) (lf 792718200839471130) (lf 11879456911)) (node (lf 12148170915) (lf 1144031961552699420) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 1135009369001230394) (lf 1777753) (lf 1777753)) (node (lf 2007269) (lf 1022424879901212728) (lf 2007269) (lf 2007269))) (node (node (lf 1269787) (lf 1080962875541815348) (lf 8560118002699601379364) (lf 1269787)) (node (lf 137451504287914) (lf 1080959575597350958) (lf 137451504287914) (lf 137451504287914)) (node (lf 53332690018385) (lf 1026940569861783642) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260675) (lf 5903624713299868942348) (lf 3260675) (lf 3260675))) (node (node (lf 12013854883) (lf 981902375437156438) (lf 990906279579484216) (lf 12013854883)) (node (lf 13490512069) (lf 98964100186164) (lf 13490512069) (lf 13490512069)) (node (lf 62129454227529) (lf 1022439170599796748) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408183) (lf 6125012664882062114830) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 286727) (lf 3309885) (lf 78069486813198) (lf 286727)) (node (lf 56628540203047) (lf 1135026961187028999) (lf 1044953867785797692) (lf 56628540203047)) (node (lf 14698504387) (lf 8486529193584326639668) (lf 14698504387) (lf 14698504387)) (node (lf 892971) (lf 1022401787740766228) (lf 892971) (lf 892971))) (node (node (lf 1006739467) (lf 3375473) (lf 990876590483390486) (lf 1006739467)) (node (lf 26941189349391) (lf 1008905279020367900) (lf 26941189349391) (lf 26941189349391)) (node (lf 14832787653) (lf 1144046255204073526) (lf 14832787653) (lf 14832787653)) (node (lf 132507057856721) (lf 1022425977802244128) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14161207443) (lf 131950321729564) (lf 999920073890840602) (lf 14161207443)) (node (lf 134702591025317) (lf 1135033558256893980) (lf 134702591025317) (lf 134702591025317)) (node (lf 12765696389844703002698) (lf 123153356161100) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 13872496543863466164312) (lf 15235514428) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 33537051025421) (lf 125353251864630) (lf 120957419618342) (lf 33537051025421)) (node (lf 12349472928) (lf 1008901982096457774) (lf 12349472928) (lf 12349472928)) (node (lf 15101272225) (lf 9298194964217533874272) (lf 15101272225) (lf 15101272225)) (node (lf 3260687) (lf 6051252709085342334988) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597579) (lf 3457357) (lf 7969669061156398088212) (lf 1597579)) (node (lf 3288670245) (lf 1035953267681312868) (lf 999920078051590232) (lf 3288670245)) (node (lf 16040730767) (lf 1008908577555300406) (lf 16040730767) (lf 16040730767)) (node (lf 1958059) (lf 1022435872601735188) (lf 1958059) (lf 1958059))) (node (node (lf 81000833945388945089052676) (lf 3473785) (lf 8191102048734865047574) (lf 81000833945388945089052676)) (node (lf 8781442908838841073806) (lf 138546787041308) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232775721043) (lf 8855401027962940342330) (lf 52232775721043) (lf 52232775721043)) (node (lf 811059) (lf 1022413883576811558) (lf 811059) (lf 811059))) (node (node (lf 10256777044238889312262) (lf 837765192095219719) (lf 990893083829141536) (lf 10256777044238889312262)) (node (lf 93696104730989123407855638) (lf 810743598491795502) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353243) (lf 981902374564741206) (lf 16980353243) (lf 16980353243)) (node (lf 1711436586065756220) (lf 124809335308356) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 14966546583) (lf 1026922978548154426) (lf 882802288551755824) (lf 14966546583)) (node (lf 15369543875) (lf 1144009971320422446) (lf 15369543875) (lf 15369543875)) (node (lf 107598678076771388835266596) (lf 9372081021903331885156) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195163) (lf 792710504392294412) (lf 3195163) (lf 3195163)))) (node (node (node (lf 188423) (lf 3391835) (lf 990879888884105236) (lf 188423)) (node (lf 8560118009301034123428) (lf 1144040757645852677) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 62128917192781) (lf 981902372551442486) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974509) (lf 1130517865746268182) (lf 1974509) (lf 1974509))) (node (node (lf 1140973581) (lf 3539327) (lf 990906277297782806) (lf 1140973581)) (node (lf 16174686383) (lf 126450682920988) (lf 16174686383) (lf 16174686383)) (node (lf 135804250415303) (lf 8486529196882861523002) (lf 135804250415303) (lf 135804250415303)) (node (lf 1728691) (lf 1022424879364341808) (lf 1728691) (lf 1728691))) (node (node (lf 5973155865) (lf 1135002771930857479) (lf 990906277968871456) (lf 5973155865)) (node (lf 12416622745) (lf 8043618181331607306286) (lf 12416622745) (lf 12416622745)) (node (lf 1843423) (lf 9372026971011221946454) (lf 1843423) (lf 1843423)) (node (lf 17114833121) (lf 1130525566756962392) (lf 17114833121) (lf 17114833121))) (node (node (lf 1297089471455625232) (lf 125353251864652) (lf 999920075367235632) (lf 1297089471455625232)) (node (lf 8486466154191170060422) (lf 8264979113515059462196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608413863) (lf 1022407284762116108) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309863) (lf 1044912086343729164) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1187975) (lf 3424613) (lf 7674674278363839266836) (lf 1187975)) (node (lf 12550758539) (lf 837765192095219740) (lf 12550758539) (lf 12550758539)) (node (lf 6107619411) (lf 1035951066443415606) (lf 6107619411) (lf 6107619411)) (node (lf 16040911023) (lf 137999044558874) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026940557) (lf 5100503047) (lf 8191147086930162090010) (lf 14026940557)) (node (lf 837768498751226002) (lf 119854821228572) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 66526963769369) (lf 1008923970718318668) (lf 66526963769369) (lf 66526963769369)) (node (lf 8523817079) (lf 1130517868027969592) (lf 8523817079) (lf 8523817079))) (node (node (lf 50031738707979) (lf 1144013269854748677) (lf 8560226089090658467876) (lf 50031738707979)) (node (lf 1126002723126591642) (lf 8043744282121173909550) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1585320401457315920) (lf 1035947769116541018) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3514795) (lf 666609714691473420) (lf 3514795) (lf 3514795))) (node (node (lf 10773132748219717271556) (lf 1035945571099918422) (lf 107756703432764) (lf 10773132748219717271556)) (node (lf 14027399365) (lf 8486466143189543338036) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642281) (lf 1022401787338113038) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178809) (lf 8191048001141289992206) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 548875) (lf 3195205) (lf 891790796243058702) (lf 548875)) (node (lf 96218610196643) (lf 1035951066443415557) (lf 120960238354494) (lf 96218610196643)) (node (lf 44535388872717) (lf 1035926878395613236) (lf 44535388872717) (lf 44535388872717)) (node (lf 811083) (lf 1022407285298987028) (lf 811083) (lf 811083))) (node (node (lf 5033287691) (lf 3482023) (lf 7231844335302459260950) (lf 5033287691)) (node (lf 34637770743847) (lf 98964099989532) (lf 34637770743847) (lf 34637770743847)) (node (lf 16443449541) (lf 963872580610654266) (lf 16443449541) (lf 16443449541)) (node (lf 16175145137) (lf 124809335013408) (lf 16175145137) (lf 16175145137))) (node (node (lf 1220629) (lf 8053293063) (lf 8560027928508030550048) (lf 1220629)) (node (lf 1098979476296319124) (lf 1144046255204073500) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 104576584825607806998102042) (lf 1144039658134208588) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 13872496542763149099064) (lf 124807723647038) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 33537050976269) (lf 126450682740743) (lf 936839987327385638) (lf 33537050976269)) (node (lf 5570617411) (lf 8855464071760653877294) (lf 5570617411) (lf 5570617411)) (node (lf 843875) (lf 9372026976508780085344) (lf 843875) (lf 843875)) (node (lf 3195157) (lf 720652910354235404) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3260753) (lf 7674539170375017906196) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 125353252028516) (lf 7046832169) (lf 7046832169)) (node (lf 16040845511) (lf 102262634922038) (lf 16040845511) (lf 16040845511)) (node (lf 2056363) (lf 1130488178931875862) (lf 2056363) (lf 2056363))) (node (node (lf 79174300680324) (lf 3391869) (lf 7674674279463350894614) (lf 79174300680324)) (node (lf 1450033) (lf 981886979388424220) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 8265123232001670463546) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007267) (lf 137999849865254) (lf 2007267) (lf 2007267))) (node (node (lf 14429642899) (lf 963865986695086126) (lf 936836688792485920) (lf 14429642899)) (node (lf 31339772813353) (lf 95662612332590) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332690034775) (lf 8855446079352376918102) (lf 53332690034775) (lf 53332690034775)) (node (lf 16980484317) (lf 1022435875957178438) (lf 16980484317) (lf 16980484317))) (node (node (lf 999887088542466190) (lf 1035930177937129530) (lf 120958090706992) (lf 999887088542466190)) (node (lf 12027664485213765386246) (lf 963869282075590708) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9003074085041039229124) (lf 1135033558257041510) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211553) (lf 828739301411323916) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1237127) (lf 3539291) (lf 738671706910261268) (lf 1237127)) (node (lf 3154468875) (lf 1135039056419192944) (lf 3154468875) (lf 3154468875)) (node (lf 12396644407632368042000) (lf 1080981565829988406) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1957999) (lf 1022439171270885398) (lf 1957999) (lf 1957999))) (node (node (lf 2214731789) (lf 98959536390149) (lf 720660606801412122) (lf 2214731789)) (node (lf 16174686353) (lf 139646433067036) (lf 16174686353) (lf 16174686353)) (node (lf 122609976533143) (lf 9371972912422530613306) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131109) (lf 124809335144496) (lf 8121131109) (lf 8121131109))) (node (node (lf 14563877015) (lf 837768495663366196) (lf 999920074293493792) (lf 14563877015)) (node (lf 34638710399003) (lf 8855274920576303972398) (lf 34638710399003) (lf 34638710399003)) (node (lf 17114587355) (lf 8412724223781565628506) (lf 17114587355) (lf 17114587355)) (node (lf 16980517089) (lf 127558584336488) (lf 16980517089) (lf 16980517089))) (node (node (lf 1843361) (lf 131950321729612) (lf 120958627577912) (lf 1843361)) (node (lf 5973286983) (lf 9297996781644673400884) (lf 5973286983) (lf 5973286983)) (node (lf 8781695141208057757862) (lf 76972458213388) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457327) (lf 8560226075896518934540) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1187973) (lf 3408231) (lf 936830091722719252) (lf 1187973)) (node (lf 15906250917) (lf 1008901980485435420) (lf 15906250917) (lf 15906250917)) (node (lf 12470404365078690807826) (lf 1144037459110920246) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1974385) (lf 1022435873004388378) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 119855827861532) (lf 84666556579866) (lf 1204243)) (node (lf 33538930286613) (lf 1035951066443415580) (lf 33538930286613) (lf 33538930286613)) (node (lf 12691900407449987383320) (lf 1135024762163740748) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8523800679) (lf 1130525564609478712) (lf 8523800679) (lf 8523800679))) (node (node (lf 12550627475) (lf 102258474139653) (lf 792724798043455526) (lf 12550627475)) (node (lf 68723570810909) (lf 963865985822670894) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101321437) (lf 9298239996915272777818) (lf 15101321437) (lf 15101321437)) (node (lf 3211529) (lf 990873291277369356) (lf 3211529) (lf 3211529))) (node (node (lf 99517145063587) (lf 117656804851798) (lf 122052099424316) (lf 99517145063587)) (node (lf 15638077641) (lf 9371909858729212428340) (lf 15638077641) (lf 15638077641)) (node (lf 132506789404873) (lf 1022413881966198798) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309881) (lf 990879888481452046) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 1044913185855356942) (lf 77978150488493595035746308)) (node (lf 1035920284480454790) (lf 1080987064797626464) (lf 122060555403326) (lf 1035920284480454790)) (node (lf 12249124496039062568972) (lf 9298239976024551850036) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958125) (lf 1022418280415428628) (lf 1958125) (lf 1958125))) (node (node (lf 13624254603) (lf 3473779) (lf 8560009908611962896406) (lf 13624254603)) (node (lf 91277957943850287122169870) (lf 5100716060) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14832672917) (lf 1035930175722324026) (lf 14832672917) (lf 14832672917)) (node (lf 974965) (lf 1022408385884373028) (lf 974965) (lf 974965))) (node (node (lf 10182836931263069331460) (lf 138547525812252) (lf 990883188224344096) (lf 10182836931263069331460)) (node (lf 31339772796967) (lf 810743594062610478) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733373595) (lf 1144040757645852748) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007675) (lf 138003205521470) (lf 1007675) (lf 1007675))) (node (node (lf 10478020865789331144716) (lf 138547391594550) (lf 1044926379994890278) (lf 10478020865789331144716)) (node (lf 14161600707) (lf 8855473078959908634670) (lf 14161600707) (lf 14161600707)) (node (lf 1892579) (lf 1035953266674679908) (lf 1892579) (lf 1892579)) (node (lf 3326229) (lf 990879888347234316) (lf 3326229) (lf 3326229)))) (node (node (node (lf 303109) (lf 3490135) (lf 6125039689778361270292) (lf 303109)) (node (lf 12416524455) (lf 1144039658738401380) (lf 12416524455) (lf 12416524455)) (node (lf 1071978771065159878) (lf 119852807847990) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7584194661) (lf 1022418280549646358) (lf 7584194661) (lf 7584194661))) (node (node (lf 9961448974183116652550) (lf 3506557) (lf 936831191234347030) (lf 9961448974183116652550)) (node (lf 1369155862660497424) (lf 1080966172666970140) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 52232641372183) (lf 9298140900131284402234) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023651) (lf 1130517866820010022) (lf 2023651) (lf 2023651))) (node (node (lf 2214797335) (lf 1026916381478387758) (lf 1044923081459990560) (lf 2214797335)) (node (lf 66524279136281) (lf 1026916379263418414) (lf 66524279136281) (lf 66524279136281)) (node (lf 1576312652513886294) (lf 8486529212276024311894) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 14093884496544902529118) (lf 1022435876628267088) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 122056126677134) (lf 1135009369605242938) (lf 891809487940730928) (lf 122056126677134)) (node (lf 118210990497987) (lf 1035926877187260468) (lf 118210990497987) (lf 118210990497987)) (node (lf 9003074083391570215076) (lf 1144046255204139120) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178789) (lf 76969975185420) (lf 3178789) (lf 3178789)))) (node (node (node (lf 335879) (lf 3318163) (lf 747678906165018644) (lf 335879)) (node (lf 1433771) (lf 138547391594616) (lf 1433771) (lf 1433771)) (node (lf 16174948553) (lf 1008926169741606966) (lf 16174948553) (lf 16174948553)) (node (lf 8523735143) (lf 1022407285701640218) (lf 8523735143) (lf 8523735143))) (node (node (lf 5436088337) (lf 3624108037) (lf 6494001596149522546714) (lf 5436088337)) (node (lf 3691421747) (lf 1035945568885194780) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571222) (lf 9371981919621785370682) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852564533) (lf 1044959919931719728) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416458905) (lf 1008905279020367879) (lf 792723698397610020) (lf 12416458905)) (node (lf 94905178124558541550665754) (lf 963865983540887598) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827031) (lf 9298167939321234718810) (lf 1827031) (lf 1827031)) (node (lf 139654890127584) (lf 639588117061419020) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 11208532131) (lf 138547391594572) (lf 972878680487870520) (lf 11208532131)) (node (lf 7047028805) (lf 1008905279020564532) (lf 7047028805) (lf 7047028805)) (node (lf 66527500755045) (lf 1022425976460066828) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244337) (lf 6124985643284297842702) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1253521) (lf 3178857) (lf 1044916484390223892) (lf 1253521)) (node (lf 129754184630436) (lf 95665565057052) (lf 129754184630436) (lf 129754184630436)) (node (lf 1728659) (lf 1135032458745249846) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510795824) (lf 1044959918455324698) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5570224147) (lf 125351036682245) (lf 1044919782925107226) (lf 5570224147)) (node (lf 93091568025198314593337380) (lf 1144037459110920220) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709622509769) (lf 1035947767908483148) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986798647) (lf 107758783856700) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698373275) (lf 117656670355510) (lf 828753594928267302) (lf 14698373275)) (node (lf 34638576148527) (lf 8486484154289517969454) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709890961617) (lf 9372081016405773746266) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326217) (lf 6124994649384040972300) (lf 3326217) (lf 3326217))) (node (node (lf 15369314469) (lf 1026940570734198874) (lf 120959432949820) (lf 15369314469)) (node (lf 5167996995) (lf 981883682867068980) (lf 5167996995) (lf 5167996995)) (node (lf 1080992019110461608) (lf 1022425976594284558) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3440955) (lf 990883187016384526) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155653) (lf 3195197) (lf 990888684574605326) (lf 155653)) (node (lf 56628003282983) (lf 119855693889626) (lf 1044949469739221052) (lf 56628003282983)) (node (lf 1663171) (lf 1008905280631341108) (lf 1663171) (lf 1663171)) (node (lf 909421) (lf 1022439170734014478) (lf 909421) (lf 909421))) (node (node (lf 1646761) (lf 3457387) (lf 1044916484390240276) (lf 1646761)) (node (lf 1433647) (lf 98961147199516) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 1144040757645852726) (lf 14698569875) (lf 14698569875)) (node (lf 16175194321) (lf 124805307662368) (lf 16175194321) (lf 16175194321))) (node (node (lf 14161191059) (lf 126450682527751) (lf 990900780007997466) (lf 14161191059)) (node (lf 101716973740181) (lf 1144039658134208540) (lf 101716973740181) (lf 101716973740181)) (node (lf 1794139) (lf 1026943867054456908) (lf 1794139) (lf 1794139)) (node (lf 139654554501334) (lf 138002668585020) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 33537319477275) (lf 123151745204231) (lf 91263626346534) (lf 33537319477275)) (node (lf 1515697) (lf 8412724199592309817390) (lf 1515697) (lf 1515697)) (node (lf 15101304993) (lf 9371972933313251541088) (lf 15101304993) (lf 15101304993)) (node (lf 3162383) (lf 693631312455745548) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597575) (lf 3342663) (lf 5903633724897170210836) (lf 1597575)) (node (lf 3288670247) (lf 123154362990688) (lf 8560262142076933308496) (lf 3288670247)) (node (lf 16040730823) (lf 102259682132022) (lf 16040730823) (lf 16040730823)) (node (lf 1958115) (lf 1022424877485293588) (lf 1958115) (lf 1958115))) (node (node (lf 1155085) (lf 3408249) (lf 7231871356900223533078) (lf 1155085)) (node (lf 96218744414351) (lf 126450682740764) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269451923604) (lf 8043744288718243676218) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 974931) (lf 1022431475628900388) (lf 974931) (lf 974931))) (node (node (lf 10256632912558071889926) (lf 810743599364210734) (lf 828750296393383968) (lf 10256632912558071889926)) (node (lf 34638307680295) (lf 8264952088618760306734) (lf 34638307680295) (lf 34638307680295)) (node (lf 9224362949183415074970) (lf 1144052852273938508) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2072701) (lf 1022425980218163268) (lf 2072701) (lf 2072701))) (node (node (lf 14966595735) (lf 102259682131975) (lf 828759092620623920) (lf 14966595735)) (node (lf 11953940559313576148996) (lf 9298239972726016966702) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731139018789) (lf 9372026978707803340900) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293463) (lf 6789149493632830849036) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1613957) (lf 3293529) (lf 7231844334202947633172) (lf 1613957)) (node (lf 12416589993) (lf 126452763656294) (lf 12416589993) (lf 12416589993)) (node (lf 1071978770662473870) (lf 8053686326) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 8389501005) (lf 1022424877619511318) (lf 8389501005) (lf 8389501005))) (node (node (lf 11745222795) (lf 3441023) (lf 1044917583901868054) (lf 11745222795)) (node (lf 11879702697) (lf 119852807847964) (lf 11879702697) (lf 11879702697)) (node (lf 119311441748167) (lf 1008908579166224442) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056371) (lf 1022418282294476848) (lf 2056371) (lf 2056371))) (node (node (lf 5972893717) (lf 95666572296238) (lf 8560172043696106668064) (lf 5972893717)) (node (lf 11511308765289750265880) (lf 1144009971319881774) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 15101321431) (lf 9371981935014948159574) (lf 15101321431) (lf 15101321431)) (node (lf 17114783983) (lf 1044959922079203408) (lf 17114783983) (lf 17114783983))) (node (node (lf 10625756950164750401552) (lf 119852807847943) (lf 990906279042613296) (lf 10625756950164750401552)) (node (lf 15503777987) (lf 837768491838160948) (lf 15503777987) (lf 15503777987)) (node (lf 108203214782563297027211302) (lf 1022399588180606988) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3326245) (lf 1044912086343712780) (lf 3326245) (lf 3326245)))) (node (node (node (lf 598041) (lf 3514795) (lf 990888684977258516) (lf 598041)) (node (lf 12550791339) (lf 1144052852743716988) (lf 12550791339) (lf 12550791339)) (node (lf 132506252353681) (lf 1135026961187029046) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194287) (lf 124804905009178) (lf 16175194287) (lf 16175194287))) (node (node (lf 14026940559) (lf 102263641554972) (lf 792718200973688858) (lf 14026940559)) (node (lf 12148170899) (lf 1008926169741606940) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769431) (lf 1144016568390189114) (lf 66526963769431) (lf 66526963769431)) (node (lf 16443547829) (lf 1022425979412856888) (lf 16443547829) (lf 16443547829))) (node (node (lf 32437539397651) (lf 98964099989509) (lf 90164114718756) (lf 32437539397651)) (node (lf 137451504287898) (lf 95665565302830) (lf 137451504287898) (lf 137451504287898)) (node (lf 53332690018337) (lf 9298185953719744233562) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293443) (lf 6124985642184786214924) (lf 3293443) (lf 3293443))) (node (node (lf 8338730055520019054755) (lf 1008923973335646294) (lf 8560226100085774745656) (lf 8338730055520019054755)) (node (lf 14027399367) (lf 1144013269854945332) (lf 14027399367) (lf 14027399367)) (node (lf 66527500738633) (lf 1044959917515800588) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424567) (lf 6493947546356924235790) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548871) (lf 3350935) (lf 120955809005582) (lf 548871)) (node (lf 88858040197222780681601030) (lf 1144034160575987717) (lf 122060555403324) (lf 88858040197222780681601030)) (node (lf 14698504331) (lf 8855464075059188760628) (lf 14698504331) (lf 14698504331)) (node (lf 909411) (lf 720657310883774484) (lf 909411) (lf 909411))) (node (node (lf 1812045835) (lf 3408241) (lf 6125039690877872898070) (lf 1812045835)) (node (lf 34637904994343) (lf 1026919677798285340) (lf 34637904994343) (lf 34637904994343)) (node (lf 14832836805) (lf 138546787582006) (lf 14832836805) (lf 14832836805)) (node (lf 16175177937) (lf 1022431475360464928) (lf 16175177937) (lf 16175177937))) (node (node (lf 12013756563) (lf 131948911755271) (lf 6789140497428692369440) (lf 12013756563)) (node (lf 134702322458773) (lf 1144040757645852700) (lf 134702322458773) (lf 134702322458773)) (node (lf 12765696389844703002650) (lf 1144037459110920268) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 13872496543863466164280) (lf 16846127164) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 18143888187405) (lf 125351036895239) (lf 999890383050080294) (lf 18143888187405)) (node (lf 1597507) (lf 9298167915131978907694) (lf 1597507) (lf 1597507)) (node (lf 15101206689) (lf 9371981940512506298464) (lf 15101206689) (lf 15101206689)) (node (lf 3293455) (lf 6493974566855176880140) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335443) (lf 3490125) (lf 990874391325884436) (lf 1335443)) (node (lf 3825541157) (lf 1080989263820882020) (lf 8560289168072744091736) (lf 3825541157)) (node (lf 14966939847) (lf 1026922976333217846) (lf 14966939847) (lf 14966939847)) (node (lf 1859787) (lf 1022439171136667668) (lf 1859787) (lf 1859787))) (node (node (lf 9887797105876965343236) (lf 3187075) (lf 792716001816215574) (lf 9887797105876965343236)) (node (lf 1071953480082866318) (lf 139646432886812) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 48934106587207) (lf 963872582892437562) (lf 48934106587207) (lf 48934106587207)) (node (lf 679987) (lf 1022418281623388198) (lf 679987) (lf 679987))) (node (node (lf 10256777044238822162438) (lf 837765197262700590) (lf 8560118000500578123808) (lf 10256777044238822162438)) (node (lf 93696104703966975552176150) (lf 9297969756748374245422) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16980386013) (lf 9298140915524447191126) (lf 16980386013) (lf 16980386013)) (node (lf 1711436586065690684) (lf 1022439174357893188) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14966546575) (lf 1035930175722176517) (lf 891809487940714544) (lf 14966546575)) (node (lf 15369576645) (lf 9372080992216517935150) (lf 15369576645) (lf 15369576645)) (node (lf 134705812644037) (lf 1080990362460094566) (lf 134705812644037) (lf 134705812644037)) (node (lf 3391773) (lf 7674638245168773726220) (lf 3391773) (lf 3391773)))) (node (node (node (lf 319495) (lf 3440987) (lf 8191075026037589147668) (lf 319495)) (node (lf 1400875) (lf 1144040758250029158) (lf 1400875) (lf 1400875)) (node (lf 62127843418129) (lf 1008923970718318646) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980484325) (lf 1022435872735952918) (lf 16980484325) (lf 16980484325))) (node (node (lf 2214731791) (lf 119855693643783) (lf 8191291199919214952470) (lf 2214731791)) (node (lf 1450153) (lf 131948912148508) (lf 1450153) (lf 1450153)) (node (lf 119311441649815) (lf 8855464078357723643962) (lf 119311441649815) (lf 119311441649815)) (node (lf 9224480056518695862450) (lf 1022425978875985968) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268893333) (lf 1135002772669693998) (lf 8560226086891635212320) (lf 10268893333)) (node (lf 101716906541208) (lf 8264979110216524578862) (lf 101716906541208) (lf 101716906541208)) (node (lf 17114603743) (lf 1135024762164019286) (lf 17114603743) (lf 17114603743)) (node (lf 2089213) (lf 1044959922616074328) (lf 2089213) (lf 2089213))) (node (node (lf 10625756950164750401552) (lf 126450682920965) (lf 101159230996536) (lf 10625756950164750401552)) (node (lf 1646665) (lf 8486340042399976734772) (lf 1646665) (lf 1646665)) (node (lf 135805189808295) (lf 1022408384273760268) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309867) (lf 7969876222341210996748) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1253511) (lf 3457381) (lf 990893083023835156) (lf 1253511)) (node (lf 11879669925) (lf 95662612267036) (lf 11879669925) (lf 11879669925)) (node (lf 5839151123) (lf 1080987063388209206) (lf 5839151123) (lf 5839151123)) (node (lf 2089199) (lf 1022424877887946778) (lf 2089199) (lf 2089199))) (node (node (lf 14027071633) (lf 9060319260) (lf 828746997992718362) (lf 14027071633)) (node (lf 1482805) (lf 1135026961187029020) (lf 1482805) (lf 1482805)) (node (lf 12691792317210438467608) (lf 1035945568885194828) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8121147495) (lf 1022435875017654328) (lf 8121147495) (lf 8121147495))) (node (node (lf 10404368996933625331722) (lf 1144013270325116980) (lf 999920074561929252) (lf 10404368996933625331722)) (node (lf 33539064504349) (lf 8265105211006091182126) (lf 33539064504349) (lf 33539064504349)) (node (lf 1585320401457315872) (lf 9298194960918998990938) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3547567) (lf 666609714825691148) (lf 3547567) (lf 3547567))) (node (node (lf 10773348921001831055364) (lf 1080981567239487574) (lf 114354578505788) (lf 10773348921001831055364)) (node (lf 14564270277) (lf 8855401024664405458996) (lf 14564270277) (lf 14564270277)) (node (lf 108807456308923179341512744) (lf 1022405085873045518) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211577) (lf 6125039686479826386958) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 286739) (lf 3227973) (lf 972855590743687182) (lf 286739)) (node (lf 127005338427555) (lf 1035951066443415559) (lf 120960775290942) (lf 127005338427555)) (node (lf 12249124497688531386436) (lf 9298194940028278063156) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 811051) (lf 1022408384810631188) (lf 811051) (lf 811051))) (node (node (lf 9597722763) (lf 3359091) (lf 7674566193072293806102) (lf 9597722763)) (node (lf 25841409253391) (lf 1135006070465789980) (lf 25841409253391) (lf 25841409253391)) (node (lf 14564237461) (lf 981886979388571706) (lf 14564237461) (lf 14564237461)) (node (lf 132506789224625) (lf 138003474546720) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 83417800140907063963435012) (lf 9060679708) (lf 6789149504627947126816) (lf 83417800140907063963435012)) (node (lf 9002839869819446395028) (lf 138546787581980) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610379350227) (lf 1080990361923141708) (lf 122610379350227) (lf 122610379350227)) (node (lf 1024123) (lf 124808529051710) (lf 1024123) (lf 1024123))) (node (node (lf 10477894764999764770828) (lf 131950321729590) (lf 972868784883220518) (lf 10477894764999764770828)) (node (lf 13356277955) (lf 1026916380605972526) (lf 13356277955) (lf 13356277955)) (node (lf 811075) (lf 1135030259722158176) (lf 811075) (lf 811075)) (node (lf 3227925) (lf 7231844329804901122060) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1089541) (lf 3342673) (lf 990876590349172756) (lf 1089541)) (node (lf 7046897705) (lf 125352379449351) (lf 7046897705) (lf 7046897705)) (node (lf 14966907023) (lf 1135009369000722486) (lf 14966907023) (lf 14966907023)) (node (lf 1663147) (lf 1022405086409916438) (lf 1663147) (lf 1663147))) (node (node (lf 1171471) (lf 3416479) (lf 990893083158052886) (lf 1171471)) (node (lf 62125695688745) (lf 1008908577555300380) (lf 62125695688745) (lf 62125695688745)) (node (lf 48934106488855) (lf 8486484160886587736122) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007251) (lf 1022424878693253158) (lf 2007251) (lf 2007251))) (node (node (lf 963853893275631750) (lf 963865983540641799) (lf 972865486348320800) (lf 963853893275631750)) (node (lf 31339772813337) (lf 963865983540707374) (lf 31339772813337) (lf 31339772813337)) (node (lf 69825498701915) (lf 1008923972329013334) (lf 69825498701915) (lf 69825498701915)) (node (lf 1139548161054703836) (lf 124809335324742) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 122056529363094) (lf 1080966174076698682) (lf 999895880608219184) (lf 122056529363094)) (node (lf 12027736542807803314182) (lf 981883680853508148) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9003074085041039229092) (lf 1144040757646000230) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244321) (lf 7231952416195958210572) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1368199) (lf 3162463) (lf 7674584206371291693076) (lf 1368199)) (node (lf 3959775267) (lf 1144046255673950320) (lf 3959775267) (lf 3959775267)) (node (lf 12396716465226405969936) (lf 117655797940278) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7584211047) (lf 1130525562327777302) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288473613) (lf 98964972404764) (lf 7674566195271317061658) (lf 3288473613)) (node (lf 16174686377) (lf 981902372551442460) (lf 16174686377) (lf 16174686377)) (node (lf 135804116066455) (lf 8855473085556978401338) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131061) (lf 138003474677808) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805780629) (lf 98964972601396) (lf 1044956070567280672) (lf 10805780629)) (node (lf 33539064487963) (lf 837765196256067630) (lf 33539064487963) (lf 33539064487963)) (node (lf 1827035) (lf 8486511200076538052698) (lf 1827035) (lf 1827035)) (node (lf 2072817) (lf 1044959923018727518) (lf 2072817) (lf 2072817))) (node (node (lf 15100813457) (lf 131948912148487) (lf 999900278654730296) (lf 15100813457)) (node (lf 7047028807) (lf 9371783757939645825076) (lf 7047028807) (lf 7047028807)) (node (lf 9076870067985174806694) (lf 124803965485068) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522863) (lf 990910674673270796) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1253509) (lf 3424615) (lf 972858889278554132) (lf 1253509)) (node (lf 15906250893) (lf 1026916379263352860) (lf 15906250893) (lf 15906250893)) (node (lf 1761491) (lf 1035953265466703926) (lf 1761491) (lf 1761491)) (node (lf 62129454063665) (lf 124809334964250) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1543675923) (lf 123151744991237) (lf 936833390257602586) (lf 1543675923)) (node (lf 64325524332597) (lf 1080987063388209180) (lf 64325524332597) (lf 64325524332597)) (node (lf 15101272279) (lf 1144031961552699468) (lf 15101272279) (lf 15101272279)) (node (lf 8523800663) (lf 1044959920468590648) (lf 8523800663) (lf 8523800663))) (node (node (lf 14698111123) (lf 5100716037) (lf 990888686185218086) (lf 14698111123)) (node (lf 1423205656064114740) (lf 9298122879135705120814) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 123710025179345) (lf 9372026973210245202010) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227913) (lf 8191020978444014092300) (lf 3227913) (lf 3227913))) (node (node (lf 12148056227) (lf 1135024762902249558) (lf 127550328651836) (lf 12148056227)) (node (lf 15638143177) (lf 8265123228703135580212) (lf 15638143177) (lf 15638143177)) (node (lf 132506789388489) (lf 1022418280012775438) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326265) (lf 747675607495917582) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 990906276760911886) (lf 1138821)) (node (lf 1035923583082487942) (lf 1080987063388209159) (lf 1044957166320730174) (lf 1035923583082487942)) (node (lf 12249124497688531337228) (lf 9372026952319524274228) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1941731) (lf 81370504724500) (lf 1941731) (lf 1941731))) (node (node (lf 10403045515) (lf 3506547) (lf 6789140491931134230550) (lf 10403045515)) (node (lf 91277957943850287122137102) (lf 117653515976732) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1098999269854691524) (lf 1080966172667117626) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 958563) (lf 1022418281489170468) (lf 958563) (lf 958563))) (node (node (lf 12147925139) (lf 139646432673797) (lf 8560036935707285307424) (lf 12147925139)) (node (lf 31339772796951) (lf 6862999539014284247086) (lf 31339772796951) (lf 31339772796951)) (node (lf 122610245066907) (lf 131949449314380) (lf 122610245066907) (lf 122610245066907)) (node (lf 2072827) (lf 15235514430) (lf 2072827) (lf 2072827))) (node (node (lf 10805797015) (lf 139646903238710) (lf 990906278371524646) (lf 10805797015)) (node (lf 8338874188302428700867) (lf 1035923579860729902) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859779) (lf 9298194966416557129828) (lf 1859779) (lf 1859779)) (node (lf 3162391) (lf 8191075021639542636556) (lf 3162391) (lf 3162391)))) (node (node (node (lf 565253) (lf 3178841) (lf 6493974571253223391252) (lf 565253)) (node (lf 15637749927) (lf 1080990361923141637) (lf 15637749927) (lf 15637749927)) (node (lf 999913480043151502) (lf 123151745384502) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 8389533805) (lf 124804636573718) (lf 8389533805) (lf 8389533805))) (node (node (lf 1215997189231337478) (lf 3539325) (lf 120956345876502) (lf 1215997189231337478)) (node (lf 11216124826914795094032) (lf 102262634922012) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 103367511432038939215151174) (lf 9371927876426256826426) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023635) (lf 1022435873809694758) (lf 2023635) (lf 2023635))) (node (node (lf 3825410071) (lf 1035923578652311557) (lf 936836688792502304) (lf 3825410071)) (node (lf 66524279119913) (lf 1035923578652377134) (lf 66524279119913) (lf 66524279119913)) (node (lf 1576329145255452758) (lf 8855464093750886432854) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 14093884496544902529086) (lf 124809335406672) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1318945) (lf 1144016568389681157) (lf 972874282441359408) (lf 1318945)) (node (lf 127007083520195) (lf 1080962874132054068) (lf 127007083520195) (lf 127007083520195)) (node (lf 1892455) (lf 9372081028500401651824) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 936825693676208140) (lf 3195173) (lf 3195173)))) (node (node (node (lf 204817) (lf 3375457) (lf 990883187419037716) (lf 204817)) (node (lf 1400995) (lf 139646433427461) (lf 1400995) (lf 1400995)) (node (lf 16175079633) (lf 1026940568519524406) (lf 16175079633) (lf 16175079633)) (node (lf 7449927727) (lf 1022408385213284378) (lf 7449927727) (lf 7449927727))) (node (node (lf 5436219409) (lf 3624108039) (lf 747682204699901978) (lf 5436219409)) (node (lf 3959857203) (lf 1080981565829988380) (lf 3959857203) (lf 3959857203)) (node (lf 9076770979996205891734) (lf 1080966173204283450) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549861) (lf 124806918275128) (lf 16980549861) (lf 16980549861))) (node (node (lf 14563942553) (lf 1008905281637974068) (lf 8560081973902582349860) (lf 14563942553)) (node (lf 94905178124558541550600218) (lf 981880382318805038) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17114587351) (lf 9371954915616207143002) (lf 17114587351) (lf 17114587351)) (node (lf 3162371) (lf 7674485122781442850828) (lf 3162371) (lf 3162371))) (node (node (lf 11476967587) (lf 138547525812300) (lf 120958627594296) (lf 11476967587)) (node (lf 5973352521) (lf 1026919677798481972) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642343) (lf 1022431474018287628) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260721) (lf 666610814337318926) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1384593) (lf 3309929) (lf 936830091722735636) (lf 1384593)) (node (lf 1062946280492531852) (lf 1135002771930857500) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 14698602707) (lf 1144039658134208566) (lf 14698602707) (lf 14698602707)) (node (lf 13577312605488242360368) (lf 1022407286104293408) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5570256915) (lf 125353251864604) (lf 936833390257618970) (lf 5570256915)) (node (lf 93091568025198314593337364) (lf 1035953265466703900) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709622509721) (lf 1080983764853276748) (lf 123709622509721) (lf 123709622509721)) (node (lf 7986667575) (lf 124807723647036) (lf 7986667575) (lf 7986667575))) (node (node (lf 120409073868939) (lf 119852807667717) (lf 828753595062485030) (lf 120409073868939)) (node (lf 69823216705591) (lf 8855419035764380090414) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305049) (lf 8486529217773582450784) (lf 15101305049) (lf 15101305049)) (node (lf 3195149) (lf 6789077436038792790028) (lf 3195149) (lf 3195149))) (node (node (lf 125906229469349) (lf 1035947767908483077) (lf 120959567183932) (lf 125906229469349)) (node (lf 6107537483) (lf 9298140896832749518900) (lf 6107537483) (lf 6107537483)) (node (lf 8855486620552901755048) (lf 1022431474152505358) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3473723) (lf 8191102044336818536462) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 90119) (lf 3244349) (lf 8191147080333092323342) (lf 90119)) (node (lf 56628540153895) (lf 119854821228551) (lf 120960775290940) (lf 56628540153895)) (node (lf 1794251) (lf 9298167918430513791028) (lf 1794251) (lf 1794251)) (node (lf 893027) (lf 1044959917650018318) (lf 893027) (lf 893027))) (node (node (lf 7379454317793767374980) (lf 3539307) (lf 8560226080294565445652) (lf 7379454317793767374980)) (node (lf 26941189349415) (lf 963869282075574300) (lf 26941189349415) (lf 26941189349415)) (node (lf 14832836819) (lf 131949449314358) (lf 14832836819) (lf 14832836819)) (node (lf 132507191877809) (lf 124805307678752) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403111059) (lf 126452897726492) (lf 990906277566218266) (lf 10403111059)) (node (lf 99517816152213) (lf 1080990361923141660) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232909905947) (lf 1035951066443415628) (lf 52232909905947) (lf 52232909905947)) (node (lf 66528306077753) (lf 124809065988156) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15944730714125) (lf 123154362794038) (lf 936839987327369254) (lf 15944730714125)) (node (lf 1515681) (lf 8486511175887282241582) (lf 1515681) (lf 1515681)) (node (lf 15101272273) (lf 8855473106447699329120) (lf 15101272273) (lf 15101272273)) (node (lf 3211535) (lf 7674539165976971395084) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204363) (lf 3375437) (lf 6789077440436839301140) (lf 1204363)) (node (lf 3825541159) (lf 1035953265466703877) (lf 999920077514719312) (lf 3825541159)) (node (lf 14027382927) (lf 963872580610506806) (lf 14027382927) (lf 14027382927)) (node (lf 2056431) (lf 1022425976996937748) (lf 2056431) (lf 2056431))) (node (node (lf 42333143965709) (lf 3424633) (lf 7674593214670058078230) (lf 42333143965709)) (node (lf 792729753094504590) (lf 131948911968284) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1098999269854576788) (lf 8265105217603160948794) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 974899) (lf 124809335046180) (lf 974899) (lf 974899))) (node (node (lf 10256777027746147745798) (lf 837765192095219717) (lf 828750296527601696) (lf 10256777027746147745798)) (node (lf 34638307581975) (lf 8486313017503677579310) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956382669815962) (lf 8412697199984778100822) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1711436586065756268) (lf 1022431477776384068) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14966595727) (lf 963872583764852794) (lf 8560118009296671146032) (lf 14966595727)) (node (lf 11953940561512800755716) (lf 9372026949020989390894) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 107598678076773038304280644) (lf 1135032458745413732) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326231) (lf 747674508118507532) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1105927) (lf 3342681) (lf 7674566191972782178324) (lf 1105927)) (node (lf 15637815465) (lf 126451891093511) (lf 15637815465) (lf 15637815465)) (node (lf 1712209) (lf 138546787221558) (lf 1712209) (lf 1712209)) (node (lf 16175177957) (lf 1022425977131155478) (lf 16175177957) (lf 16175177957))) (node (node (lf 1433743) (lf 3473791) (lf 8191237156723686408214) (lf 1433743)) (node (lf 132503030849705) (lf 123151745384476) (lf 132503030849705) (lf 132503030849705)) (node (lf 122610110881991) (lf 9298167921729048674362) (lf 122610110881991) (lf 122610110881991)) (node (lf 1859795) (lf 124806381404208) (lf 1859795) (lf 1859795))) (node (node (lf 3825475609) (lf 1135002771930857477) (lf 8560181050895361425440) (lf 3825475609)) (node (lf 11511308765289616048152) (lf 837765193303277614) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15101321431) (lf 1080981566367072342) (lf 15101321431) (lf 15101321431)) (node (lf 17114718431) (lf 124809335472216) (lf 17114718431) (lf 17114718431))) (node (node (lf 1297089471455658008) (lf 119855827861580) (lf 8560226095687728234544) (lf 1297089471455658008)) (node (lf 127008023044291) (lf 7896044232040197341236) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805324288199) (lf 1022401787203895308) (lf 135805324288199) (lf 135805324288199)) (node (lf 3162407) (lf 936825693676224524) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598057) (lf 3375461) (lf 828743699323617300) (lf 598057)) (node (lf 11745452171) (lf 810743593928343580) (lf 11745452171) (lf 11745452171)) (node (lf 1080987069898621072) (lf 1144034160575987766) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 17114718439) (lf 137999044542490) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805715085) (lf 5100503045) (lf 7674638252865355120666) (lf 10805715085)) (node (lf 12550824099) (lf 1035947767908483100) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882073) (lf 9372080998813587701818) (lf 66526426882073) (lf 66526426882073)) (node (lf 2007221) (lf 936849884207251512) (lf 2007221) (lf 2007221))) (node (node (lf 50031738724379) (lf 98964972961844) (lf 936838887815741476) (lf 50031738724379)) (node (lf 137451504222362) (lf 1135002771931103278) (lf 137451504222362) (lf 137451504222362)) (node (lf 53332689952801) (lf 9371972930014716657754) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326211) (lf 6493920523659648335884) (lf 3326211) (lf 3326211))) (node (node (lf 1351717) (lf 1026938371845161046) (lf 990910677626060856) (lf 1351717)) (node (lf 14564270279) (lf 8043744285419708792884) (lf 14564270279) (lf 14564270279)) (node (lf 66527500738601) (lf 1022398488803180558) (lf 66527500738601) (lf 66527500738601)) (node (lf 3473719) (lf 693632412101591054) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 999877188910546958) (lf 155659)) (node (lf 88859811084653856798556166) (lf 1144034161046044762) (lf 127558113624124) (lf 88859811084653856798556166)) (node (lf 44535388921925) (lf 1026919679140855860) (lf 44535388921925) (lf 44535388921925)) (node (lf 909387) (lf 1022405086275698708) (lf 909387) (lf 909387))) (node (node (lf 2885787659) (lf 3441009) (lf 6789122477532624715798) (lf 2885787659)) (node (lf 26941189316623) (lf 1035926877187244060) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443482329) (lf 139646433427510) (lf 16443482329) (lf 16443482329)) (node (lf 132507057660081) (lf 972865487086747680) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14161240211) (lf 131950455947292) (lf 738678303845810208) (lf 14161240211)) (node (lf 828761849185206420) (lf 131949449314332) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12765696389844702937114) (lf 1035953265466703948) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 13872496543863466033208) (lf 138003608223804) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 33537319477269) (lf 126450682740741) (lf 882796790993633318) (lf 33537319477269)) (node (lf 4765294659) (lf 9371954891426951331886) (lf 4765294659) (lf 4765294659)) (node (lf 8302034753247350751392) (lf 1080987063925211232) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3326223) (lf 6789122472035066576908) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597587) (lf 3211601) (lf 5903651739295679725588) (lf 1597587)) (node (lf 7046766629) (lf 1080989262411497479) (lf 1044957174105440350) (lf 7046766629)) (node (lf 13624729743) (lf 1035930175722176566) (lf 13624729743) (lf 13624729743)) (node (lf 1859755) (lf 1044959918052671508) (lf 1859755) (lf 1859755))) (node (node (lf 9887797112474236461060) (lf 3219847) (lf 8191147084731138834454) (lf 9887797112474236461060)) (node (lf 1071953480082833550) (lf 102259682131996) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 48934106587159) (lf 9298122885732774887482) (lf 48934106587159) (lf 48934106587159)) (node (lf 111830139851395718072385586) (lf 124805710315558) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10268893331) (lf 95666437718062) (lf 87965091463200) (lf 10268893331)) (node (lf 93696104730988573316399126) (lf 9371756733043346669614) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 138553499295962) (lf 9371927891819419615318) (lf 138553499295962) (lf 138553499295962)) (node (lf 14020088513050675347516) (lf 1044959921273897028) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14966513807) (lf 1035930177802911802) (lf 936845484885508144) (lf 14966513807)) (node (lf 1026930679425286276) (lf 837768490630168628) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 134705812644005) (lf 9298240003512342544486) (lf 134705812644005) (lf 134705812644005)) (node (lf 3490077) (lf 990888684440387596) (lf 3490077) (lf 3490077)))) (node (node (node (lf 581639) (lf 3473755) (lf 8560009907512451268628) (lf 581639)) (node (lf 3154468899) (lf 131950321795184) (lf 3154468899) (lf 3154468899)) (node (lf 62128917192777) (lf 1026938369496236086) (lf 62128917192777) (lf 62128917192777)) (node (lf 1941733) (lf 124809334931478) (lf 1941733) (lf 1941733))) (node (node (lf 3288473615) (lf 95666437472284) (lf 999920073622405142) (lf 3288473615)) (node (lf 1450129) (lf 8053686300) (lf 1450129) (lf 1450129)) (node (lf 135804250415255) (lf 1026922977675739194) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007157) (lf 1022431476434206768) (lf 2007157) (lf 2007157))) (node (node (lf 10805780631) (lf 1144009971790233646) (lf 990910676015448096) (lf 10805780631)) (node (lf 1531963) (lf 8412553062806469427246) (lf 1531963) (lf 1531963)) (node (lf 14967070935) (lf 1144031961552978006) (lf 14967070935) (lf 14967070935)) (node (lf 2089201) (lf 124809469722718) (lf 2089201) (lf 2089201))) (node (node (lf 1319065) (lf 126452763508812) (lf 936849882932019256) (lf 1319065)) (node (lf 4899528773) (lf 8855274923874838855732) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394310) (lf 1022413881831981068) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408175) (lf 8560172032700990390284) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1384583) (lf 3506533) (lf 8560117993903508357140) (lf 1384583)) (node (lf 11476967565) (lf 963865983540641820) (lf 11476967565) (lf 11476967565)) (node (lf 6107586627) (lf 123153356161078) (lf 6107586627) (lf 6107586627)) (node (lf 17114718383) (lf 1022431474957811738) (lf 17114718383) (lf 17114718383))) (node (node (lf 14027202705) (lf 117656804573212) (lf 990893083426488346) (lf 14027202705)) (node (lf 31339638579237) (lf 1144034160575987740) (lf 31339638579237) (lf 31339638579237)) (node (lf 12691900403601495359512) (lf 1080981565829988428) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8121147479) (lf 124809335210040) (lf 8121147479) (lf 8121147479))) (node (node (lf 10404369013426366930962) (lf 1144013269854748679) (lf 6789194543922755797030) (lf 10404369013426366930962)) (node (lf 68723570860085) (lf 8486466139891008454702) (lf 68723570860085) (lf 68723570860085)) (node (lf 1585320401457250336) (lf 9371981937213971415130) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3383707) (lf 7231790286609372577804) (lf 3383707) (lf 3383707))) (node (node (lf 88255274414891845003001860) (lf 1080981565829988359) (lf 118753161887804) (lf 88255274414891845003001860)) (node (lf 15638012101) (lf 963869284357554228) (lf 15638012101) (lf 15638012101)) (node (lf 108807751488355205353373736) (lf 1022407284896333838) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3227961) (lf 6493974567954688507918) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 548883) (lf 3260741) (lf 120955809021966) (lf 548883)) (node (lf 783718705347707014) (lf 1035951068658057312) (lf 999917870841004094) (lf 783718705347707014)) (node (lf 12248998395249496195084) (lf 9371981916323250487348) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 614443) (lf 1022413882368851988) (lf 614443) (lf 614443))) (node (node (lf 10403029131) (lf 3391859) (lf 990879889018322966) (lf 10403029131)) (node (lf 34637770711055) (lf 1144013269854748700) (lf 34637770711055) (lf 34637770711055)) (node (lf 16443449493) (lf 1008908577555447866) (lf 16443449493) (lf 16443449493)) (node (lf 16174948529) (lf 1022439171941974048) (lf 16174948529) (lf 16174948529))) (node (node (lf 10182728842672787832836) (lf 138546786828293) (lf 747685503100567584) (lf 10182728842672787832836)) (node (lf 1098977826827436180) (lf 139646433427484) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610379350171) (lf 126451891093580) (lf 122610379350171) (lf 122610379350171)) (node (lf 1040507) (lf 138002668585022) (lf 1040507) (lf 1040507))) (node (node (lf 10478020867438799962132) (lf 131948911968263) (lf 120957419634726) (lf 10478020867438799962132)) (node (lf 13624713411) (lf 9298185929530488422446) (lf 13624713411) (lf 13624713411)) (node (lf 811043) (lf 1144037459111116896) (lf 811043) (lf 811043)) (node (lf 3277077) (lf 7674566187574735667212) (lf 3277077) (lf 3277077)))) (node (node (node (lf 106501) (lf 3162451) (lf 8559982885914686996500) (lf 106501)) (node (lf 11342766245) (lf 1135032459349426276) (lf 11342766245) (lf 11342766245)) (node (lf 16040648847) (lf 1144016568389681206) (lf 16040648847) (lf 16040648847)) (node (lf 9224444023323630321834) (lf 1022408384944848918) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9961448974183116652550) (lf 3441021) (lf 8191183113528157863958) (lf 9961448974183116652550)) (node (lf 62125695688721) (lf 1026922976333217820) (lf 62125695688721) (lf 62125695688721)) (node (lf 52232641470535) (lf 8855419042361449857082) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007219) (lf 1022425978204897318) (lf 2007219) (lf 2007219))) (node (node (lf 1253401) (lf 981880385204600878) (lf 120957016965152) (lf 1253401)) (node (lf 66524279136309) (lf 981880382318624814) (lf 66524279136309) (lf 66524279136309)) (node (lf 69825498701911) (lf 9298167937122211463254) (lf 69825498701911) (lf 69825498701911)) (node (lf 2089087) (lf 1022439174492110918) (lf 2089087) (lf 2089087))) (node (node (lf 122056529363086) (lf 102262634921989) (lf 1044931877553012784) (lf 122056529363086)) (node (lf 98531217821732469624815622) (lf 1008905279020384308) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8707908163813707907236) (lf 9372081023002843512934) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3277089) (lf 7674674273965792755724) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1630343) (lf 3244383) (lf 8560027921910960783380) (lf 1630343)) (node (lf 3959775243) (lf 1144046255204073479) (lf 3959775243) (lf 3959775243)) (node (lf 12396716473473078722576) (lf 1135024762163740726) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8523751535) (lf 1044959918186889238) (lf 8523751535) (lf 8523751535))) (node (node (lf 5435957261) (lf 98959536390151) (lf 990879889286758426) (lf 5435957261)) (node (lf 16174686353) (lf 1008923970718318620) (lf 16174686353) (lf 16174686353)) (node (lf 9076798002144061571270) (lf 1035930176930496570) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566565) (lf 1022439173015715888) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416393365) (lf 963869285229969460) (lf 747687702258040868) (lf 12416393365)) (node (lf 33539064422427) (lf 9297996778346138517550) (lf 33539064422427) (lf 33539064422427)) (node (lf 17114587355) (lf 8855446081551400173658) (lf 17114587355) (lf 17114587355)) (node (lf 2072801) (lf 5903597691702104670220) (lf 2072801) (lf 2072801))) (node (node (lf 2617548835) (lf 8053686277) (lf 1044936275599523896) (lf 2617548835)) (node (lf 5436416069) (lf 963869282075770932) (lf 5436416069) (lf 5436416069)) (node (lf 1908841) (lf 124803965501452) (lf 1908841) (lf 1908841)) (node (lf 3178801) (lf 999920072951316492) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1384581) (lf 3457383) (lf 120956211658772) (lf 1384581)) (node (lf 15906152589) (lf 1035923578652311580) (lf 15906152589) (lf 15906152589)) (node (lf 1794259) (lf 1080989262411497526) (lf 1794259) (lf 1794259)) (node (lf 13577312605488510992464) (lf 138003474497562) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1812111379) (lf 123151744991239) (lf 120956614311962) (lf 1812111379)) (node (lf 31339638464533) (lf 123153356161052) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564384969) (lf 1008926169741606988) (lf 14564384969) (lf 14564384969)) (node (lf 8523800631) (lf 15234220092) (lf 8523800631) (lf 8523800631))) (node (node (lf 12550627467) (lf 5100716039) (lf 8191147093527231856678) (lf 12550627467)) (node (lf 1423205656064114716) (lf 9371909855430677545006) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 15101321433) (lf 1135026961187274842) (lf 15101321433) (lf 15101321433)) (node (lf 3260681) (lf 8559955859918876213260) (lf 3260681) (lf 3260681))) (node (node (lf 15369281699) (lf 1008926172224684122) (lf 936856480001851452) (lf 15369281699)) (node (lf 8560262142083443769540) (lf 8486484157588052852788) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789388457) (lf 124804099702798) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359035) (lf 747675607630135310) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 8560226076996030562318) (lf 1204357)) (node (lf 1035923583015338118) (lf 123153356161029) (lf 990906280519008326) (lf 1035923583015338118)) (node (lf 14027415751) (lf 1135006070466347060) (lf 14027415751) (lf 14027415751)) (node (lf 2056429) (lf 124804502355988) (lf 2056429) (lf 2056429))) (node (node (lf 11476885643) (lf 3539315) (lf 738672806287671318) (lf 11476885643)) (node (lf 91277957943849737030778894) (lf 119852807667740) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 990910679371776148) (lf 102262635069498) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 958547) (lf 124805576097828) (lf 958547) (lf 958547))) (node (node (lf 12147957909) (lf 139646903238684) (lf 792721499374354464) (lf 12147957909)) (node (lf 34638441930791) (lf 810743595539005486) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224371956933029675210) (lf 1144046255204073548) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2089211) (lf 16846127166) (lf 2089211) (lf 2089211))) (node (node (lf 10805797007) (lf 139647037456438) (lf 8191291208715307974694) (lf 10805797007)) (node (lf 1613893) (lf 9298194936729743179822) (lf 1613893) (lf 1613893)) (node (lf 1859747) (lf 9371981942711529554020) (lf 1859747) (lf 1859747)) (node (lf 3211543) (lf 8560009903114404757516) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1155205) (lf 3211609) (lf 6789122476433113088020) (lf 1155205)) (node (lf 11879653541) (lf 1080990363332509798) (lf 11879653541) (lf 11879653541)) (node (lf 1071971074081079438) (lf 125351037075510) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7584194637) (lf 137998776107030) (lf 7584194637) (lf 7584194637))) (node (node (lf 1215997189164187654) (lf 3359103) (lf 999881586957058070) (lf 1215997189164187654)) (node (lf 1369155862660448272) (lf 1135009369000722460) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 103367511432038939215151126) (lf 8412724206189379584058) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023603) (lf 124809335062566) (lf 2023603) (lf 2023603))) (node (node (lf 5972893719) (lf 1080959577006932014) (lf 120957016981536) (lf 5972893719)) (node (lf 66524279119897) (lf 1080959575597170734) (lf 66524279119897) (lf 66524279119897)) (node (lf 123710025195735) (lf 9371972927815693402198) (lf 123710025195735) (lf 123710025195735)) (node (lf 14093884496544902398014) (lf 138003474939984) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 53328528777241) (lf 1144016568860000314) (lf 120958090723376) (lf 53328528777241)) (node (lf 14430052551) (lf 98964100005940) (lf 14430052551) (lf 14430052551)) (node (lf 57731273252903) (lf 1144052852273938552) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227941) (lf 972854491232043020) (lf 3227941) (lf 3227941)))) (node (node (node (lf 335889) (lf 3408225) (lf 792714902304587796) (lf 335889)) (node (lf 1532075) (lf 139646903238776) (lf 1532075) (lf 1532075)) (node (lf 15101206673) (lf 1035947767908483126) (lf 15101206673) (lf 15101206673)) (node (lf 8523735087) (lf 1022413882771505178) (lf 8523735087) (lf 8523735087))) (node (node (lf 9731956877) (lf 9060139036) (lf 990883187821690906) (lf 9731956877)) (node (lf 3959873587) (lf 117655797940252) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061472918) (lf 9298239979323086733370) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072821) (lf 138001057808440) (lf 2072821) (lf 2072821))) (node (node (lf 14564139161) (lf 1026919680013271092) (lf 828752495550857252) (lf 14564139161)) (node (lf 94905178115550791936065562) (lf 1008901980485681198) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 2089183) (lf 8486529214475047567450) (lf 2089183) (lf 2089183)) (node (lf 3195139) (lf 990869992742436876) (lf 3195139) (lf 3195139))) (node (node (lf 12013838499) (lf 139646433067013) (lf 999900278654746680) (lf 12013838499)) (node (lf 7047094345) (lf 1035926877187440692) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243913) (lf 1022435872064864268) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309873) (lf 990873291411587086) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1646737) (lf 3359083) (lf 972858889278570516) (lf 1646737)) (node (lf 129754184630412) (lf 1144009971319816220) (lf 129754184630412) (lf 129754184630412)) (node (lf 14430134467) (lf 1080990361923141686) (lf 14430134467) (lf 14430134467)) (node (lf 13577312604388730732592) (lf 1022408385615937568) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10134659219) (lf 125351036682247) (lf 120956614328346) (lf 10134659219)) (node (lf 93091568007182266614972436) (lf 1080989262411497500) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15101272265) (lf 119854821228620) (lf 15101272265) (lf 15101272265)) (node (lf 17114783975) (lf 114355853721660) (lf 17114783975) (lf 17114783975))) (node (node (lf 981886983751221386) (lf 119855693643830) (lf 7674674288259443916838) (lf 981886983751221386)) (node (lf 69823216705583) (lf 981880384332185646) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709890961569) (lf 8855464099248444571744) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244301) (lf 990874390789013516) (lf 3244301) (lf 3244301))) (node (node (lf 15369412773) (lf 1080983766262743130) (lf 972891874627551292) (lf 15369412773)) (node (lf 5167996939) (lf 9371927873127721943092) (lf 5167996939) (lf 5167996939)) (node (lf 1049465172316979368) (lf 1022435872199081998) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3506491) (lf 792711603769704462) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155655) (lf 3277117) (lf 828740400922951694) (lf 155655)) (node (lf 30239724199971) (lf 1135026961187028997) (lf 999917870841004092) (lf 30239724199971)) (node (lf 1663115) (lf 9371954894725486215220) (lf 1663115) (lf 1663115)) (node (lf 893003) (lf 1022399588717477908) (lf 893003) (lf 893003))) (node (node (lf 1138699) (lf 3285391) (lf 999920073488187412) (lf 1138699)) (node (lf 34637904994347) (lf 981883680853491740) (lf 34637904994347) (lf 34637904994347)) (node (lf 14564352149) (lf 1135039055815114806) (lf 14564352149) (lf 14564352149)) (node (lf 16175177961) (lf 1022424878290599968) (lf 16175177961) (lf 16175177961))) (node (node (lf 12013723795) (lf 131948911755269) (lf 990910675612794906) (lf 12013723795)) (node (lf 101716973625493) (lf 126451891093532) (lf 101716973625493) (lf 101716973625493)) (node (lf 50033349713947) (lf 1080987063388209228) (lf 50033349713947) (lf 50033349713947)) (node (lf 66527500640313) (lf 138003205521468) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 33537051025429) (lf 125351036895237) (lf 972868784883204134) (lf 33537051025429)) (node (lf 1450145) (lf 8855446057362144362542) (lf 1450145) (lf 1450145)) (node (lf 123709622460577) (lf 1035951067651424352) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244303) (lf 990876589812301836) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335435) (lf 3391821) (lf 7674521155976508391444) (lf 1335435)) (node (lf 7046766631) (lf 1035953267547095140) (lf 1044956073788506192) (lf 7046766631)) (node (lf 14966988943) (lf 981886979388424246) (lf 14966988943) (lf 14966988943)) (node (lf 1958091) (lf 1022431474555158548) (lf 1958091) (lf 1958091))) (node (node (lf 9887580933094851559428) (lf 3449251) (lf 990883187553255446) (lf 9887580933094851559428)) (node (lf 1071953480082866342) (lf 8053506076) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1761367) (lf 8486466146488078221370) (lf 1761367) (lf 1761367)) (node (lf 811091) (lf 1044959919126413348) (lf 811091) (lf 811091))) (node (node (lf 84023517546404981246148614) (lf 837765197128482862) (lf 7674674284960909033504) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855654) (lf 8855247898978539700270) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101305051) (lf 8855419057754612645974) (lf 15101305051) (lf 15101305051)) (node (lf 14020088513050675347516) (lf 1022435875822960708) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10403111055) (lf 1008908577555300357) (lf 96761184485424) (lf 10403111055)) (node (lf 13490495683) (lf 1135002771931463726) (lf 13490495683) (lf 13490495683)) (node (lf 107598678076773038304280612) (lf 1144039658134372452) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162395) (lf 792710504258076684) (lf 3162395) (lf 3162395)))) (node (node (node (lf 122887) (lf 3359067) (lf 7969714097152671875092) (lf 122887)) (node (lf 15637881001) (lf 1135033558256893957) (lf 15637881001) (lf 15637881001)) (node (lf 62127843418185) (lf 139646433067062) (lf 62127843418185) (lf 62127843418185)) (node (lf 16980517101) (lf 1022431474689376278) (lf 16980517101) (lf 16980517101))) (node (node (lf 1187857) (lf 3506559) (lf 8191246163922941165590) (lf 1187857)) (node (lf 11879702673) (lf 125351037075484) (lf 11879702673) (lf 11879702673)) (node (lf 135804653084887) (lf 9371954898024021098554) (lf 135804653084887) (lf 135804653084887)) (node (lf 1859763) (lf 138000520937520) (lf 1859763) (lf 1859763))) (node (node (lf 5972959257) (lf 1135002772535476270) (lf 7969930276531855818784) (lf 5972959257)) (node (lf 12416622761) (lf 7896044228741662457902) (lf 12416622761) (lf 12416622761)) (node (lf 17114603743) (lf 9298239994716249522262) (lf 17114603743) (lf 17114603743)) (node (lf 1148555360443678942) (lf 1022439175700070488) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1297089471455658000) (lf 123154362794060) (lf 990910677089189936) (lf 1297089471455658000)) (node (lf 15503909063) (lf 8043618184630142189620) (lf 15503909063) (lf 15503909063)) (node (lf 135805324288167) (lf 1022405085738827788) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227943) (lf 120955674804236) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79791760605869320014184452) (lf 3391845) (lf 828743699457835028) (lf 79791760605869320014184452)) (node (lf 12550758563) (lf 95661135872028) (lf 12550758563) (lf 12550758563)) (node (lf 1728595) (lf 1026943867054456886) (lf 1728595) (lf 1728595)) (node (lf 1958119) (lf 124804905025562) (lf 1958119) (lf 1958119))) (node (node (lf 11879456909) (lf 8926101532) (lf 990888685379911706) (lf 11879456909)) (node (lf 12550824083) (lf 1080983764853276700) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769417) (lf 981902372551442508) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023543) (lf 1022431476971077688) (lf 2023543) (lf 2023543))) (node (node (lf 50031738707987) (lf 1135006071070359604) (lf 999889283538468900) (lf 50031738707987)) (node (lf 1126002723126591642) (lf 1144009971320061998) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332287299617) (lf 8855473103149164445786) (lf 53332287299617) (lf 53332287299617)) (node (lf 3416479) (lf 6789068428839538032652) (lf 3416479) (lf 3416479))) (node (node (lf 55528894308389) (lf 1035945570965700694) (lf 999920075904106552) (lf 55528894308389)) (node (lf 15638012103) (lf 8265105214304626065460) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642313) (lf 1022399588314824718) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522871) (lf 990876589946519566) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 286731) (lf 3178821) (lf 882783596854099982) (lf 286731)) (node (lf 88859811120682653817520134) (lf 1026943867054456839) (lf 120959567183934) (lf 88859811120682653817520134)) (node (lf 42336231399437) (lf 9371972909123995729972) (lf 42336231399437) (lf 42336231399437)) (node (lf 909355) (lf 738671709393289236) (lf 909355) (lf 909355))) (node (node (lf 1812062219) (lf 3457393) (lf 720658407778156566) (lf 1812062219)) (node (lf 34637904994319) (lf 1080962874132037660) (lf 34637904994319) (lf 34637904994319)) (node (lf 14832836757) (lf 1144052852273938486) (lf 14832836757) (lf 14832836757)) (node (lf 16175145169) (lf 1022435873407041568) (lf 16175145169) (lf 16175145169))) (node (node (lf 7748434236364146507923) (lf 8926461980) (lf 7231862355198526914592) (lf 7748434236364146507923)) (node (lf 1098979476296319140) (lf 1135039055815114780) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12765696388194831515674) (lf 125352379449420) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 13872496543862660726840) (lf 127558583386172) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 33537319477261) (lf 126452763508790) (lf 891803990382592038) (lf 33537319477261)) (node (lf 5570601027) (lf 8486529190285791756334) (lf 5570601027) (lf 5570601027)) (node (lf 827491) (lf 9298240000213807661152) (lf 827491) (lf 827491)) (node (lf 3178773) (lf 720652910220017676) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597603) (lf 3244369) (lf 693635710502256660) (lf 1597603)) (node (lf 3825606697) (lf 125352379449349) (lf 3825606697) (lf 3825606697)) (node (lf 14966939791) (lf 1080966172666970166) (lf 14966939791) (lf 14966939791)) (node (lf 2056395) (lf 1022401787874983958) (lf 2056395) (lf 2056395))) (node (node (lf 9731940491) (lf 3375485) (lf 828744798835245078) (lf 9731940491)) (node (lf 1071952929991475342) (lf 963872580610506780) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 52232775721031) (lf 9371909862027747311674) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023669) (lf 124805710331942) (lf 2023669) (lf 2023669))) (node (node (lf 14429659287) (lf 963865983540641797) (lf 882793492458733600) (lf 14429659287)) (node (lf 1515577) (lf 837765192095285294) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 8412724221582542372950) (lf 1826911) (lf 1826911)) (node (lf 16980549853) (lf 1022431477910601798) (lf 16980549853) (lf 16980549853))) (node (node (lf 87971266216078) (lf 1035930175722176519) (lf 972874282441343024) (lf 87971266216078)) (node (lf 1630279) (lf 98961147215924) (lf 1630279) (lf 1630279)) (node (lf 128108474179749) (lf 9372026979807314968678) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178785) (lf 828739301277106188) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1171591) (lf 3490139) (lf 6789140490831622602772) (lf 1171591)) (node (lf 3959808043) (lf 131950456012912) (lf 3959808043) (lf 3959808043)) (node (lf 62128917192721) (lf 1035945568885194806) (lf 62128917192721) (lf 62128917192721)) (node (lf 2072813) (lf 138003474464790) (lf 2072813) (lf 2072813))) (node (node (lf 5435957263) (lf 95666571690012) (lf 8560289131788860375062) (lf 5435957263)) (node (lf 1974449) (lf 138546787221532) (lf 1974449) (lf 1974449)) (node (lf 118211661586583) (lf 9298185936127558189114) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389599349) (lf 1022435874480783408) (lf 8389599349) (lf 8389599349))) (node (node (lf 12416393367) (lf 1144009971924451374) (lf 8560262115688654241824) (lf 12416393367)) (node (lf 34638710399019) (lf 8486340039101441851438) (lf 34638710399019) (lf 34638710399019)) (node (lf 14967070935) (lf 9372081014206750490710) (lf 14967070935) (lf 14967070935)) (node (lf 2089185) (lf 138003609256030) (lf 2089185) (lf 2089185))) (node (node (lf 1319057) (lf 126450682920967) (lf 972878680487854136) (lf 1319057)) (node (lf 5436416071) (lf 837768494790950964) (lf 5436416071) (lf 5436416071)) (node (lf 9076870068535266394278) (lf 1022418279878557708) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440943) (lf 990906276626694156) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1646727) (lf 3359079) (lf 81368021696532) (lf 1646727)) (node (lf 11879620749) (lf 981880382318559260) (lf 11879620749) (lf 11879620749)) (node (lf 6107586579) (lf 1135030259721961526) (lf 6107586579) (lf 6107586579)) (node (lf 1958063) (lf 1130517866014703642) (lf 1958063) (lf 1958063))) (node (node (lf 7674638256168252850316) (lf 119852807454725) (lf 8191183115727181119514) (lf 7674638256168252850316)) (node (lf 33538930286629) (lf 1026943867054456860) (lf 33538930286629) (lf 33538930286629)) (node (lf 103972048137830297584074776) (lf 117655797940300) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121147447) (lf 138003474743352) (lf 8121147447) (lf 8121147447))) (node (node (lf 10404369013426366930954) (lf 1144013270459334708) (lf 792724797909237798) (lf 10404369013426366930954)) (node (lf 68723570860061) (lf 8855401021365870575662) (lf 68723570860061) (lf 68723570860061)) (node (lf 1585320401054597152) (lf 1080983765390327898) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178761) (lf 7674512144379207122956) (lf 3178761) (lf 3178761))) (node (node (lf 10773348927599102173188) (lf 117656670634070) (lf 14764458044) (lf 10773348927599102173188)) (node (lf 14564335817) (lf 9298122882434240004148) (lf 14564335817) (lf 14564335817)) (node (lf 132506789404901) (lf 1022408384407977998) (lf 132506789404901) (lf 132506789404901)) (node (lf 3277113) (lf 7674566188674247294990) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 548899) (lf 3342661) (lf 999877188910563342) (lf 548899)) (node (lf 8486285992611741450374) (lf 1080987063388209157) (lf 1044953867785797694) (lf 8486285992611741450374)) (node (lf 12249124497688531386380) (lf 1080962874669400116) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 109412288176133264657432618) (lf 828743701940862996) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476770955) (lf 3424627) (lf 8191075027137100775446) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 102258474139676) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16443482309) (lf 1026922976333365306) (lf 16443482309) (lf 16443482309)) (node (lf 8892402629997261095088) (lf 1044959918857977888) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10182836929063844724740) (lf 138546786828295) (lf 7674593220167616217120) (lf 10182836929063844724740)) (node (lf 1098979476296204436) (lf 1144052852273938460) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 121510733439131) (lf 1135033558256894028) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007707) (lf 124809065988158) (lf 1007707) (lf 1007707))) (node (node (lf 10478020867438799962124) (lf 8926462006) (lf 999890383050096678) (lf 10478020867438799962124)) (node (lf 13624729795) (lf 9371972905825460846638) (lf 13624729795) (lf 13624729795)) (node (lf 1876195) (lf 9372081019704308629600) (lf 1876195) (lf 1876195)) (node (lf 3293461) (lf 7969714092754625363980) (lf 3293461) (lf 3293461)))) (node (node (node (lf 172037) (lf 3424599) (lf 6051252713483388846100) (lf 172037)) (node (lf 11879653543) (lf 1144039658604183652) (lf 11879653543) (lf 11879653543)) (node (lf 16040845455) (lf 117653516156982) (lf 16040845455) (lf 16040845455)) (node (lf 1941613) (lf 1022413882503069718) (lf 1941613) (lf 1941613))) (node (node (lf 1215980696489771014) (lf 3473789) (lf 82467533324310) (lf 1215980696489771014)) (node (lf 1369121227842846736) (lf 1035930175722176540) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 47834326425623) (lf 981886981401952314) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056439) (lf 1022431475763118118) (lf 2056439) (lf 2056439))) (node (node (lf 1677910037) (lf 981880385338818606) (lf 999887084515196960) (lf 1677910037)) (node (lf 66524279136297) (lf 1008901980485500974) (lf 66524279136297) (lf 66524279136297)) (node (lf 69825364451415) (lf 9371954913417183887446) (lf 69825364451415) (lf 69825364451415)) (node (lf 69826438225983) (lf 1044959921408114758) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 122056529330318) (lf 102263507845178) (lf 882802288551772208) (lf 122056529330318)) (node (lf 12027736550504451858438) (lf 1026919677798301748) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 9003056068993060733092) (lf 1135039055815180400) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326241) (lf 990893082486964236) (lf 3326241) (lf 3326241)))) (node (node (node (lf 139271) (lf 3277151) (lf 747678906030800916) (lf 139271)) (node (lf 10994520702000933650442) (lf 138546787581957) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15101206729) (lf 1144031961552699446) (lf 15101206729) (lf 15101206729)) (node (lf 7584210991) (lf 1022405086678351898) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288604689) (lf 98965106622492) (lf 8560009910810986151962) (lf 3288604689)) (node (lf 1466419) (lf 1026938369496236060) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 9298194943326812946490) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389566517) (lf 1130525564072607792) (lf 8389566517) (lf 8389566517))) (node (node (lf 14563877013) (lf 1008905279020367877) (lf 6789194542823244169252) (lf 14563877013)) (node (lf 94905178124558541550665770) (lf 9371783754641110941742) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17114587351) (lf 1008926171352268890) (lf 17114587351) (lf 17114587351)) (node (lf 1974497) (lf 6124958620587021942796) (lf 1974497) (lf 1974497))) (node (node (lf 2886000675) (lf 8926462028) (lf 936849882932035640) (lf 2886000675)) (node (lf 5973286981) (lf 981883680853688372) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243941) (lf 1022424876948422668) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211569) (lf 1044956069225103372) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1646725) (lf 3539303) (lf 999880487445430292) (lf 1646725)) (node (lf 96768433094796) (lf 1080959575597105180) (lf 96768433094796) (lf 96768433094796)) (node (lf 1728707) (lf 125352379449398) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510992432) (lf 1130525562596212762) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812127763) (lf 123154362794012) (lf 999883785980313626) (lf 1812127763)) (node (lf 33538661720085) (lf 1135030259721961500) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564384921) (lf 1026940568519524428) (lf 14564384921) (lf 14564384921)) (node (lf 7986798679) (lf 16844832828) (lf 7986798679) (lf 7986798679))) (node (node (lf 14698111115) (lf 117653515976709) (lf 8560081975002093977638) (lf 14698111115)) (node (lf 1423205656064065564) (lf 8265123225404600696878) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 123710025179297) (lf 1144034160576233562) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293449) (lf 5903633720499123699724) (lf 3293449) (lf 3293449))) (node (node (lf 12148088997) (lf 1008926172358901850) (lf 972885277557686332) (lf 12148088997)) (node (lf 1663051) (lf 8855419039062914973748) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461640) (lf 1022424877082640398) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3391803) (lf 7305658328797149446158) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 990910674807488526) (lf 1138823)) (node (lf 1384489) (lf 123154228772960) (lf 999920076843630662) (lf 1384489)) (node (lf 14027415695) (lf 1144013269855305780) (lf 14027415695) (lf 14027415695)) (node (lf 1941707) (lf 124804502372372) (lf 1941707) (lf 1941707))) (node (node (lf 13624369291) (lf 3252619) (lf 8191093041535610290198) (lf 13624369291)) (node (lf 97318524510375) (lf 123151745204252) (lf 97318524510375) (lf 97318524510375)) (node (lf 1098999269854691476) (lf 1135009369000869946) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 958515) (lf 124805576114212) (lf 958515) (lf 958515))) (node (node (lf 810731505810817156) (lf 139646432673799) (lf 7674638256163890004000) (lf 810731505810817156)) (node (lf 34638441930775) (lf 7896017207143898185774) (lf 34638441930775) (lf 34638441930775)) (node (lf 9224371956933029675162) (lf 138546787582028) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056411) (lf 138003608223806) (lf 2056411) (lf 2056411))) (node (node (lf 14966595739) (lf 102259682131973) (lf 8560226090190170095654) (lf 14966595739)) (node (lf 55530505150531) (lf 9371981913024715604014) (lf 55530505150531) (lf 55530505150531)) (node (lf 1876069) (lf 1080989262948466788) (lf 1876069) (lf 1876069)) (node (lf 3227927) (lf 7231862344203410636812) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1220741) (lf 3227993) (lf 720657308266528788) (lf 1220741)) (node (lf 12416524453) (lf 1080990363466727526) (lf 12416524453) (lf 12416524453)) (node (lf 1071978771065159822) (lf 126450682921014) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 8389501029) (lf 124804636590102) (lf 8389501029) (lf 8389501029))) (node (node (lf 1187983) (lf 3383707) (lf 936831191234363414) (lf 1187983)) (node (lf 1450159) (lf 1144016568389681180) (lf 1450159) (lf 1450159)) (node (lf 103367511432038939215052822) (lf 8486511182484352008250) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056419) (lf 138003474595878) (lf 2056419) (lf 2056419))) (node (node (lf 2214797333) (lf 1080959575597105159) (lf 1044923081460006944) (lf 2214797333)) (node (lf 11511025036863824265240) (lf 95665565122606) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101321435) (lf 8855473100950141190230) (lf 15101321435) (lf 15101321435)) (node (lf 14093884496544365527102) (lf 1022439175163199568) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 53328528777233) (lf 117656670355532) (lf 999895880608235568) (lf 53328528777233)) (node (lf 127008023060679) (lf 1135006070465806388) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563847118798918) (lf 1022395190134030348) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260709) (lf 120955674787852) (lf 3260709) (lf 3260709)))) (node (node (node (lf 598033) (lf 3440993) (lf 792714902438805524) (lf 598033)) (node (lf 1400971) (lf 139646433427463) (lf 1400971) (lf 1400971)) (node (lf 16174948497) (lf 1080983764853276726) (lf 16174948497) (lf 16174948497)) (node (lf 16175194343) (lf 1022418280818081818) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805715087) (lf 102258473926661) (lf 8191102050933888303130) (lf 10805715087)) (node (lf 12550840499) (lf 1135024762163740700) (lf 12550840499) (lf 12550840499)) (node (lf 9076798001593970114710) (lf 9372026955618059157562) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549813) (lf 124806918291512) (lf 16980549813) (lf 16980549813))) (node (node (lf 7969822190145161576596) (lf 1035926877187244037) (lf 7674674287159932289060) (lf 7969822190145161576596)) (node (lf 94905178124557991190806554) (lf 1035923578652557358) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1843297) (lf 8855464095949909688410) (lf 1843297) (lf 1843297)) (node (lf 3227907) (lf 5682263784414951669772) (lf 3227907) (lf 3227907))) (node (node (lf 11476983971) (lf 139646433067015) (lf 7674728341350577111096) (lf 11476983971)) (node (lf 7047159881) (lf 1080962874132234292) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642341) (lf 124809334849548) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424565) (lf 8191029986742780477454) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1384601) (lf 3391851) (lf 120956211675156) (lf 1384601)) (node (lf 129753781928076) (lf 98959670804508) (lf 129753781928076) (lf 129753781928076)) (node (lf 14430134419) (lf 126451891093558) (lf 14430134419) (lf 14430134419)) (node (lf 16175194345) (lf 1022413883174158368) (lf 16175194345) (lf 16175194345))) (node (node (lf 10403094675) (lf 125353386082332) (lf 1044919782925123610) (lf 10403094675)) (node (lf 93091568025196665124454420) (lf 125352379449372) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15101272217) (lf 1135026961187029068) (lf 15101272217) (lf 15101272217)) (node (lf 17114783959) (lf 124808529051708) (lf 17114783959) (lf 17114783959))) (node (node (lf 18143888236565) (lf 123151745204229) (lf 990893084231794726) (lf 18143888236565)) (node (lf 69823216672815) (lf 9298140893534214635566) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101305041) (lf 1026943868396666976) (lf 15101305041) (lf 15101305041)) (node (lf 3260685) (lf 8191029985643268849676) (lf 3260685) (lf 3260685))) (node (node (lf 8412526037914533249156) (lf 1080983766396960858) (lf 120960238354492) (lf 8412526037914533249156)) (node (lf 6107521091) (lf 8486511179185817124916) (lf 6107521091) (lf 6107521091)) (node (lf 1080992019110232232) (lf 124809334865934) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3522875) (lf 792711603903922190) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p37834 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bcc97752758e32059493a52c1901a1ffa45ec2bf054d21d644888748e771c641bd92c08d4b22f43fa87150e761a941ab532b947e22ba994c4690a621422993c8b310b94c9637886590e714c8e2028634a5c31c9497053218cde18d291ac3ed01090d9e390923106ce48d417282e725d11e9e45587a6a63f1ed498ec77500cd48c6390863304ce09a491847ed913e1fb298dc8c10e714c6642187f190b21fc225ec46909794c5e2e485fca62b1954423476d8eda1ce297fc6550e71220e4418616a5cf192420292fea587198c15348498e421b2417282e725ce14923b3c76711611db638b88bd11821db43b388af10924b0c303872aa5a71c5c1fd864325a54c4e390826306c94c46062843e908f1c5c392884725c14c3e35a86c9093d4ad6270849e908f211c39c876d0d324ad2986c8bf108d4b8638b850d0a161834970473f8e2a1cfa0bdc72104d205ec1b3528f8cc24a3a430c6f50e791c9638988bd11821db43b388af10921c923b4c76910c14a8e03392a306891c96286850b0c0e1a74392530b8caa1bd439c53098412465a983c7350eb14c1619782b1071111e623b847900610da63908368a6071c843a344dd8e4205e496e44d789ba1aec26b53018cba1c5437a837f0e754bfe3308634a5fb101c2018030a5f71c5439287d325f31c5437886590e754bde12285fc8b8716442e152f58b32199c1e387010ba54bce11d82350b654bc62cc859d042d4bbe9258738a5db1db443e8616909f1da442752eb91662122974c40b25cf1024018523fa47e2122972c64f04f14b8e43988c2a5c31a8c39c52df8b36167401852dd88f6153c29252db916e20a64488828a5b319dc45888b311154b5e9218888a5ab22fc44452d391821d9c42488bd0eda22bc392869d0a114b4632a92cf8e2a1cea966c5970db6192c2d952cb83c20872964c0c504c60aaa963c5970c9a4a3a3e9d2af11791dae3b587d28f9f1f3c439c8a710e521fe43f8616a58b185c426889111054b0e38b85090d3a1ca2960c2dd06ad4afe12782dd06bd4af631d92bb8e261c9295cc47b0a391ce638a8738a56f111433a52b5915e1c92959c509082e211c45f8824a563211c957c8bf115d1f4644887d0a55b1c54127837d053a1d04955c7d111222312954c2150cd20862953c053042a19a493c52a58686019c951c7ef0eeb221c3ba4317808208d40ec81fe861b0c3435a8316a54304fc07a8113038a4a7e3c888ad0f6105be23d851e82db05bc006816ca53b03440e0529b82060404365529985be0d828a7c6bd0d921352260c4c1098e1b2a8a3d299229e0f748a3529987be0f6c8a55297807e055404252858b920f9c942529586220c3437182410bf94a4e3728310a523165c2cd83aca28708dc11a8278a28345048a183d5229545061ee83d922814a3e390825d0c694a160299284a51b014c11c8084a51703fc08f5289845e0cfa943c0ff02aa047a942c219005e0f22941c68f08c94a0602a83e7010949fe07f8307023d49f61f8868f0bfd1eee45687baa4f308d493c527b8702469a93cc05303b2086293bc053046e086a000c011000a000403383b10ede206645588188e5b1db4457872ca4eb0d74355850ea4e70fc4042526ba4d61cb4457876d0fea224c1ab86130d5949ae30286090d5a0d5c44b88a70ff1498e0bc9236a4b311d4293871f0a7e498a919c66f0885344e0b98177006128fe45f87f4947b344c6b3855f1b5e28fc51e923d02c205cc0bb817919a610142a992330a6a34fc92c8b9906fa19741278c7d24bf1c5416e86f506be497439d5259818a19bc21f844307c60f04018826105560b1c2325233960a48f40bc8cd3080a48cc0b0852924b148ce2a9871f2466497a92ccdad06de496292fd26b2431493e9338568a47f1d9c460523d8e3e154c23a925ea4771c7c2a98520a45f48bc2925239878200c28f4d1e91f7210448f54d139a2636aa91bc7212471344e5828d1302ca334c39081611b5e14cc38a86e9247621243b388c1246e1ce432e924f173148ee6d786e9160a344c0b28cd30a6648f46d686cf247548f65828d1302ca48f46694d139b5e14cc38a8dab0dd248fc46087671092344a91fc7150e7248fc3288b99057e0964938c0c505551fde38a87f70ffa1d9c3b488c1109e1ce4306850ca4b349ac92c526f8c9e09f2936c71506fa1974127873f24ba0d6a91ed23d249949ae1bd8c7ca4d30b7c18a45b18b2e16c2689c50d07f6344a933d24310b5499638f847b0a9a498e202851ca4c31c7c23d854d24bf101429252598e2a49643b688af0e521a6434f873d06b24976460925b91661fda92cc7150fea22f41ac86a50e79495e16d8356a4ab0dbc582525387da17fa928c715108e21243b68767115e230439286030e7148ee390871524a222f43b688af0e4a181c91d52518e421c5439c92370c1a19742868b9902c2493e1318368a49b1c8412e8360a47b48f4689524b8c2e230443fc8b310fd492636786430e4d491e16e835ca48b0b9410c5243917e22f2920c6dd0e6548fe32e87390dd236aa91ec71b1b5e14cc1fd8717246e23043b38849247714340b0923984ba0d9291bcc7d0dea0b9451f873d0e720dfc3288b9904c6031415782ab046e086291ac5230d920d9a919c52f0a6a147423d8d3ea463148c917c481090600c22fcc5290a3917de2fb80830bf1) (ReplayFast.packedGroup 6 0x1b6c2d8539f858e0b0c042539d87f6221a9cdc64325754dde1279376a72f1b3c9c7c64326524dee95892baa6ef0dbc3939365a6560d6a9a8c4c50a014ca623492ef87f6142296ac2450bf54afe16682cb01094ae63b887dd05794ace32192faa55f138c38452ad849e0d7a950c2450bfd10ee313843aa4ff0e4c1e4527590fe21c2935c75b0ec9497e38a9350a4af01349cb40b5819a02d2923c71525dd48be38b92b2917f1c4c93548b387f649d2456c17f254122ae38f922e914f197495648a586f6497a44fc591271d1fd60c687f4913b1c6492b489b80924d92419c59110652266324937a912719249bb48918e2a4aba447c03925a9221e38b9328910b00e495c488386f24afa430c71510c121be0aa927e86b71c641ad45a58b1e1692089c037022516fe2c885be83d700e40f541ed807207b20f4c03903d10e8601d83a0874700ec1d140ab806a02aa053c035014d02a601a80a8815b00d405641278092049a092c049024904ae024812a8253012409441238092048a08bc037022d02e602380b8817b011c05e40bb808e02ea106c04b0419083e025820e8417012c1054119806e04621d2c03b074907be01c81ee822b00dc08a48678e32491a1d9c04d07650ed602683b4876301341d843b7809a0eda39ec7150e7917062c885c08f5722cc3d548279166209a431c8b310cd1de645f8778903f22fc4374761910e1d8240ac88710291efe44387be8eff221c3bf47db910e1f6a3c4c8870f112076443881e8ebf227c3af4813913e204a3e3c89f0f8d1e7e44f879e8f27227c3c9480d913e20723f3c80d0fcd20e643188389057218c41547ad90c61eb2440c891110521a6448888e90b3229c45247df914e1f7a40bc8a710d1202e4058816908b202c42248239016208a12bc85904ad21ee42c887a9013216440447dd90b21f723e4c8590f911f0642c87c08ebb22b43ae4811915a2042401c8ad10051ea645687a888e322ac238475b91561d6a429c8ab10a51f1645587c48d5b2274356483591361ab23e5c8990d591de644986ac8c2f221430b47779102185a238c83508e1095e3e5825680cf1de403347718eee019a3b7c77100cd1d963b7806680331d9400c47618ec200623b1c76300311d7e3af80188ebb1d7400c47ff8ffe2034464874086af1c641ab435f8e320d7a1acc71906b10d7638c835c8e571c4c39552498e2649223a0c7150e81143638b850c8a231c5c28845098e2e1422285c7170a15143e38b850e8b4f163c2d345a98b1e16a29c0c59b2701129638f84a4a733096499b53338aa24cca965c05325954a9e11a92a6a553014c95452418e364902979c59725e54b9612e92e4a59319bc96452dd8e3e4b720b7c71f02dd4a663909298a50f00fc943528584764a12945c03f251549f6123927c842b014c10a421780a6085a10cc05304310876029821c879301541e447478e3a1d1a10dc0530435491602992448a431c7c290451f8e3e147a292c71f0a49147638f851c8a471c7c29145f98e3e17e2058c03d0161078e2ce81e28737166c1cd411f807e047a2e9c5990ba504ce02881328b67165c2d945b78b2e16da2e8c5990ba1173e2cc85ce8b9b16642e641ff808207fa1d6c04307590d86390836086c71c841b143658e420d922dac5970b6916e62cb85b88e671c6c399538d8e264e329c5c71327154bc602992f0a523010c948475b8eb600629cbc3cf26e10e661e4859b07321b2a9cac62d04d2099c365847f88fa11fc01853938c5a18ac05092dea72345bc8d0832121554e3e32c85c0a71b1c5c38c8cb8a7171c5c38a8d78a713197432c8b9ca70f11cc25053859f8e41fc0c5913ca707101c06080a0a7030f941f5839aa6ff05fc0c58f868e5b1c4c396537da4862192993c5910cb61be49be48b18ade4c9c458537d841217029bdc2cf05011a9638986a4a6f31b5431f87278e261c9a9bbc2cf04ba09ea394c7130e51495e1279256a55f11a429b850a8d4b1c9c95786a4a1a314dc39c4f838fea3e3c0c290d08feb05fc0c58f828e5b1cb43fa44c389861b2a9bac719049e0de41ab486b84423b023c1c89110d502de02388ab0f0602da9b9c047016d20ce32c85be906311540e48831110e1ed23b9c89f0ee6019a3dbc8330386202c3db537188aa4cf699e8066a687019c9a181e8a6df21a445388b4a6db20ec3cdc8ab0f35225645988950d594d4e0e193530f3d4dae41e8791915a1e429b4c7b3039502d615d80b526cf1f7442c878aa6cb03cc09253639b2e356429b8d3488c7118c042536186fe2d529a4cc332692323a9afc2db05ba2efa9aec8c30fc7229c3f1535b8db2225e45388970d5920fe44f883ea6b31ebc9abc8ab0f054d5641f9353913e1eca9a8c6f10cb210fc21e852f075e1d0497185bea69f21d43fd534d86f2323a3bdc8ad0ef54d2e1bd934986fa2d029a3c0eb010939960b28e64a68b14cc69253438f761dc29a0d25b0fc14cfe278877580ce1dd4420533d8ee6227c417533b8f0e1ef644f87bc947328dc51c8084a673038c04242d582ba0212169c2d505a6021299bc2c1266b198c15552b9845207a2252c4052571127624e86b309494cce38f866b080a1d1c35d851ca6630e641c9849aa65f1ffc4068850a65b1c641bd8860a5ab094c0f44837914e20da2fcc4750bf121f630b867525aa21f2977c6550a6e)) (q (ReplayFast.packedGroup 6 0x16ca252c52f0a6a14cc5368a6f0a521292abbc52908260fec53755758caa18f4ab9c4490ce955c6aa68a7aaadf17541588676aadb1b443698a7303fa2992ab5c75314ed55a632a86e9259e1ce429a853314da29bc20284dd14d20dec53352d78caa1ba42ef92d7259d559e0fe956584f209fc16680b0aac71d3c53e5551aaa218ecaaf836f25761b3c5a955618d7a0c3aaafc63b0e555506aa088c4aabb14f426a55518c764aec9f99550aab716bc250555983fa193413c554f8c76553caa192bb0d9e55449f98b52aaaf218c44554ada95a230aaaac5df0b4e552c38555538bbe1692aa8c6cf0dae2ca2aa7c63b257655363678a78aa97218c45154678f06519aaa4d243259d551e24c830caa8b0a0413e81f304be00c2aa1c36f0e5555064348676aa7f14cc0b08846aa7b1bd4533553ba4861ce2a9cc6d706da1c9a933d2670e7150d63269434a89f1c84a2752d7a5ae19d2a9bca3d1b0954d6993820910ee1f9c196553388ca038c2215531852a082aa97c133020f042408386ca8f1b0ec4411878c901b033c054877d101a0ec2a96d5230ec91ede079811688a303643db8450aa570b941338368aa070f341c681152a060e82a94c64d0b65549e0a782390695549619285bd041d548e3cd8122aa4300d406a8764aa3f171426483c8aa3b034401a804901e61dbc344c7912a351a061f884650d121a0431a551b83160452a8cc0f502fe0452a8bc3f30bfa545c2dc41e783ce0e8aa8bc5ff0c8a17f2a8ac8230f49544e1c683a0aa2301e405844418222128221dc43b0881431e0268049218d543e33287468f030e844058780aa1b17fca85c07f0a0154260768464aa0f01e428055058246004c105550390161e62a80c15b0a0153fe3cd889aa5b318ec96c54fd87a61dca14dc3dd0ce60a5c14d824d04a2033c93554fb8c3e18cc13c54f9868e0e22a7bc64f29eb1b7c39954f3828603cc2598126a9e304dc079811529df53a49b954ed8b0a11923e5c8750f9553ae171834aa9d31e4c3c354e782161b2aa72c0f30229538e08a94811135538622e8500a9bf07740ff54dd860a047a185c24100564a6c18594db8b5a07faa6cc2350429535e2d78600a9ab044ca69c00d014d53462e285fca99f07540f554cd81ea061408a48578f12215aa65c0950161532619081d5041d531e0899481024953161718030a987022405c54c18d421aa4a5fd2cf297b49741ab54bb812e52e607480b0a96f10142a98524a96b11fca4b84d5247304c491c54b3847a07fa96cd2d9257551fe97e947ea96304e4a4d80f70f0e1e7c09254af8b7617f291ac043246952b642c870aa7ef14dc9fb54ab8a662da225dc6ed09c614c425d5207a40e47f42b29132a9531b9423c84a0a94f14d429b8d50a94b180c96754a38e2e1c546bb54a18ef22282a4fc6fb05ba22faa4ec0cd0196447aa4dc08f26e53fb606c80cf1fd952661ed8f428bdb21ec2f651c3a242471c2b391c2a92f11fc26c52e38de24be49718832a92b043c018527f87c249faa49c25b0c69524642c88c2a91f07540f453459a7a4d14697548d8daa4beaa45c73f2913499c2b65487840e49aaa42c6b506d1520e3e9872aa9031e443ce547f8cce18d212bc2570ec551f632e8740a8f71b3c394547987f61062a3ad31d28e951de374873ca8eb21042765473a72a0d82a38c6430e5551be351860d0a1151b646388b90e7e1cf43018699257551ae3749448a8d31b94365546783ca169aa32c6670e020f1c2e6546387e61802a30c2d9112d517e1b6889ca8bb20243b1545b8dd6225aa2cc60906b9515e12c827ca8ab0964155545384b218d2a28c1fd0629513e16f93952531513691f850ca8974bf431a53ab8dc64eaaa24d2bb0fa61cf2a23c7010d954fb633393eca88b184428454438c86341aa20c66b0e8d50fe3ed82b8a87b024c018543b8cda1d1aa1cc65d17314f2636b93c8a86f1bd43778db8a5c31bec3778d44a4a34944970543583fa16caa19d2e3264d50c62c886f9112d50be16f8362a85b09a41b2542b8baa173aa14c4710ec9509e1319298a84b0dc436b8728a8471de445754218d4e220298fd31f0381507e3b98786a83b0b5c1b044bf875e12faa0dc6cf273550662ca875aa82f18cc13e5415a82a30641b58cdca82b0dc41b78bcca82708e410d54118baa16caa07c2092305503603e83aca81710142fc5409893e127437083aca80f11cc24f5405a5621432a01c07908c950060fe864d0b714ffe16d835ca7fb0b7c36553fb87ba08cc99ed33d08a54fe642788c70e794fde37486cf27d14fd631f86d525754fce12e9298a7e3099c1348478a7df07cc13c53ed878e10e29f5d3e70ad54fa692885090c0e18349ef53e790ba216c3b3924327cb4aec3018738a7c7009c17453e1909e142a9efc73927bb23049edc76725754f6623a849aa7af1f4c39353d58cd217329e9c23b0c014f46239849aa79f08ec10a53cd918e4c929e5d2eb0a114f261b88726a78f0e844058066a78b1c249e1c81f11414f0613182ae906b213c41a53a18c964e829dfc76711454ef60ae8500a7771b442ec870aa773091c2ff53b790b2212a9dac2ab055a098410c53b38fba1dc29d8c155023d4ebe1318360a7534ea428653ad8ee21f7415d53ab83fa0c3a9d4d2b10e4d1d763ae8784a74f049c9d2c79b0ec94e8e37085b0a743) (q (ReplayFast.packedGroup 6 0x35ec2ef8d849afb17642ed8d7cabf3009405855f7851a02d2afaca8d0bb22a2aaf9c5a31d0d57c609c8124abdf20543d055ed809a012472255eb81ae4ae2af4c0b1004a047aaf3c14f2bcb1ae436284db08421362af1c5970b322c142ec8afcabc3021405792deabbf16642ce8218abbb3cec2b38f44abb7165c2ce824103fd57660b295d78a6211a428544c58b32166c26283c891af0a349d648d391a6235c04248cd919a233c04255d587d20eb2ae9c469286157461908e32ab7700fcadd55cf8b2e1664ae6caff161a175c58355cb8b2e16645478a8d0bae2a2a50dc3e92b91283e2cb8599141e284c2eb8a1aab9303a4232559f8ee6567aae3d3b3056d570e0ae80850486570aae2c317054d570e11f827aab8305dc0b992deab7f188c315804f00aa110aadec23f03fd3cd679a8f4709663942addc0ff2b73025496f55b790a24b041ac5459916e22bc4348a3f28b219d2adac6db0e6556ce32a86e9259d50d63719434ab6314dc2998ca4ab5f328c29a8cb0a62f0f9c98b47758eea13aaad6c7710fe24a22ad5c6190c420aaa420c81d108156a60f082e8ab4f0c5cad2c64d0b61568e07e811ea62f08ec98b55a1880a10fa267c4cf09a61b2aacfc7b30391567611c8218ab3303f40a58132aae355c4147958d852a45baab8d57105163ff40d591b2aae3462c0d58ff2aaa707fc18b82410b9d099e172826706c151a60a9811ea4cf174c9e785cca46316e412085b08d0b055c945451b8da2554a289d2670ad512ee34686850c691296028804f03710c8e46788cd064629dc28984bb14da1d3453e84a50a6e29bc1fec17907fa51a2252c4bb14da1bcc28d8a7b094a55c49188a6eaae3144c532c47514c951a60bc946906d10ff636483fca8d318cc1338269115512ee1918a7709761d5c53846378dea4b3a25dc4bb14fa144c31b847328d222d4457885924864c9453a84a528ca553c53c85d509c21ba438454698a3651a453d553baa762282ab5c701289d51a6252939b14d54f362cc87012729144e289855914d94e562399468a5631bcc918c46927d1151e9eb87388a370c8cab545138a5e0c8c53b84a50aba29f4379855314de11a49f4875314f512ee191874d14ed0c8e2a384bb14de1aec364832314fa233446794410a26146c9188368897712ec29785470d760c8ca208a7c8a7f4ac428744bb8a7e12ec53c53038cd6157498144bb864629f4ab88a710a8e1aec36484670d660c8c53e84a5119a233c390863b257622bc986850b02c219ac25d8a6d272a0da225dc4a50c764aec45a88372b3a566425d4547a79a29ec53c863b2b1a29b41918a7d094a151c37e8a750bb656743a78a70ab3b1bb4271959ba57655de9df87088a8f0c8c53e957714de19ac9e68a7b14f2563453686ed0c7611a4252854714e2138c95d88b5106e216425d87092b330ebc2ea85db0b9a29d22a3c66b0a8e4c0aac6c32314fa155cac6558f8b7e1c241d784e109a956361918a7d0dfe5102abbd57714c94f3619193ccaaef0c8c2a88a7caae31d2c53d4a65880a2992ab1c3af088a10e2539c81f115d212645b88690ce914fe191956287fb1494205884886470ff4538832314de14fc2028a730d922992539c4050a7e299446688cf0902120c0bc836904ce09a40184a6582f21492191c3fd14e21d5453d863b094a4aec45b88b5115e21d49218a6508ce29cc1918a7494e71c8432a83fd14e21d5453d88af248643445368a650d76233c4668a730d924e5423388b70a864c34434863b28ca175433a844527da0fdc287816106d10c8e37892f92aee0c8a532c3fd14e219543aa8a7b115e490c8688a6d0a8622d442c863b0e2a1294279954f14ea16443788a6b07f6299c976824b2532299453c85db066a1c2aaa7c3c72a7b1c0426a50d18de643429b4c77326d14f7e326827c94e754f49ef852f0d661abc1fe8a710eaa29ec3708a7914e6177caa7925914de14dc53684f309aa0ebc1e39570aa9f18ec252887110ea218c3b388a92a9e1c9a191c715094a164444f88970646299aabbc5db14f14f7e1fe8a710eaa29ec31d8655094a54f49ef55738bbe1c22aa7c4a50dca1b8453c8a6514e6177c38582ef0b4d0ff6a9e8a790caa18dc39c88c10ece553c53d875514e21d2c53e86e90caa193c31b8739118a20a4ab985d50bbe29cc36d85b10e660ff41ce8a6b089255daab9c6550eaa29c4ac68a6b07fa55ca31bc5352b1e29b21fec63707f9565e0bc8362ab2b14a4920558f8a6629bc23d958eab27230c42c8708a98b096c12f94c4ab234b0446492ce82df14f40b7558f82f252daab4d54b0b4d0ff63aa8a710e9629f432a8a6b089218f4920872f2b1a19d433c85d50bbe17a453985b1073a0ff4ab4882487fb104c20d83fd01a60adc053877b0fad56363aa8a71111255a69219568ab17552c38455898e12561e9e185beab0b0b8c94d8314ab074b3c3078356ab031c2cabfc859111955f638085ccaae320cc53a554d91461c2a436c82b10d91de616c8778894b553453d84a50eaa29c2252c4a52ae155ee1ce8412aaf3213cab6c8b90e55129625293cd8e9629f2252c69d0d9a29acaa68a7b14f21b44539864b094a55e453b87330a5255b453785b325de17bc42793cd14e955e6aa68a7b14f212943688a730c9629ac34c86cd0caa18f422492ff118a21a433a85d52ada) (ReplayFast.packedGroup 6 0x303473181811ba609bc18795e8981b451cb1586c70b2e1ac40c781831b8a39e41378499061e3964735848f05de168c73887071819451e76d81831cbd240e041963508aa240c7338f17ac6a000c22a8723016a1b1c31683690b2e16747878e791e2e07fc75382ef15020d447904f179e1e1b1c35882eb061e0ddc13788071bc61dfc0688edf8116029a481c6c70c5a0da41e580832c6a000c22a864f0d621ccc2cb85990b3a1c8c13c87eb03fe0bac73381450ea6573c7878f2d1db239e401d822f01ae0ddc40288070fda1dcc3ed8345251201244708903056e1bac16e83512a69399e77980b58ea6573a001c5970b323c5c05a92f708aa193c35880030e6602d431686c7091e0c443f9827f01ce0e1c76f8e968fe7165c2ce94b2816b166c2cb864f0d621ccc0018e2f1e2e123cb0c86c708aa0c44311862d0b3a09f413c95db03fe0c5c03d821f299602c404380930552451c3a980b52c721fccb1695cf252205047338ec51dfe3b0cb124e678282451c17881871cba396c7338ec32c814a468a38e271c2638546f286732bed3c5e2cd85970c9e1ac439980031c5e115431686c70b3a020c78b827903fe123c1884f1787de0fcc03e83871d2e3b7c137848f2c1d3b7e7418e810c5a1b1c358827f061e39eca65848f05de395c70681872be93b0e06d80cd1bf538be1f583ac8007193c3588733000611543f58e2f070e3a02717c64f0d621ccc22a80030fd618b436385970b3a38bc13f8499047a38fe18881fe9c5f1b1c32786b10e66115400187eb04de1264187963b0ea60e1cb1e8e8e8fd718b436385970b3a1ac413c849925220c4404181fe8007115432786b10c461b1431685970b32167439187530bee58141c3827d04f200f407284a12c46532c0588153004a021c049811f28aa0bac0fb8217010a20bc1e580b50fe6000c3f58ece80071c1c00147eb8d8e18b41b08f051d763c5c3f58e708fe71b1c31683611e1e3b647908ec11cf21fae145831d2c7d000e0a49147068a1fac3f787f31006211427684a7026638fc717800301ee4c7472e80cd1bd102d68a3882f0d8e18b41b085991db63b0c7558ef31dbe397c6f9828b06a202d45a785db16a5590618e95acac7f0d445974e3f82920d143f487eb0f36200c7178123063e0c847574e2f9c7638bc71f835106e5581622a85990b2e193c35887530bee3a5c7438e811d1e1c1cb02804104660f5c01d81490d8a1674250964305d607dc08e811b068a1fcc42284ed094e590473f82bf042e04ccb1f56418c5a0ac413e96232c81590e2cb95a3062e58fab20c2eb02360d1496f87ef012637ac02380cd263958fe73e85990b2e17dc74b8e811c660c8463b8c7f0bae3212b1ec5990b2e17dc7408e971823165c2cc8707182158eeb1d8e1d05de3842b1dc2f105ea3a72b02ce831d021b1c2cb86b11cf60c3c1779604ac7315fcae456379dfe159c782445588aa58d62cc85972c671d4c2fb55f58b2e1664afa8a90ac6308b41138e98ac5f00ec01c8ea0ac5b0f741ec8f24ac5758ac0c681831c1158ae70e817f1cc51e4e3c9880488ab0e143a98454ac37586c3b7562981a203646ed5627abfe2bd2a6ac79129a9586e3c88118ac1f165c2cc8e831d2e371c7068e8b1d0e06442088acd1592176456344558c9e18b422a838304f1115632786b10e661b14ade830708aa15fcb078a1b2b920fbc2505619806e00ec711560f8c5a0e0c13e445587061152af5ca0f1ba6062c70e4a0f831a283a22ad5bd060e0bac11f84550b3216743aa82190b321c8caf58e971d163a2473e8e7f0b7a19cc3a59536abd720bc2cc961b2c32012cb078e251c5a38542de83cf2b9e19cc51d8d85037a57aab07c04b01b200dc09f960f2b9e0f740c68ec52c4b19cc95c560f827e00dc06c8f372c1e0f3c4048770ac47007c03480b0ac43573c73c55c38c4618ac21c44558c9e1ac4399862d2b8611541c182792c3f0c1cade55e79e86159c7a555c380aa18b42cc859b0afe0f8c1e495c904fe09f4020823f01da570caf38084ac333ab476096191c25451e02580471bdd1156327862d0b32167422a8a17a286086222ac38308a9283e0c78dc091af55fc33b44558c9e1ac4399862d0e4609f413c95bd05d6585c2b88433098a20bc5078455142e3a3c74b8e0d1d1639fc73e8deb028600dc06d86730096235a50bd60d2c36159c78296191e95283e8a3961b07ba0f6c7a54455941e20bc50b84551d1e38347458e7f1cfa37ac0a1803701b6587633988d688ab1154b0d4a179d2e11547a1482f905e3b641118ec0905f08c41138ea888ab036450b8037027e1dcc402882f08aa583cae78673031a3b12b07d60f1e1d283e0258a0f1d81285e06c8e291c5a3854b0e8147141e19cc3ec8a170ee513161f284c4ac3b03647168e150ce60af2b0dceff1e86389cb0cc18d2b9d585e311862b2c2b10fcb09c0dd2c23024c058560f831a0dda7a3cf471e72158c79f4f478ace15947a3560d9c52159c713560b9d0e05fc73556099d1605fc7364e079c4a12cc703560791021fec1ae52d78c724b5aae7c5970b32573aaf1c13d09624db6092936d09d5573eae795e315f7176c2ef8afa9823304460685d7182d58162d18c0cab47052cad15603a6ae02e2b00d5230f5d56f62cb859d2b7957fe2cb859915e2176457755fd9dda1c1c7a255fb9afa)))) (q (q (ReplayFast.packedGroup 6 0x5a36010801d07d24d1ab45c0e501615a1e25781a3236516b610f802b1d8a3b1c112822b046645bc8ac91b50432171c08386e50b59544e1a5814f2d1646d417580fd20ba0414870821f01e2008400e95132d0e02140e7911cad170bac07e905d020a4384078823323425a1cb44c38522395a1e030805d02fe3c1608987911e09544e032806101e2009403e83e707e20fb48d591ad2352045c3ca88152a265a16208968381623e9ab40c1090056041c18094daacff087c3cd881901e200ac2598127076e16ec102967d843245bab3dc0d5082202a2b3cc7072ced155e37f8557288159de1c291a0aceb0f3c1d8535382724d4c0925673848e0212b38c4112cdf46c4b36c48b235159ae09d823302460d0cb34c7f10f4538ee09b94811c75599e8d69665884a3ff2b30c08901924dcab2ed65d0b12447427984ff0abe46c42478579091641748d691a901b20f542288fa72cc242acb3190e102fe03d494f5663820a04cab30d11d01e64a7c0bf90e1299603cc0248037223a01ecb30811705d607243d787b30f361dcc71d833106964682b30c7910f620722228c3d50822062c228565f884a46ac1c684b9076159762c4911d09e613fc09f813920ba42acb2dc0fd0265596623a851e8b0f0fbc2c38500a9fb0134a7e4309803a0084042401b8036007c042430186120c0436554d58ef65352b2bc049263d0e561ca83acacab225443885c2aca701341c693c6aca30fc42bf9282ac9f0c040ff564d848e17f2b25c6670b9d546609f9518ac93043423a817c812f025c04c8634ac8f00dc0e587b10f661e443b9800702294c662789319068959162d783acac870a5405c40b5806e02d2b20c03702860f6c05a563f871a16f41d940ab81121044055563d88e6137a214c03d01ca021220fc41f085218d2a76c3ef29d958ee1e6838d07620e84b1bc811103558d63678726ac63154c28e562d885a10d431a562580fa02c2b0cc4b30249583e07a82f5022530361128c0ca9af0fb4a6b5355a6aa13aa2d6c5ad062d58163b887f1067d083e3e4820eabef04549b584eaabeb08ac18f833eabd308840ea81eca903520408a559f81ae567a94fc1c3253e0452939c0ed24e5578601d83d726393d7e04780b88feb1fd47af81831ed1201e403818f03063712adcc62d0b2e167473380b100f6039c0ff8278a96712cc72a48638b4e218c43854b19e96158c7a952a381364b7a948c0cb2961451e73885671cd93c5eb1195b89ccf18b47334e9bac763a6c76d82f71c313a760658dfa9ccf09fc3f9827c9cc719cc7454e3f85e205040894e3b81e6048a606c31d067d21ae2eb8d14900758b479683d51e851fbeb18886b1d4d1fae00981e88d230bdca4744558d2217da10bc147027e38a205ad31d0f2a0452001c64f0c5a1c8c22a80032c6a1fac10b87ef181a09e471d8e67028a38fc05a8ed91cf2035c7318e551d3a0ddc4018f058f62070274ec2eb05e2568c7164e63828a166407b81c10f5e1e6c091832124f23b0271fc0b51e1d38ee327862d04f258ac71d81f70c9e18b4507811d0236588caf04e3b8b2e16740ff8de980f601fcaf44c0d8fde1b1c316821706d2166c2cb864f0d621ccc3f583ad2c6a000c22a826f1bd258ac8a38c0d091e3c3c7318e9d1df63c142d18707199a05942948d609bd3115410b96351cce0b2c78b47ef842e58d400184550c9e1ac4399862d0d8e09fc13e823d0fe60c446f48f170fde1d4424792909bd33034403ce630302374a3f7c64f0c5a09fc13e823d042e58d422a95cf1e2e3bca10bc62d0c9e085c3f7827f047a09f23f7c21700f6532a10bc2170042007c32786b10e6618b4363852906c205f210bc59b0b2e193c35887330fd60eb4b1a800308aa18b450786c70b3a240c10b80e101ce09fc0ff82eb062203fc96f848f010e201c95181451bd23c3c78283df1c7d085e32787eb0c5a283c04294cb042d0d06a7f8764842f04d432784551206166c2cb86b10fd60eb4b1a80030c5a283c36385990b3a09fc0ff82eb062203fc0a5815725be021c04d8807254637a47878efb1ba63c146fa8e3b07be08cc01d80d10e0e011c3b2931d26ae1fbc05c834105060c8410b8eac9bd3063c6f18dd71bba36fc1ef82331bd14a8e76d818f1b9d201e4038ef325221d44ae74807900e3c3c78295cf0e0e1d4434a963715e9283e020803d04fd1faeb1a800308aa193c35887330c5a1b1c2cb859d00de01dc03e808307961fac4818a0f299609fc0ff82eb062203fc96f852b091e021c4038f0f2b9e589c34a9636900f1c8c1bb88070efe02d46f180d1014d4a467798eeb2b9e589c34a85671dcd283e5078f0f1db6532c71fc145046618b42cb859d04fe57ac6e981ff01fe00d406882eb25be123c04d8f051bea1c1c02392a2941f18b42cb859d031e532c13f8a0f1bc6373c0ff80ff0466051417592df0932123c04d8dd71bba36fc6f4c03b0e0e011c06592a2920718b436385970b3a1ac413e82792b7638fa3f5c3cb010601f4b1a800308aa193c35887330c5a165c2ce89032c56451c0a2929104fa09e43f581ff05d652cc0c18e791cba39ac11980d7007602c40498de9091e011c97b8e70a967051403e8f0f1d8a3bec06b803b016208cc1e580931bea123c0238f0525ef4c7438387ef06894a4600189032c56020403e963508aa193c35887330d8e) (q (ReplayFast.packedGroup 6 0x2ae82e8025015642ac08290e1025a44742e395ef830a58022e3d05d015642acaf78785025a44740a685c703ce03c40128021003a02d4063808507e246b406a9682abdf3b147638143028246bc8d0968129c31334b4a478580565382344c04d016904b605590ab004200743448785235a0fc40968084a9c3013402591ab2d3e45ba3c2c0ab21560414870905d01b24a7c8d7815107e61e1294fc0d902fe04fc078929e8d13417405590ab020a43840bf813f0b8e03c403e8079018e1a248d68785235e4a7e2b3929ea9a310cc8d94785a0ba02ac855810521c205fc09f85c703ce03c4b2e80b50a02013426591aa8d13031c08290e102fe04fc0f380f101c63ff402380b48b8f02ac8558ec51d8e0f2caf791ab29a246a41eb83d5235e46b40a884cb29c20c22055d05d1d8a3b1c2e391ab29a246a4055813707ae46bc00e80f107aa46b41f3880b223a1e1494096510f3a3b1476386891f4e09d420e8423252b09b431a478587aa46b402f813701c603a47fe8fa701121a243c293729017056c075830881573b1c76285c7235653448d483e720ba04dc024803703ce0084016880b2a3e4a5403c80c70eca1dcc3cd877d2cce4a1488e842901d6037c7d391ad01563ff2b33c025004200740158ec51d8e5a5423f830106954a5609b8049006e079c00e92812ca21e8494a931caca3056c88e815d250b03c409095f10246129c9429390a52b056cb56480b9d8e3b142e391ab29a246a41f3905d235e4a542cf96b12d664684405859f026e012401b81e7004a59441d288110ede02c47d380d50192599ab28c02501623e9c20891b12ca246b2405c137009200dc0f380f10042031c3b28067263a02d43cd884510161e541d287b72d6a44740c58fa701d246b40918567066a13c2b59d6b32d6f01e41a556b580f210a40758fa7082246b2b59c13703ce009400e9281016205647d3951d22395ac60fe92958b8e46ac1f3905d026e0124090803703ce03c401581ff05d60b8c3db878f0f2a1e6c98e96b1252a17249c88122ad630074063928102b25ab688e80d92c8b032cb3354a9804a008400e802b295153461f380250042007401585af08f207fc17186e529a21b2a2e3d05d005a57bc2e391af29b646a41f69644acff03548d654db896604dc015838d29d61edc17581ff0b3e0e8ca6d880ea9d712cc3c794db90320ec22e3d5ef0b8e417401583f329b646a4b55967f29d607fab55c021003a031c042815d23425a8e18f91a6acff167c1c68137009200dc0f3806710160e8aaf7c3d1079a46bca6d91a88b8f417409b8049006e079c2e391af07e6536c8d4838d2cfe12e48d996a300ce202caf7859f074557be01595ef03fd5a8e010801d018e02140ad911d2d33036406591ad084e3ff2b3fc38d01e2049cb12c7a1103a0ec2af7d05d0b8e53ac8d7555b824e5446a8a83b4a9d70b8c1f98ec70dca0c44b4a93cd0bf9536e01585af03fe0b8ca7592928b8f04dc078802b29e61e743c885c7235216bc0ff82eb022d171ea79879d0f2204dca6d87b70b3e0bac0ff45ad826e01240f3802507e246b4a90830bac4a3e9a0f3c02b043e01942d690ab03ce4684115823322b246d42e383e707e60fb48d591af23520c2c82e969905d60cc40ff859f29b50c2e0f391a1046646d41159159044a45bc10f802b1d8a3b1c18545c783ce468411991b504564564112916f043e00ac7628ec70b8e0c2eb55830aa9b70e34a7995ef074552be1da88230f4a04929aac15b0851171e0f385c705c64a4a2e3c021003a00ac012847920ba079c8d08233236a08ac8ac822522de087c0ff94db0b5e128410c965d03ce46841159159046646d42d791a90b3e008400e802b004a11e4112916f00ca3b1476385bb0b92171c8d586cb071a042c1d190e1101e202c40c8799076a546425395012239079e0f391b5045a4564015821f26aa07fc326822722de085412c827d004a4aa4370968f0756544418480dd28a94d5610f802b03ce46d4113916f043208b48ac8021003a009423c806500c203c47628ec705d60b8c08d8301279a41742e5811723561e3c3ca881526aa46bc0ae965d0a0201f41f583ef235246b41c683a12ce25a0a9aac5ad21560194030967e83cf008400e802b004a11e410f802d1d8a3b1c9aa905d03ce46ac1f3969f22de08848ac94af0dca0c042e2951f2ab617f2a57d6a103fe536caad535582365a8a0f3c021003a00ac01284790b5a42ac10f81112d5a0bacb5091af09664d548d484a129b61b841a59159010252bc0f35355843e0194030805d07da5a848d7834b00f2056488e93550ace157c94191acad5b04442d690ab00ca018410f80f1022e1e3cb5691a929d659fc8d754eb87da3b1c0ae969509225a84a758315279a5abe2d785fcad5b03c403081170f2a20542d690ab00ca087c763838d2d320e8c8d7859f02ba5a541f996a10bfa53ac9e656ab8b8e0862b4cc4b300c21edc3c788192d315aa60c596a7839653543d856a58afa46c2b51c15506955a860ae834a83cf0e3403284b3076a206c3c8881103cd58deb1b83a2ad3f172410c5355a6aa0722b4ec5670ac646b421091b2ad3708548b7569980ca0e341d841e780ca01840f387b6ad2f0f9c1e4569582ba5a4e1f99691acba1402b47d5a503fd5806b458fa6aa2758040e045ad843e16b48d0814f2a25) (ReplayFast.packedGroup 6 0x2ac8da8001235e0f7c140905d03ce00942d5807d07c60f848d691a92d0a4a1425891b30f6e0364b28911c8f6f00048d7905d009202ac8da83df050200dc0f3802b263a1dbc3ca88110f6e0e94175859f0b4607fc8ac5285809200dc942911d2ca646cc2b084eb29fe20ea942c0d92509594e02480370682594606781a51ff9590601b81e7004a05fc0c594eb21c23e9c8d69653250b159c3ba45aba15616ac02480ab236a00048d783df0502417401b81e7004a008400e87a10f4a4c7442280c7010a20348d984b1250a46b42128ffd2beb0324b41528587be03642b0911d09de056438391a0901b108421991ad019e3ff22d5d0ab009202ac8da8001235e0f7c140905d006e079c078802b024a048c25891b3084210cc8d68ffd019e1d949ab80bb050608544054001850202ac8da905d006e079c078802b000244742d591ab07ca20348d680d907ba4a142e390ab00921d949ab879b024a048c25395f5042a0a0c05d80c51ff957d69c8815d2d214a1605591b5101a46b41ee8001223a03642d591ab07ca0a0482e803703ce4a14855810502a2438418480bf2ae33ff402394f1a83e526a942c0d903ce03c402480b4901b16ac8d5842500020a0405591b5223a3ff40658047004a4174a7581e7236220341ec966c901b00dc98f45ab850202ac8da905d006e079c94291ad07de2034855810502a2438418480c701c653f42d58ffc901b009482e8001223a4a148d694eb07de0a040788021003a3b14763880d018e0344b5580cb010a3e9c0918ffd02ba1e748d0879102260bd48ac827504da107a406c001223a4a148d6802520ba2034a75c18b29723e9a942c04d03ce02ac8da83d30502417401b8001223a036498e8795250a42ac082951921c14a1602680ab236a0f4c82e80370502079c000911d01b21d943cd94fd0f0e00ac44d84b9236620340bf90e103563ff48d380bb05060854ab8480d809a079c05591b507a60a0482e803700024c7c88e480ba2de0c948d34001850202ac8da905d006e079c2be91ad101a46ac00091b30b8b067c0d285c521c1000640691ab101642ac05591b50afa46b41ee815b0502417425c800107d646a41c683b110461e9444d4001897201240f38021003a10a40428fa7018e037ca908001016e3ff2406c80b2156012405591b50afa46b41ee815b0502079c010801d07ca10a40428fa7018e037ca908ffd26ae02249b9480b82b6202c8d583e509965a94280480b815646d42be91ad050241743c2c10521c200dc0f381a10b8b3ff406794fd0b571e1ca4d457d87de202a140d05d0282468409f96888157417401085ab015604fc0a1911d0afa46ba055c5ab0f0a0a04055915920ba00dc0f380f1004200742e291af07e620340429691018e037407484a71ffa46b4a40889b2156041426590e12356023c1e7941f26e52036078815102ba42ac8d082f502261e5c3f895f5234d171682e82810f0a16acafc81e701e2031c0749641235916ae82e82810f0a3e9c2e2880d235e050ca7880f1022a1e540f3802d29d616ac18491af0286034406a80c9223a46b49428ffca9e3079c07883cb07e259fc05a54eb81e2050c08a87950f0a079c01680c70b5757848d485ab075920363c281e701e2008400e83f3092246a440690ab026e04543c7879b29d60214b4880c7094e02d41ea91ad101657c488e54eb826e079c0ad9651223a46ac1e6951c901b0fcc3c281e701e2008400e8151010a031c40680b5079a46aca70c4cb2d21203608290e1011600741f9802102a20214031813f028244748d0880b2d6a037cb4a91ad1ffa129c26591ab071a20322e2d05d1d8a3b1c2e281370286050485591af2342538408345c59f4e0a0482e80f10042007408a85c5018e034406a80c9223a46b47fe83f1101602148d79285829a16b4855878f0f3603c4b0c45c59f4e0a04078905d022a1e543bf878503ce0094010801d005600b47628ec7016a0f2c942964107a246b48d584790b8a1b2c0858edf21c117167628ec70d7a17141e484cf084a42ac7fe808929e14a1682e82810f0a03c40f380b5022a1e3c3cd91af2cde0f2c078802d1d8a3b1c1e683d5235646b4a8f880b020e447485592852be2129cb4a45ad884a46aa2bec3f326a90a0682e803703ce03c401285ad0b8e42ac09b8281223a05fc0c590e11f4e46c4086810b0afa46bca7591ab2ca659741ed94b92359597609b8049006e079c98e87b52d3a0722b29c0c7299553ae02483d1096658643d087a5263a21140df84ea8afb447409b8049006e079c0788025091646a42be91ab079a02c403c80c7263a59743d08501094e57c22becec51d8e00b4a8f848d0d950a0682e85ad0b8e42ac09b80ab22b200dc0f38ec51d8e599c870810d02165a047d391b105020c2406380eb235a53ac8d7857d0a021234b38848b0d9646a426483d52ca646aaa75c0eb235a031c09b8049006e079c07883db263a1e5408b82f52ced0a0682e80ab0b5a171c855813722b2079c078802b02b605648d791a105ea045c3ca87bf03d2523c00b916f05025a7c8d5428187a253aa13bc2770c420a02b40c0252d15599e01295ee8b8f008408290e102fe061488e8fa7029a10a22d6c07d0b5a171c85545ad87e646bc1f691a907ce46ac1c683f1235a0f2c25985ad103259d22e3c025020a4384096c1852d05))) (q (ReplayFast.packedGroup 6 0x22e016808b20ba040408180ab0092000403d81e701e20094092879b0615022e01b80490002079c07883b30852226c98e879d07ba1e448da8241048e022a214c0d51f4e000403d95f886830bd4a47408ba342456417a8116803b01240f3802d02720074870810d021603fc82e8037011646b406c80ab06810ece3d0889a8117007487080ff20ba03c4af88139004a53ac0789480803b03c4af8879d0f421e4440e92911ffa00748d683b300be10a404591a88853109cb2f91b2876700748d68049027203c4af887a125223ff43ce879103ce022c8d4803b263a0f342d6408ba3621264a8c905c803b012409c80f12be21e8400e81e701b24d4c2b391af236259b401d83d526390076000807b004a0604b4140018116447400080ff21c210a48d78157076600747fe80fd21564a4425396908853022c88e801d1ffa032c00080fd215604e407f90e10092079c8d88499235200ec1eb94f08767022c88e801d1ffa032c1d991ad000203f485581390092079c07883e307de0fa48d591af23525864af087a0803b0ecc8d680e3003a584c7d3401d80020ecc8d6801d235e10a48d480fd2156022c88e813901fe438402481e701e203440c0857d038657843d096192d3a46aa00ec021003a055c1f780848afb10a48d4803b000203f4855808b223a04e402481e70f661ed43b995e1079646bc0ab830887670ecc01d91a90853000424c91b0876700b40008101020602ac045911d01b203f4855813901fe438402481e70eca4d5c1d9949b1ff90ece00080fd2156022c88e8139009200b40808103015603640f38765076646ac07f90e108523e9c010801d01ba15f48d781570b570f94042457d81e2079c00080fd2156022c88e802d0202040c0558139009203643b283b323561e6c09284b129a10ece00080fd215603c4045911d027203fc870879b26ae20642be91b503ce00b40808103015610a47d380d90042007401596190bda46bc0ab949b1ffa037404283eb23520e341d9457d805a000408081030156022c88e80d901fa42ac09c804903ce03c42d587650f3615f409291ab094e58648d781572d2516ae000802b007600e48d491590b5e046c0ff457d87ce03c40f3800101fe438407e90ab011644740168101020602ac2148fa701b204e4010802b26ae1e6c091969f27224a5ca4d80dd1ff902ae1e583dd079e46d405591aa8853060401a80d9050304e4b2b40ab9d8a3b1c1ea83db235215f48d7408b8002040c0808021005a3b147638153015646b4140830908523e9c04583dd07aa0f6c1e791b5235246bc8d5857d8922547c365408b81fe438407e90ab01be3ff40458035018e01240f393730f0e46c43b9813d091e46ba277cd7d2a6d0a0614091af07ca46ac1f991b5000203f4855802b0bda13bc09d967689df0a048d783e523560fac8d4838d00760fcc8da83cb015646b400080fd2156079c07885c5236612e4a574281879602ac8d6800101fa42ac02480ff21c2079c015813d050246ac1f383e1236a46a401d84ef096246cc406876526ae06947fe91a71ebe0a0c10a808f2c8645ba277c03b01fa42ac09e804903ce03c409287a10f4a4c744229651236615842774281800203f485583cb015646b401584b3050246a41f691b50afa20642f683b68afb03f4855813d079601f402481e7004a0c2ea90968285030e3407e90ab096604f407896192a2a59d2055c00102a603f485580f100420074015857d01d65a348d78085235204f41e583f107c646d48d584b3071a58643d0881d29c500060f380f1004a008400e905d015646d41408001235e0f7c2d5810521c20c2c942814d0efe46b4075808507c646ac026812d01691dfe94285ab020a438482e80252bde16ac942814d061602ac8da8001235e0f7c140905d03ce03c40128021003a02d408a804d008e00143ca91ab1ffa1dfc06f808507c246a4b3d9600a50b0c2c2d5810521c202ac8da8001235e0f7c140905d03ce44740bf9285235a159cb23536b809a4da2942d05d0b560414870911d02fe0c2c05591b5000246bc1ef828103ce03c405a804d008e171eb3291aa86174a148d580c70b5602ac8da8001235e0f7c140905d01e2008400e830b010a171c0a7814d2342447438380d9019613b48d68ffd095e109c8d9430b8b564a7c94291ab0b56041487080ab236a00048d783df0502417401283e923520e349b5830aa9c717b41da54db834644729b5c0c9299a3ff43c78819084e0ec425791b2a53f46b406c80cf223a06847fe52858b5604148708001235e4174942911d253e5912942c5ab018e00940a6830907c646b406a96008b5716ac85580ab236a00048d783df0502417407894e30092079c07884b1096646cc8d5880d016920f638384ed822a4dac27647b79046019a2f6c5bb0b7a59f22d5d0ab009202ac8da8001235e0f7c140905d006e079c01585ab235612cc3db911d107a46a42f680c701ca037ca7e87651f4e3ff43c3881929860edc14185bd2d3520f600091af096602ac8da83df050241741c694db22b2168c1d18811107a59e427645ed815646d400091af07be0a040f3802d250a46b4b4683e902b2468438391b10b0211941d684ed0ce2167c2f68842a50b02ac8da8001235e0a0482e804907be079c01280b11f4e53fca9044efacf213ba3dbd1b5235e0f7cb2045aba156) (q (ReplayFast.packedGroup 6 0x52760679372a91f0f64b1f469184421a4278bc03d1e2d520609f951aa7771bac9dd51598dfa456271dc2411c7516be12085ae8b0f056c2c35401823652a29fec23f2c9d4e4612094d6a68f091cb505341880a58c2953c221291d146e31c851a9ccf186c733529f819e52727f6c0db1fd9227e378889e913704dc44d48338de220ca441c719110521be01f886ea52f033415d96030fa929a61918a68a52b1bf4a8752918dc650020ecc1d9254d4a1633788bca5070decac8873aa497164492592f8a4f74f7431b44ed85c613b2939c1432bed46d61609456a35f4b0445d8728a35b059428651aba65e0d728d4c50d234348fc3a0516f8c061824a5f51598ab6543a855cc8719ba0de45d142d584860b52763c2450c013b161ed80db0ec916de37085b69c770fb4b574841895e158471d884109d538ee25783b0907b089c2d194ce9027156426b480d8cc21a5c405c61f087d1e96337843c8b5f16bc0ff47998c921a5a278c1490e0e13c2005c03b10261dcc00583a08f1318a431984428f0b0bd408c477f8fba0ada36fc0e9299517b630c862904f1171e3ed87b48b8b091493945ad813e027431a45a981d611922bed2f3043113b61708030892f0764a6c44918c860fec2094429829a4d1a1d9c2dd065a4d041ab43a58e424ff21a0d3c905b2508a185d3570f364dcc0068122855b01f4a8342a5855a18a415242998cae0a6211cc5910ca64bb20f6c64b2b69079e94c86df0c421cca096c259057e56ac13e4109916e1e0c2d44103870e1a5a080c63b2a7102f612788a480ff197c2e640638a46067c28e401d81e638ea00bc13729c90006000808300fe005c25380bd003a0f440f691aa803b005c031801d215603f482e81e701e204048d5804d095e46cc08180b52d325a1c88e4103803a42ac07e905d020a43840bf94da8203018c00e90ab01fa417401b810521c2079c080957102020004031801d215603f482e81e701e2109421991ad236615840818115016a1e64025884522de13c411c823b23421c1c8da4103803a42ac07e905d020a43840bf81a12239040600e90ab253e10940818ffc815709d494a401780c6007485580fd20ba00dc000808303ce03c400b91ab03da02ac8da823b0482091c080916f22b246848d7804b05ea045c3ca8799263a211440684eb236615848d691b10d1e58e47d3842501923ff2055c017235607b4031801d215603f482e800101e20c2c8d78109015608fc41e91a0815702ac8d48109061646bc2ea8017235607b4031801d215603f482e8037000201ec04181e701e200b408a84ed0f2a1e643838845234213ac11c855f22de012c98e880d236615848d691b1075a119424b86450b65042600e90ab01fa417408290e1000201ec012812c8157007485581310616007485580fd073a175400b91ab02120004041802d068202ac35784a086830c2c8d7801d215603f482e8001047208d48d09159061a1c1c17a8bec8617005c08091aa83db0074855800100fe020c0f691b507be53848d741ed803a42ac03180fd20ba00040f380f104760904123916f22b2468417a81170f2a1efca474101803a42ac000807f0106538200bc01d2156000403f80831d8a3b1c00b83d1079a46bc8d484912d221334083401780c6007485580fd20ba04148708001004a04048b7823b236a005c0bf8185223a3e9ca5c87852359005e00e90ab01fa41740318001020245bc11a91590472468408290e12c1e007485580fd20ba079c03187950f2e1fc43df878f10320004080916f0472468411a915905ea08ec8da83b70762005c0f6812b8bb20d12080c04d02023ff4031801d215603f482e810521c2079c07881a1223a05fc05a911d000201ec01280d12d0504060268063003a42ac07e905d006e00040f38101076e16f48da8241048e45648d081030ee21f041a04103800201ec01295f482030074855804d00c603f482e8037000201ec0f38025103257d43b24063803a42ac07e905d000201fc0418143235e04c4b48401d800201fc041801d094e018c09e80bc80c700740008083094e01fc03180bdad2246ba055d64b0791022e08694e680c70074024800103ce03c425984b1235646cc4068421235a0f6c03190e101fe417401b931d0f42048c04582391015022e8d0801d096246cc25991ab084246b41ed81e70092203403190e101fe417401b931d0f4203c4b51812280c7007425891b3096646ac0008421235a0f6c2198ffd101a012409081e701e2526c3c3879f0ee6048c01c9159047e08d49c8401d803a4474031808b2341018e05591af027a03c409287a30fe202ac8d7813d00c6007488e800100f6020c0f3858b234e0c7c1a18707250646d2055c01d223a018c000807f015615642c340ab81e202ac8d0813b000204943d087890f461fc43e481011ffa04840f3810320ba469c18f833f05ea456411a916f2a620a5400780bc820703fc0dc41018156468409d801d223a03c40ce812521c21e743c8810120ba123c8d84101800201ec01294cd2d0502ae00e911d011749ec000823922de08fc8ac81d5048e46d403181e7064a022c3d187c92a4a54c42e3408b81e204aa031c01d223a000407891ad0116018c09b813b027a41748d091af047245bc055927b064a04aa055c001048e46d411f915900f600943ce8811092646a42d196850749) (ReplayFast.packedGroup 6 0x19bca2954478b32511aabec6692af95c062ea85db2e015d163b393f4add345bc231860f0e5955260b086672a561c04b74472d8e5a0d5aa52c37712b25172302d4a50c0a182caa492baae87080419356838bbe5a0aa28c6650dfa5142a11c58f28464fd2ba0c3c107355bce0bc96f2ae7f0dfcb6d573d857e5c8ab9dc3352cbd5ce63279734ae6f0b8497483c51a25511e23d94468f6f1edcb3a5735857e0762b90c37b05ba1474291852f02c25c8439e573384121fe43f18326ae63230c3a0572f8bb61bbc43988592d560c74385572d8ea63302a22c559018a5cb20e3c8b5115e225c9869444838b071402d81c6ae5b19bca3283c70f1210ec15583f105925422ac8c2612b215cae3ff835eae53176cb93c883269e4c9ab92c2a504764ed29edd3db114549ee32a927aae470964aac558b8bbe562c28d5721a4ba0d7ab8fc60f06bd57de33195f68f9f1f3c14e571d84125aaaa52c713112a225c46088b529495c6e2aa83fcae33176c2df57178dd24bfa91fc891247e4342b8ac5ad02f95b7e38b873911865b7c4605713812a5a2ab88c37d2b6552fe1be865d049e52fa176c5a705da1c2ab87d23f0a155c3644b884b0a115c2e062866f26225c2631982aaae0f18a413e57058c8a16c2a52d4a52575227e2ec889eae07192413e5701a8ca2bc2b7fc6590b854d969b28728adfb093c1ae56fb8bbe35eaad6c22f2b595be62ed969f260a19da8d7c36d235d485e2fb9216adef18e444056f583ba1b2ab79c40524755bc6020803f06295bbe2a89440addb058493056eb878e1c043339266add30f1c933524b8cb2492ab73c3af08855b9635e8746adc717bca3255f7858257dab70c1792b615b7e44b92eb288952a638a94a8adbb4d5c05d56db8cba4b3ab6cc6550c76118aaa4d549115d5b5e06281b6adab1fe4b6a54a9a9521ab444b92c12dab230cac154a98c2652a2b69c0b3053946be8d7889caa1b198ca8656558aaa05e4b2a56d18bde1a5ab67c6431a0550460f286db28214e969d28124ad9b1574a2056858b5a5a127c0c1911f015b2eb1892668ef31bbc3bc54538c9e000ca295693ad260492b62c6ff0cda5b12b64c64b0b715b1e2ae9294ad8b156c3a356c3808601042dc557b8baa55ea897c65711ad3e3e7c79131082244baa2dc59128b55b062ea86968ec3044c3b08794ad7f18ac36552e985c24ba2b5ec4ed0d955aee222858cab23084cac856b9830a3e62b5ac05300aa174ab59c63304f55976329965cad6322d439456af87f6105ab56c5d5286a3332b55c6530bb61bac2e056a5807600d420d5359a6b2070ab51c61504a2106401a926a97973324a1a8bcaad3f176c375870a8def164437b4521880a1482b4ec40526215a6e205840909da00c40f9830ead3308e444445218a821482b4ac6eb0b7d5a4e3b087a0ad23197c3cc568d8a1e18541ad53238cde4c8a870c00102fe062c8708fa72d1302540be568781b24d4ab42c08b02f95a0e28d9557aaae19d2b40d30d0a1d59fe2878611112d076612c96012bee076413c46f78dee225aa15c12109bd235e31c85df11ae541a14bc7d110d20a5c33b820128551d8e3e0876283c70b840f1567d8cca1bf42e7567984962202b3bc7191096214444b92c10c260d7a0f1c25b03c559c630f863304fd59be020803d04ed514610085ce8dc71b8ca2854618c3e1a5a82fc6ef28c13ea682f90e3030a3ea2b36d0751f7e062c89a5667832244d2b32cb0f1626176c584565f84124f0ab2ec5db0ced36866db8da10bb236b2b2bc5df1b6159561b486290c661d1c35d8524aca7418c87381851f5959460f282fcaaab18e4aaa4f75831a063c7ba564f87f6143ab23c097016159163778aaaac83559404a827eac7f555c33b557baaf616c2b1cc5d503ca16cab18c055078a00c2b0cc6270a494b16962850eab0f561c385560fa5d6143ab03c81f1111580e2ed8d9cac0309f4b0982a4abef09f4b099454abeb499c313839aabdf014402781b6abc30f9c91885ff0b614f0e37586530bb617049e1870aab7316cc92985b8ab6b152406281b4a62319bc98855b184c60da230bc3fb0c2e2204960884d11654f2e86884690a6e4f2c46055afa5da2222a33c5df0da218e4a8b95b305622314a338278aac31abcab053ef84b64fbaac8c669054e55bc2e75581817e10eaab8c60f259d550631f86d50b4d4ba636482e325d21492a9ac3c30871120e28f85210906102c01855318902102428e540587f650149fa41e383e6078aa92c6492a43097413c551f8bbe5476a5695b2aa371c64b0355178caa18e4ad985df2a81543e2ec9326aa1b09643248634aa0f1b642ef94e2a51f1924202928ea7530fec9d454ff8e2a1974127837d11021fec426835f0d56143aa78d5810ced53ae013825b2ac9539e2ef93d690c718e42eb886329c94f5e1bf94e3292256ca231d3d7259d11862308462a8bf54e4995945ea9cb175c99354e3866a1bbc38554e18b225952a6dc13f2c8d4c660a49318a8ff1664a3f54b58ab252d2a39c72128e5497e2c8925ea4971c54925527b8c7649ea481c61b12050e6602a8398a45f0fec91752838dea4a0a9a9c0f726a55366ad895aea9af186cadc54d182725472a67c2472a2d53061f9950ca95f1be4a9a54a98c165302456c037115918de32a863689e30f7c278478582821e12214c0510851))))) (q (q (q (ReplayFast.packedGroup 6 0x547c96b851b2ae6225c06d8339066e0e3c1eb87751d8a11ac3ad42fba4b22baa106c28111e61b4c1bd95b311861f8c16e86ef066a0c9c19488592a0e1f7ca71870d0baa17a4270820d15d62c0423a85270dc2193424f85b302225942106c8c310b21c343ef836b297e0be4a5482fb041a12b4bb948f3850223ca474c6cf24f507660ec976506de2bf45798afd03b25d941b786cf06f61bbc16e925915ce23a45654afd83b21d5cbb2836f0d9e1bbc57e8a711707096432495f695fb5cfc4e2c8c10ece4e6c56241d9850207644e28d8e93eb163c32087c2938b0a0492c8d71161e059405e97711745242e27985452ebd076614081d90eae2bdc1408165017a241ebb88b8a83b30a043ab8d5908ea356432482cf11fa07645c548fdaf0202f2479d25917f523a632188e5a8924e6c3028505115e490c51f9570911f093c3e183f72e411f0e38c865d049e2202140c37b120e1954ad988c5118e1e0c41488690ed2242c3e1888f0a660a0447992d70a36112401d88e923510a06485888f0a661f0c1bd89072b66231c3b488c310b21f8c462886910ea20a432a86dd05ba192c47a88e911ca0a04b9c84e109c629ac560971d08e62b2447cc5592a9d23d631e83fb089255ec33a48f3958e23f447c863d07f6112433a8679082e15a42b685e90bce034c274931e911f1f0c485837b120e56cc46188590caa1d5437788f511e62b141fd888f15de1b44a8b951f25ae55cc19c833701b6111c9e58774911f242c3aa87c3158a0fec483863d06f656cc4618859118a21a432a87230c964f2c56a97010cee0ac44478a712e462a244e1c6d329c5223e562865506f656cc462863d07f623cc460925b10ea1bbc16e87190506093cb8e94bf110621fc578816902ce1a6c2c985952dd64f5ca5281f383e653aa3e1c90b06f6241cad988c124b6230c42c88c50f06195437782dd0e3205943fb80bd114a0d6412586090c260dac4e186d12a3e177c96b9573112a0ce419b85a707b611a444784eb108a1f0a4e1c16506b20dac3aa89c3138a5ce459149c5ad260e0caac49c3ae722e0a485c37b120e56cc4638769118a21a432a87552eba242c5718ac30c7a112433a85d50bb62b94a328ad30a6a5db2485c37b120e56cc46287832eba27d44858afd25ae146c224803b138646a2485c9f506f6241cad988c124b6231443488290dba5d7432581ed2d86504467b8bd7138a242a67bc65506f60b7431e84490cea17542d8839d0836104c30a928303120d7a57ec9f506f6241cad988c70ed2231443486552eba33dc31e84490cea17542ed8d5d1a4a15a42718afc9a4b14d457ed4651a4927de46188590fc61f7c1bd86ef05ba0cd4369836b2f060bec1938329297e5dd417c49f586f6241cad988c50f0619543aa975d0e3233d4327863d13ea35442c792d72cf2146a4fac64f24825d743aa89f513ee50445f9890ba5225a4c1d484990706531437149078eaa1d4c1bd82dd0e32357cbc3890b120e2bcc565853307f64cb446188c10fc62164975850d273a4bbc0b481670d3a1a9c236973914ee1974127887f040e0cbc19a8a8f2d26190457e569383da551e0fe95472521081e377832706521c34103813d2d255e1e6af87550ea60dec37782dd02ca1fdc05e9739170d357e3a9975d13fe27f457397871abe07b4a088bf703fa4a441d484990dc60c3427683832f13097caac5787aeba1d4c67d87551aaa1cd437782dd0e32163c36886412f0e231446188c710ea225c3b484672f125e2c2b584e109c6349cb9c855916f6553ca879536af171bbcbae9787118a21d432780030b1e1c6c39a87190a6a349cbb88b7b0cba093ca878881147a0fdc3339493a9265baabc4d7871182496c57382dd2e722deca5f818311055e1eb9f977116f50a06377856b0ad2113c2269787064e0ca4387822705015e1e19c8337263d46a61bd95b3118a1e0c46186ef05ba1c642c786d12a2e547c96b851b112e036c19c8337089a0e3c9e347f782ca14cc3fb91a8af0b519456956d58a3655cc1ce84e1093559e6206967928cd55ce3689572a823192c1bd86ef05ba0cd4369836b2daa1f7c42c82f92822538abc1c37b0dde0b7419a86d306d61c3442c96d4af030584a5b54538e36514abbfc3eb094546a61af860f0c2a46a2bbec39d09455dee36886410b4d5de619a82fcaeef096413c577589c60834bb9c7a311355dc6062976f857e19bca2a420d83aa0832bb6c4e30ad15dae1ef8772aed30744ada4511a58223243fe884f08d214dc3a0860d0a215d9e5fd816515255d9637786cf08c55d8e29992eeaec30314154575f88e6553abadc4752eb508363e487c1041a4eec0f5575d88ea5d7295ac70d02224ad2baec52926815d6e2029720aeb3112496b5677acee143aba4c1652c9d59fe0b2967ea2df0f1c26f446385ba0dec8b787272e92118ababc36b16555d5638086690b9d599658796652a395ade03d96b6877f1c041df84d4aea709ac1388634aae355c41af57518cee19d47628708ae9f197c2e847cb8b221f2c99345f18be21c0432f83bf0b995316a629558ae870afcb9a825907121864153832f2e8502f632e80bcae9b2d5cb8e8cd8ad771c2433a84e12d754f7e12e93deae975c74585573788f61c7c38094472e6e1352b7cc6532df1118e8b78462ae9322bc3078a3f0e755d1e127872ca8a7) (ReplayFast.packedGroup 6 0x18f433c416388ea5e0207dc6550ce903e610681d905020dec37782dd0e321d8cbb881630c0a27cc4a288c51186163c368887510b2225ca87846701f21c2427084e301f61fdc6b588f91a5503ee2338b0911f22b7a07cc2dd0dde0dec14081d9041a5dc40b189f30ec6251430288c510ea543c38c86d10b1e230c44b85df122e0b3c07d87f701f235aa07dc2dd0dde0dec14081d9041a058c3b189450bbe245c16797710c0a230c3f1838f13e6231443a950f0e321b442c78897017a03ec463876910b224545758b090a6605a423684690cbe23cc10340f98cbe281c2ea85e50bc603e429a888482c75dc410681d905020dec377871f02c656cc967932d2e7e19449c48535174610142cc8b730c92524a0b1c805059e59bc32482dd0dde0dec46187e3071e230492d8859118a21d43c185032ee21d8c10681d905021c6423a89f70b1e1b4444b88fd29c61c2c384894906720cdc27084e709c61b941bb816316ca276c678950f1a2e0e7e2a7973682c71b44bbd864103ca00e42d2827904ee0e7c125825f06be02c40b180c728510dde16e8a7b159e52fc05e89f506ee03ec1fc8471100123f6140820d2ee2282447e8b6494132824377828103b208343b1977113ee178c2f285d50e320b74461858f0da2225c4028649059e230492d88c510520dec32084050cc21e64222845f2d4a03e4297852502c2532c1af824b04f903e62ea8799088a1bbc46187e3071e231c3b488f30ada15a419481bd037e138c07c93a494130a040ec820d0ec65dc4463876913ee17642ea8805059e231453d8b09159e02f44fa865f02c20fdc3cc8525088a14bc2a6856909c62b7a4fbc8fd172923ce2ea870711e61e624a2cd630fee2c0248bcd710fee2c3a474c55f0eb11d8e16e86ef06f60a040ec820d2ee2245c4f980bd0cba2514460925b118a21a443a88290c9a1b843b188e9286a175499389f702ca33fc6b58cf70bde35c24fbcaeb159e2c242f788f5161d27ce53d87f716fd1d8e37088c310b21f8c10681d90abe0a041bd86ef05ba0cd436994e3064e1c342ea822709c616cc4fb852d03ca1d8c56f49178c9a5dc44a289171182496c4618859118a21a4414820d03b20a0437786e12d862524a1a81fd252217541d4840514d6093c05e975b02c2126493086e3061a0cbc1a4870f1412138c4f94a6b8baa19341bd8a7b16ca33dc5d186610bde22645ce96130d1e497a504d291286a0fb427692bf2f11252623a88fd1655251610681d905020dec37795b3259e4cb4b9f8ba3271214d42f7946516e5245e3698335041a0764140837b0dde0b7446187e310b20c9ca71870d044e138c4fb8adf14f65bb405e48e997f61fdc54948e58e3e4c8a442d4651a551d8e23987df10b24ad417e4605a65a5cfc2998b7e8a3f197cb68420daeca0db41b786cf06f61bbc16e820d0a3e22143b186050c06190c47292cf286a5cf446285d50bde29ac43a894491cb190c31f8ac68ec71d8c541488595961d8e3218605880a18142339449257614bc4578525248628fc474451f8a3e07642af82810a59147ebb2836f0d9e07642af837b0dde0b743b1864311ca4e6c95994490c0a22bc297853508ce490c51f92cf2e7e183c1af81610a3e2b94569944514dd20160ec855f05024c1a3b1c763122e0834bb2836f0dde11d456582cf110a07f4aac94fb10092216bb2836f041a2b2c3b184750dde2b1c2c7863f170622145354763922e0834bb2836f0d9e0764377837b15962b0c2998763265a18fc4628ac710ea50d4b9e85d50bde29ac4a2d3271591245ebb2836d06de2a0a479c4450ad123a696781612e3d223e330944a910b5cfc44788c4900b092cb9047638a665122106c6cf06f649ea0ecc2810e6a0764338820d0eb112b609e936c88d700e43b195e8871f012c024832c85f750d4ab79558841b0dec0ec88e9041a0dec0ec95b3118a0a0437782dd05f6245c48a838f02d2059c2358a93095a2c04b9e8acf14f618f41fd94bf0f860ddc2c9859528b912b61bd95b31186216446287830dde0b7438c858f0da2545ca8f92d70a3655cc44b80db06720cdc1eb84690ee911ae0b38169122a245c1bd95b3118621643f187df0dde0b7419a86d32a0e538c194870d160217542f386e10c9a16cc56781e50c7a0fec17e82f924e6005c1aa92470f1e164ca0c438f86f656cc460925b118a1e0c14082dd017a0d641af8a7b0c12094c1c78a9306ee5cf44028b010f7a1b44a8b85df110a169a1c7c2dd06f656cc460925b06be184c05e8a7b118621643f186710dde1c6419a86d329c6417c19396650baa11a4100975515bd0bee1bd828102ca0b74ad988c124b602f41af861504a6095430492eb11862164462886910ea1954287923f08ce1a74237846d2ee21bbc4a4894516e61d6c27988f9173a5aacb4f85db040a0ce4ba8420d86f60764474828105f60764106837b2b66230c3f182810dde0b741c7816108d60744256974316fd12b6ad988c502c211ac43488290caa1c6412794bf031212b46b1943503fa4a4467f85d5073a18f433a86770832111415883f704ee17b42a49614895b56cc46287830caa163c31c92d70a3622042068cfe88d711d429385410a3d0e3e0ec820d06f656cc460925b11862164462878305021bbc16e8719017a0d7c309825504a649645048a0716fe5cf46b186d12a2e)) (q (ReplayFast.packedGroup 6 0x4c0e57a8c6d260636549f98c0306e21b5c39488af24864c04ae9d77117114c0e9f98c0305b20dc436b87131446287cb8d8d570e5222d498186ff0dfa34ccae98d86a79359e46ca8d090c824fcc601825d1446287c63686f524c6355c926826706ca1af436482e702c205d457a80312ee22e2432e837f2602329c4608d330ece4f246c9864f24824bf41e094b509160e6ab3cd24d0d7a4c0ab39c09500614fe69fc850ca91b18fca4656678dea31b23ffc6ab0d460df43ff92acaca3594439356658366026c0db556b8dca0b7cb78956aaca34cac1ae5619ac321d1a396c36f0e5957de9959378abd3079493952af8dda4abaac7c65f24cd46d632491b4ab13186421c557b8dd6563aab8c383061955be3ab8b10aabb199c1e387f7034e110aa63d4c70589552e1d793bb8bb220ca95bd2b72621227e45b88b510ea216444f831d27751fa6a9187e9251154b62ec9588aa3f490c980550f84124662a82c661087153ee65c94e381f2318aa63c0f9190153161fd93caa95b337407c8c86a95303e46224831828e036441854a58d661abcaae54a181f22aa2a49c46d08de1d7aa48d427064551b63749717292255caa2ed4650589512e1be873ea8930dbc57a5447a362402c1469188a88b2cfc1bd8b52a8570ac415554198a9210eaa08c32d075e50aa9eec37b18c14dee1bd8c6ca6df0ad42258678a4731bd463051a18caa1cfa782c5d71289369607a813f1e09118e37a846299b30dfc93d4cd7880a149266ac63b25f5334e31d8a730bb64bec14592d899930f0426f4cbf8dd618ec2ed959a94e718ecb558a73257532ce09d9604994f14dc8d0889099331ba4a569716985b176c2eb8da485ff1f7c17f4bcbae2e11249274b4f8cd610e255bc3e5079126c61679702935f190c351869926f64bba4d6d2d328da1cf442786a32ec526ae1f8967291eb19549e544bb880a27ca162c4bb28320b143a984ba858b326425d82c5194e23d442e92eb273a26aa47accd3097623d44d5d75d196523d664c8449058a329c29888f50ad1221e29a86f325fd12ee66b84bb197e0b14653888711eb138c66a48e58dae5122443ccd7097632fc4728cd9058a329c3798535135e26ac47a85690ad6111406c8887114222bc9fa8cd50d9e1c2438687290baa0f74119814517960dc498f488799ae12ec65f88e519b20b1465386f30a6a4c3492187390c1a19744438b4f1a5632ca47ad41127cd239666b88f50c76239247acc2d19aa1b3c1628ca70dda12ec65f84e3257622d442c87090e1a175419a874d19a655cc5e548e58e9a334a25dc4bb0e9e336228ec4750a4e1472406c6f327d117e629b938e89770b146539259196614dc64c939719a90b1616285f919ae12ec669855726de336465f8cd519321b3c31d8c2d0892506c45b927b10d20dfc33c8675169e0ac42ea85df018a0a94ad58cc924f21b842d944bb897630b437a86610ab20b144d689b111ca23049808739169e031491c82c92e4a4ed4152880d0422116c9ba8cbf0a6632ca472c5f919ae1d9c66a86cf273632622fcc75319a617e464c863d080a32cc1fb8c2d0aae336437a82c511ca4f7465f48e58c7a14cc2248739118a2304463882925d61da420b850d0ada060455b45f999a630b42ac855719b20b142fc8cb319aa1b743279453169e4c041bf88c5105221a43aa8cbf19325d6447a8cc884c30984472536f99a64dbc66b45138dd214cc289542982b602141f283ef087550663aa8cbea6df18ec9b753dd8eaa4dbe66b936f169e4f74a08c6cf19a94f762ab8cd90a8a1c5416289ad13624aec457930d03a2496465980c50cde5da40db8c9902c204bc1fd850f0d4e4bb412582ab273e115c9d2c3bd08754dbe66b8cd50aae33649b7930118594dbe36793dc858b0b1466986550cae3364b628b4e858b0b145a7865d09771d3466c42c58ca226b44d880c526de0b149d28cb30e3e101469595c126ea098425d93b4a74b4dbc28193a527fb009c015817ca74b0b1406286510432096415742c5818a19441629454a6eb03142ac84051a260f04919536f8ca226b44d892398ab2031416482ab054a06e40ef826524721e229b6c0c508790a7e11b81df053e08529a7c79f0f8e54129a0c3eb0086013c07082d4a647149cb2c858d2643054c94552d7899210ea93ad275264d4ad603c811e906b1c5c9ce8469106921061e88840a563098c99052818baa49ceaa0936f27e9497e1eb83db0921491e23a9340a35303cc05a516f87f622026b1c18b2ccd357e29992b08a3f191428f4d5d8e3e511a6a8c6f12dfd34ae2a9969c83bb07749fe4d25a5020214027843a8537195c14d4d17809654b2228c56508a10d0636b834099ff0afcbbb4cf780f61802238c5d908e24eea605c64f24812c062ec8da295fb23cc9a7971c912f0b74b9988f28c27212c42888972582184c1ae4a6b83be0872504c4050aaa1472503c5db0bb2302a4fbc65f059e1a5a4fac64b2d8527ce062923293b7496c4418ba492934cac47949458ca619d248bc379165924562ef8b028f9f08243e7950e91fb0e742ea93a091e70b749ba48858b1e5284ab9480581e6531a400c24f06ad1fde380916e8ec717e4302c61f248116966c785331ae111c6aa5977a87f31754222879886ef0e4c1d642818dc25692077c0bf01dd0836330843c840f03140d741d98892) (q (ReplayFast.packedGroup 6 0x132c1e452e1abe639ea951c6570ca62e7a941c0c1087d398e32986d525b136de2cc8db69b7314c46b24db79b6e177c2eb8db29b6f165c2cc96031b4d36ae74b8e631cfd367e75285a31e51365608292a28b831bac36885d9278a17026c9c3f11a65363660f8c0f0bb230526c3cb15160617645854d7f8dca5bc4a274d6f96162c542ed8b109a8b034409f818b0381349e2a284d69a370fbc99c480b8c32202a392c7252649336e23493f69987190c36785db10924e6a65fc6af0d661072642c6cf197d305e975876725de1a749cd4c0380de01ac28046658cca1bf4b5a4ba187ca0fbc21c4483aa62344c2414b8986e222f2586c2df2b2d147628e85350a6e355228ecd310a66349a0b7c51d0c5618cc30f84f30a4e11ec0b74a4f8c9a07d4a75441d80a2015426f416f883a127c24e86e102dd1d763ae9372883b13cc38f95a32646107426b416f89e605bc23d839501020f8494594a5093d2936378820926020dfc46288c310ea1f8ca088d50914b05e4b2a86bd0d925862211c0b10c92025a20ec423083a18d22d5c30327990ff602a85aa85e75adc1c442c785e6336c1638d6f149e29345c483fc8e67193c3994681a3de3f1c0c8907e85e71a0458682f31b720b1c6b7840524c20584452468185e61a02586cb0d17130b1c2a98d6e961b0bcc6dc8b891a8a14d45d08db7161a0dbc6bf8c0297430b1ca058d6e914b514c5d080bd19091a064748b8885e71a040b082f28d030b1c6b785510aae1a0244bc47b080a5572340c66b058e35bc20297711742093c642837925c2220c3fd87d110ea1a0494a8daa8d03196c104829d0b8602ccb7342f3858e35bc17984050a4a1aecb7742f3858e15446b742c7858e1d2c6db868119b60bcc42788b9161a50949f98c168d030bcc42788b9161a0dbc45242f3858e2e24340853105e51a063408cc319b51a061638b89161a05942ab95d71a890b1e44b8b0d058e336c0b28b891b7214cc3404897858e336c5c48db90a66213c463932d19090b1e1638b891b7214cc44b88c125d6330eb4e8680858f36e41638ba106fe3212163ca4f149a098c66193af04ce0d9435e86c705ce05d40188db9190a50dc5c48533058e230497586818a1a0fec68d42c784c61c845c48db90a66157c5278a4d264a1ce46d5865125924bf41e182c726da1a042e64cc382c24c4a636c2d908d21bda601cdb9112e1f4c4524b8983262e2458646a58cba1a92288c6f30a212e266368c0324b235bc6618cdb02ca0dbc5c48d7f86f632125c4ccc319b65dc45d0824f17120d6a661ccc304c6293c5269313275e099c0b881750062100c96485490cde0314942844305860f0c9224cc398da330c6014d578c9e0974a42873299872e84642837f0cba1bd492c8d6f19861b5436b8d9f182e0b7c5278a4d25320d8c133863304d24fc40b08171194e00c46a283c107520e6a661cba1190a4c0446087672736346a636c74f1b71300e3aa8db697134cac452c8a50e552bd61b8876c943f062c7dc48a58c86346a44bc86119090bce2ab8d4483270bcc6ab81932eba364a39dc3e30791064eae98af50326330c1b78b890e5622bc51f8a1e88171b9438f862b08165af220dc71f2d7e14921aac6f9112d0bce1798d9306aa1d4c6c643558e76365432a81931986300c1aa8af502ca229463643558e7636540c98cc30c1218541aa841a9807064c6618c03049e574a601c19319861cec6014d098b321c041e386670fee1b2c2e981072b5122fe20380c108851eae2c796f68e770bcc3a58d928cdb1a9c34d86a10d5222fa20dc7ab109e064c661850f0d4e53fcae942f39a121cec0c98cc3289219b41798469083519b60c98cc30f56213c34e974915e9106e0c98cc30cda527c63644158836181c20a4d338b32165c2fe4c039b2a19549418c6c8e771cec5c4c6431a111cee0c98cc328921cea510d51f115d1cee6ca819319864dec6ca8193198628843078c6d0e76288e96088bb0e5528866ca8a21115e490cb3392ce8d4b1a94511869f2979288e96786990d49288657a81932a86330a50ec37b0c6d1eae0c98cc3143a364ca2487aa943f23cc63647ab8f56363450e8d930c7655b250ec74b1b2a064c661937b0e9636543d58d8d118e599c96848bd8c761c9a406c6f52b051eae3a98d930e9a365446387fd0326330c63682dd0dea0deca2495828cdb064c6618c6d06f2574a1c8c2590cd90cce204839a866311a429b880c85e7155c6994193a606364c0c98c6d0e9636541bf95d283274f246bf93031b2619349f98c0304ba1c845118a1f1442287445e874b0ea631b46ca8d8d05b20cc419987150dea195496888c5118621d443487e3281e0bcc684863d03260ac415f867904ce0d845c4844708960b9c3b2947f1032361c10494311aa20cb41c884b72ce9064eb4e88bd27e6300ca0782f12606364c3a98d8d0e96365463686f525a223043d5832f15ea097493780a32d26064aa07d40f2d3b058491b540fa79235fc636864d04ba1c845118a1f2d3a0b2c133836105ce51fc6c382bf042a503c5c4569da606364c45e87531b1a1d2c6ca8c6d0dea4b4446087ab065e2bd412e926f0146065cb49c1bb071122f69818d9304ba0d8417382d718da099c9e48d7f0c9a1c845118a1f0e961d4c6ca8d8d0dea4b4446187e3064e5cd45c4820928fe361a336c66d1179) (ReplayFast.packedGroup 6 0x375c13783b79df61a44750439987961f5a15dca4b0f3a00dc759804b0576390c09b94a51b261dbc1cc94e91e490e6675982bb1c861e746c9839910360fbc1f183f11e4e3c8c79684b30b7a0edaa74c0db01b23b24a5ec3811d0d0e6675982bb1c861e7435c86c70d7e166435894e91e4e57941cc8f23297a53caa74ceb30576390c3ce815d29d2129ca428f2b0ae61402a74c0f3026e049ca5ec3251e21364e72185990b360f2c3eb8d931e5a0f4c79183c9094e226a6c9c2471b251f1e1e586b90d8e1afc2cc86b11e4e0f44af287c68faf165c2cc87d685770aec78847d7ac9a200a15dceb305760a2c1c18ec885773acc3eb83831d92088ca5e8f2501b60aeca61c5970b3219c433985f71e5952f675983831d92088c02580370b3249f47968edb29861dbc06b94bca98704fca5ec3851d0d529611182271d923a647965485894e16642cd84b109723c9c55b8f22a893012c113876ea6f737dc15794c329d2044a9bcc3871d0d4d3e05d934f0f0d3b6e1e5944907a63ab69818f229d531b1c35883110fe53a662cb859908a938d618e8f109a8b3bec0c780a68f8f0e6479142af8c4618b43e382af28220aaa3e3cdf71e22387c04480c91c6a1e1c3e380130b32167410e8eb31a8a390c07b80f3064a39ac711820b044a0884770886f1d4135166fb8f111c3e02240648e3526ae1ebc3c387c701e2028c0288d451cd64e4c07a803f1c4535160288f110d72188c0d4819b1e561d1c74381551d3200fc6a28e229d3316642ce821d1d66004cae08e9906f629a40c78efa9d33082c59a80610a66072270fc5990b3a0a0c14a8e1e9c6b16642ce80b92c860a0c70fc21d1d6526767798ea705de3c3a4a7c0cb01ae37c2481c5d90bae0b1a154c17f263d05564818e1f0552055436385990b3a4934bb8821d122e26745ab94bd1d560c7c71a8ea9129e3a641778eac933b0aa470f977106f23b6c48186c7249a245c0018bab06da165c4ce9379116a21644e18ba89db75dc49bd499d99a20de45cb4903a90a16642ce821d0c5a0aa494c8e1f133a0c7418f8e35294a01444a78ea912063ab2754cea9055205541478def03420e224a7c1e50006387c15485970b320b3c4a7837919ca0b146688cdf0daa218a4cec599290a167410e81551d5618b415492991c3e53ac001899d1db5529635881550d8e0c3aa42c1550c4618b436385990d620afc1539279061d3b66779831d1d81387e0018ed91c3e0b3c6444e1f9db2387c2cc8c83290a2d0c32d859718f6323c31f82b102aa1b1c35885d70cee223444588170ece55049bc81e5061e4f22a42c2bf1db31664641859718f632342ec94a5290a3b6415486230c5a0a9c760828b1685529693c955ca90b165c2cc94852c66323aa42c5d529492c062cb85990eae17da154c597055231ec5808c8f0b32320c64685d9290a1154a52d4a52abb18b4a8fc61b04f152962cb95e918f552162cc82a91906165c63d85d91e4150462cc859d046e086274fce9f1d014a8e01f859d0b36026c07f80309deb16642ce823b04310aa61548ef490031ebc0e042a9855220043638b0125464ebc9e2d32318422f4c1b78a94a6474c8c1b8836b19c94c8e58b836d157d4a8e5d58b2d06e229f2154c80102aa1b1c358830f0552240a940c6230c5a5d82481c5990d620554363830f24f20794311862d000607dc4a7890306d25d844ce4eafa5021a5a4cecbab16ae0dbc53e494f8006165c2cc82b1057e0b3c5cb8bab174a529431f92a313390aa62cc92790c4618b4027894f057e0aa274fd5d11cf92676b1f9540900316642ce8283043a26744008599058a387e31686c706c12c062cc85970ea62c042fb8f209003387c00188009c3f16642ce8283043a26761048eae816f023c05b87ae90030b742cc85971b3a36d44ce95f7100126762cc836f161505562cb859914965044a8f9323278a0de477a8eaf133a0d240aa95bd1b1a387c17b8e9ea78b504431183830c5a292c153937b8b2e16645cf8b970bb22ea2991d4110d8e18b41b085970b32334416285d919c52676a8f86c70c5a0d84311838314960a9c2cc948529d63bd4a088b010b32188c1c1862d14960a9c3638361290a547c10494bd133a4dec30d86970ea636d41b68c15278a1164991551fa822165c2cc8c7b1906176464654eb86f252f2a42d4110c460e0c3168a4b054e165c2cc8b9f172e1764a4254bd858a08245ab54118d8e18b41b086230706292c153838526f616647608f0f1db23a5c790899d05162d5c5a1894d06a20c9473c8e55020a4b7c04a941114f952962cb8599173e2e942eb8b96a90b36cc64682091751513ea428f2e9b6f513c7444b019b6e165c2cc82c7160236baa4cd49907be0f7479c5499a9323d2aa4fc5970b365752a42cf430b7a3adaa27ce7d0b7a3a5a084c63f0daa04249fa544987b20f7c7934a4b8b321674ace42d18c3618b45078623010a0b443cc932304f126764ce8a4b0412253aa08c18f1bc5503e9708e96a7ef05c40ba92de922f245c5e953c9991e2f041b68c34a6f7166412385970bee17f49bd808107e60d2c36286b109420c1c9e2424587e60912704c18b03023822122c2451a654f16316861b059e09e29bdc5970b32091c1f685fca6db0fcc6995339846e4bc2996c07d00f634ca991c0410c5a186c13e81f701d20212981c5990b36)))) (q (q (ReplayFast.packedGroup 6 0x10a607e92de867f584c21e42af86a20c9454b412b855e3ca2093c68f0bed001e7948f2b000e388c093812b067e03fc24786df076e3c9c6eb8df70ac600d402380c91d0e0e14a3483871dc2066c1758f111d92052472187c7068b0c7cad6433f8d721b1436386b108360aba095cf2b024e04ac7938345000e388c35c86c50d8e1ac4157850308361b7c6eb83b7067e37da1dbc04f25450d1625384af02b23c8a19fcf2b2cc2215c29c42af800614b2110c62d0c3609fa0acc5990b361cea095c007091e388a093c1271e4a3cac0038e230ac20562093c0071c4608847438f250d721b140958e6b01fe123c79383db024e0cfc72184d9095a278c3c292a3055e375a19fc0071c4600fc311862b00a2365421f412b800e388c7928f2b007e05842478f27067e04ac41d93570f360edc721805101fa0d1496f8093010e52746fb43b781ee52140924345807e014407e81a127250cfe0038e230c5a186c09e81491c863b84b0f827f000e388c07e803f00a24b7c311862b012610fa110c0071c4608840a3815884433c9406c80071c4607243d9883f025605662478f2682573c9479580071c460f6c2759485024e03f472141279e56001c711803f0c4618aca428e4300a24a0c96f400d81b2001c7118597091e3c9c0a383db03921ecc3f6883f024e0bac0068ee1076e587c750962f0ee613ac110822d095e3acc79693171e45049e0038e232b46390ca4284ea801b051c2cc859d001a087c11282191d65003619f83450e0e3cb477a8e351d65001e0ac8ee10282049c003812b1d921f5c6eb803d0f6a10a4743960b01ae025436f8f25001a3cac2b28f11039256fc3d992df0fda041419f831f1c85003609380070852582c3eb8dd71d0e1b7c0958ec901ae056477087b5028206a472180f3001a045a214c7d71bae00f409581110c461b1431686c70b3216742cd87eb00a610a410e82ab01260684a4a47eb82563b240ac8ee11e221ed408886c70d623acc940828b063a0c4458c47d7824e001c0c88efa8853188c31685990b3a0674155821c8733160c743412b870e049c0038e87031a3bea093c1591dc20444117822b1d923aa4750400782563c940ac8ee10282001c72180f30f6a044c3ca800d0f7e1f5a006c0f300923c940ac8ee1028200dc2cc859b0f1e1e543cd931d0796200c1e78f230792129c09383211dea3aca003c12b1e4a05647708141006e0e6421487951c3e001c6fb80470ede1eec0068ea105ea1fac08947858b3a166c01e9672801b04ac7928e1f006e0e640ac8ee10282001c6fb80470ede1dec214879500a216742cd80410f0a0bac08980f1001a03d40188e6b012a029c6eb478582b204447548ec9008e3b840a080370b2e0c5caed8eb32c3a3cb2003c4290f2a01440ac8ee10282001c75080411b2a39ac07a87850225001e214879502563c9470f839902b23b840a0803705ea044c00380132685387e06d80d926f23b22214c12b1e4a1efc21487d781b6033c3eb8ec91bee3acc6c9c2370fb70a849784429806e04ac792839902b23b840a0931d00963acc0ac8ee10b2e10a418b8ea105ea2352214c1110d8e1664358927906250e661e583db079e3ab4793412b873239ac07a81591dc2050409582eb02261e5c3f881110d8e1ac4189859924f23acc6068f1082571f6c75083991cd603d40ac8ee102821ed408987970fe21e543df84290b3207bc9538eb3151a04ac77a8f2c82570564770814102551f6e1cc8e6b01ea056477081410f6a044c3cb87f10222165c75483171d923acc71a92888f6b05643c28ee08733056477083990f0b0bc477d439987323a1c36f8dd70f0a056477081410f6a37dc7888e1f26f51ed61cc819d1d0d1e1606983871d910e660ac8ee1028204441cc80d701a2032c7648dd71bee3aa401e804f084e365474d8f2b1c865214402439982b23b840a08399038110a62cb8599043e08cc1178f2d1d921a4c1f885fa8733056477087b30f6a1f6c15d8ea108520bac1cc442982b23b840888ea91d9208bc0a080370b2e576c18b8f2d1d6653f415b8f23051a10946fb439982b23b843d887910282046215dc7b10f221e120acc59907320aec76483851d0e04fc0ac8d930f6610a493e8f2c9b27035c0e0442985763b2411883851d0e035c09f83b7006e1e7c3b98edb1b250aee15d94bd02b305641cc818b0dbe375a15dc15905761e442148dd7007a02541378ea11df60bdc1c08e87027e044c07880f325be0144721442985761dec76f84291bee022405344298852056415d879107023a1c09f811301e6069c7214edf81a252f2214c2eb2b7a3a8417b8efa82b34eb474382bb0ef639ac0ac8dd7030a10a41c08ec88853034c76f41599cd60564a5243b78096530a0acc1591df603d415d8791030e044c17582f72b7a3a820acc159073203a401e82bb0f76050c09b8f271c860fbc94684291d6608fc1db54c394963acaa52ce87275b39ac15d8d458f2254621ccc2bb0f7600dc792839914963acc3eb8d451d920e14743813f1e22088c025828b29864eb26a2d4bd294a37dca748dd701120aec3dd8a4b1d661f5c3bd8d44a9d309bc7508a4b1d660aec3dd94e8a94b292c75982bb0f761f5ca5283b6a9d31a4477d54a5809e0aec3bd80412b7a09bc1758dd71df60644a6a8edf026e39ac6ca8e428faf3c9406d80d51d92) (q (ReplayFast.packedGroup 6 0x244434483111e2252642788047142e21142b38ddb2c2637ea278c0b7000e1264a4f831114663ce47148ddd01b2215c278876f1a8a451a519c0b7000e1264a4f8311037628cc2b3960d1bb6215cb099609228e384405ac0f5016928ce05b80070932527c18884f101b23844b098dda87db188c2cb861b0b3200dc6088e291d521c1c34b83ec942f244434485970b32011c4228707032628cc5228757120521166ee96131bf913c618880070ede019c3c8884509e238a46ee951910ae39c2488c62d0c3616642ce89110466089c50b8eaa9223087c2cc859d1de6089410c8ec08d131a2418880d1000e02dca4f94991222387c24c94db1c59387e1888007031612647164911816e0c4400389111c3e062c24c8e189c3f001ca4f89110d120c4406880351e225264517936b1dc5244634483111e22001c05b949f2932244470f84991c51387e18880d1006a001c2cb859b0e0e3acc24c933f009a3892488c6890622034401a8f11000e527ca4c818b145e387c383891126d1387e70f8f30945f165c2cd8eb28d130c447888007293e52642cc8f472bce28bcb0686891dd608cc70f8f3124fe1344a688e4a9c3f08cc188818b01a200d402694fd0ede1df43c894d329011a261888007293e579c517960d03163d1c06880351e22526402185671dce08cc3448e1f1e5e01343b787910c4618ac00b8e4700a2365421e4e1f8622001c2cc927f09a2534472346898622062c00380b7293e3d1c06880a3228e1a2479784331c3d1a2607a8688945f001c24c80b687db29044818a2e801f003c10540b78b2e166c00395d51e8a0c4479d80070b2e166c05b83ad079657740a383ed09d620fc3d98e231bbe063c7844e2381b2072a1f6c3111e76001c2cb859b016e0eb41f083ed0796020c7118f511cb208cc77685990b3a587c10c87ee9cb73724b0f8dce9cb357742cb859d1cb200d477a961f03fe373c1758707263139660a38e591e66201c06c95dd2b9e19c492b4e599e6612cc2578f4d0352393205bc311000e527c05b80d91e7502de0038e23000e527c311862b016e0edcadd87eb80aa10f205bc3111e4a186c794961f000e527c76d94990622577431187eb0d2e396405b81471e8902de311861b000e527c34b961f062202dc72d87ef2c2637b47938dee9cb7090caef4e59848616642ce8e791ce239640a3822d1e4e086472d4f2780723c9a3f5cedb0fd65882793c04b26d11fae003949f1db60c44aee95cf0fd510a602884288fd7001ca4f8311008616742cd8f4b0fd6051c02880fd1e4d3ca6003949f1db60c44aee80430b3a166c7888f291e5a46a479595cf00a203f473c8f278062024c79351a9800e527c31186c70c361ac434b8f3584de0c3a792cf251ce53ca61888edb1e52001ca4f95dd2b46047c79a8f2b1e5b3cb47394f2b9e56588279ac025293e188c316861b0d2e09bcab24f2d9e4a0c42795d5cf0fd70c4400385991caa1fac9a984a724fd3ca600385970b3602041d64f27816e3812792c1831e11171e2e382b69e47035c0688dcc9d6b01340258eb49e23051c77dc1451dd53bd601c80351b9102de18880b703853a769ac8f5e9c23036474e4c11806e00e470847eb9cf23d0c72a96870fb73d2ca598f368623001c3ed8edb062230440218ef509260e1c3f54ef58d7218ac362859900c606840ce81a509b249fc6eb83850d8e18b41b08ef515ba34a465581651ce53bd6afe8f509dbf39c473c87071cbd37d654d80f9155d30463ed8311000e0e1c02184990fd718b430d8ec904f90c4676d87db0fd6001c76f8dff0916527c6fe8de51c0a188c363861b0d620e1c1c28df506221a5c6f982f118213b8618f801c895b03dc2564edf893237fa76dcd17000d049e2cb8599024d1f6e00387eb1bd61f6c68bc59b0b2e0fb41d647dba93e1f6c24c8e908fb73a5c74583dd1c1a584c6e380d51db61f6c0a081431d024d0474747db8fb639ec6c98e7d00963a5c116803900861dbc3c88d17299a395a68bcd931cfa013c2ce859b013636540188e3301e2345c742c3251d093b6eb0987db0c5a186c13d4dab9d0a39ec6c98e7d01e2383471983252a463a0c3dc86908fb73a4474b87db1d02527c2458e8f0e0e36ac24c8ea89b57188c30d8dab0d2e0b1a3edce97293e3a2c11f95bd2c3e0bac7068e2f1d1e050cb0980371d060f74316861b1b8e09f406a819129aa51243ed8e7c9c5f165c2cd8e2e9d9316742cd804f012600c436286c70342067408745038a06064a759c3e107593ab631c96829d4329fc07c8a809d0f238c48980f911b939ae190801c9c8b04dc4024e4381124a5a71ac13723511a4e2cb85990d264b52711c6c50b2e166c35883ad07d6127a70ece1d030e06146e94e1d9b82062470e4e1fa93e010c311862b0d8a1b1c2cc805524fe4e4c21f849909a2043a6fbc6230c36040a6ebcf351bae12bc2588e449baf3cc425c8e4a8fd71fac05980070c4618aca4f843e90af165c2cd8095281a02c23c2c051020a1e123f5c007293e1faa3f6c6230c5610f23f5c0b3000e188c3158599087a156493f43998c4610fa006c3e52605001e79480070732001c006857f1e490036003855f0ae2003479547d78d721b14028805509b504ae027943c800f001c2a9812a8f8f1a54a8447b5851e4a5a39dc15707de140229cc74b0a59140e2cb85992bf5) (ReplayFast.packedGroup 6 0x44e6f080671b86044c00a8dc7019a37346e0805b033e37146e98e1d100a0bac17b87f31b91044e0678ddb019a373410b8de31bc200546e38dc101e6001c1c6805b00be12dc0cf8dc51c3a023c00b95030f1e1e543d3881502d60e8c2d0922e80cf370c00a8dc700ce129c25c84b31bc237742bb81131b7e033c39d8dda822700546e3811301fb376c06d80b5870e3732033c0671bb6036c6e68015070e371a033c0151b8e001c1c68dc300b6017c05a8dbf019a373410b8de301fa37840cf8dc501ee04943d0881d076a16f403340fd875e188c315852f088502d6003838d1b860edc6e2809381ee02da00ac05f000e034406580b5002a58a46df82171b26378c6e584251bb20e342de80931b8603f46e280f702260ed4a8a95f0822710946ec84b9084e378207ec007084a37641c683b7084e37046f084b92a22226a049c0d1002a02d4b1482171bc6032c6df8d931b9610946ec85bd0126013c6ca80fc8127001c2cb85990082024c51340fd802a034405a80cb1b7e364c6e59629042e378c2128dd90b7a18b436385991b8a374c1b482c506a23752049c5a31b91006600c8823291d005605a80d900b6001c1ce85990d6200f413780151c223a8c02780931b263bfc96f8eb701e203f42d18f4303d60c4473682af0852044c7138f130f2e0bdc3f888ad181a06b477394cf1e8d0c461378ea32b761a4471342af81b2005472380b51c22364c75b8eff0c5a1b1c736836903060abc78941eb81b2005405a826f1d4638446c98eb7009e00f404992df01e2016c3dc87bf0f2a044c72381eb1e25044e77f803d022503f606c80b504de00547518e111b263adc027803d01264b7c0788eff00b63c4c07e87b90f7e1e540f58e4702271e14214962b1c4e0bdc08941eb80b60c94a9140fd83aa01740f54015800e032c00a80fd1bf20e3405a82171c0a09bc6f685a3007a017c063831100a20eb41f78151010a0e8c11b880f1bde2064a4743ad807a005405a826f019637b407e831100a237e400382171c0a017c063839d0d8a1ac41d683ed1bde08dc042814b088237921f6c007071a168cb1b948e875b005405a826f019637b407e8df9000e085c702845708b20eb45258def291e206c3dd883c875b032c00a8dfd000e02d410b8e050b2e09bc6f685a31be6140c38381bf15fd0c460658df9000e02d410b8e050b461ae436285971bce0c441f784571bfa136c2598d2f037e2b5a188c0cb1bce001c05a82171c0a168c2cb8599062237f4af284b31a7216f4a088dee8623032c6f380070b4602d402e80c70b2e1664a088def291e16f44108a290f920b54a648df2816f016c02f80b681fb02d406580150d721b140ac83e3084237fc07e84d90af21a54ae440fd819602d400a8007042e38141378ded0b4605641f184211c06129c02d805f00ba0e7436286b1260637f42b184a109d6052c07e811f10860bac3e081ee842f0fc434940b7ac4a049205ac0d701b2253c7918ecd002b024ca5c4007800e38bc00a4067a822372a030c62b0c461faa00ac0071a2e0fb400a80611e96089c5258eba80c300541f680b7002a019c11380b507da001ca4f8311042e3adc2b38060842f292c1f641cb8c5a186c13e406180c201745258e131b961fbcade82eb2d51019e05a801500c201741f68007293e0c44af38e2d00ce56f41758f0f031a072cb538de283970fb400a80b780ce09bc525882e816b00541f6961f00cf292c3f74015800e02dc24c80151c520c4410b83ed0d1228bc003949f1e720364a4c80b51ce2019c42b8ddc80cf00541888007293e085c7148f3901b21a2401b8f4b1e6253f43d981cb002a001c05b949f29320c442cc8f4700ce37741d6927f09a2126472594d12c190eb61f68067002a3774003949f293228bc1888007016e527c7a38f3901b2126410b960d29a202d472581a9228d019e1888007016e527c00a8f3901b20fb4a4c85970b36126410b960d075a01f41f08a2f016a532c8a34015800e527c1888845062213c42b383ed000e02dca4f94990d1228bc0a385970b36244401b876f00ce1e4441183ad00fa285c05a9147002a532c6ed40159e5e062ca4094d10232005472382eb076a549ca274911862213c400380b7293e1264b0644f187da001c05b949f29321a2451784f10622051c19784991222291451987730eea1ecc6088e251b82381c2578e2b035238240e14c11945e051c1978a33267e1dd405a8d451822062c6ec84b3095e370c0d48de09a8b37147048c11ab9e1d5caff4a45800e527c344833f8c4618ac19f41cb8316072a519c037007200d472d8dc0945f292c75a4a178622051c003949f1e5e013425784b31e7e391c0d48e6d016a126471340b582fe02d2488c007293e0c44422c0c71c225844b144689945e001a278c0070b2e166c7598311028e001c05b949f2bce13c46f18e1f1e860364a4c8f37009a00d49b444f19e6e01341888007016e527c7a180d92bce051ca4c84991c5a00dc27843ed800e02dca4f94990622165c2cd8f1112221a241f68f4b1e86378caf380d9093238b41d6803707c23cdc02684f18eea1dbc3ed87910f0a546473c43ed800e02dc488868906223c44a4f94990b2e166c24c83ed1dd63b9c6e78e190ace036401b83ad07c23b8c02687750ede12cc3c88e392a321e1472f43ed800e02dca4f849907da))) (q (ReplayFast.packedGroup 6 0xe8c31d86550ce25dc401989351406232c21a83ad0dd2129c33b86750e121c2c15982b5088e05243ba45b787621b842db88af248622d442c83a32ee24c0449c9507128116de1d18655298a0ec437086b30d5e22dc43a897909e6242c2a184d5075e265c4c493bb131d0ec6457924307461954bb885b9076110d6457924307461954bb88434876316841d88435926a278498085c6876322bc92183a30caa5dc4a628931260225e21d1c76f0762258436b83a3273622bc9219771127a4c044c943b1aee21dbc49e865d07461b941d885b90b4227aca6289fc87631dbc16386cf0dd21b94bb8893d0cba0e8c39a8041008628649cd8435115e175492185b70e7228ac29a83b087475dc401e80410d262744496895307460df43cb43a38746272431f9771125a00f4020945f0f2f224c4d0478584ba283a349c76f0d251a9612786a48edf00f402088988d271a4c4c94741807e010437292688d271b9401f803d00821a4c07c9269113226ca349c03d008222641634691a5fe1a263e992bc8bf704cc0db45cb8caa19da2e4c0491c69171e379873921a214d44be9259130116e601f804308e613cc25045a1807e010c23a85270945162e32a94c48a571b4401f8043093a149c29589c113b2336c31f92bb137e22dc23988750942242c2a186af139a552c26a4577894211d42964503866a0b6417c44f180924e9a268c54d112e498225bc52f042f0ebc100821685930b2496444418d464bfa21ac6e9007e010c367941b116a22bc42c930d0e124abc27084a108ce11d4239976313c10fb62999716876317542ef85d913d65194a9b43ad93fa177c4fc43a38082010c37086450b710dde23a803f00861b741bb43818b1e4d6a188c74f2d9a01cc01f804300ee1abc18843778a52128a188c6bb0dfe140425042d58c864ea2157d10b05ee448a151c6af0d76128a14fc22d07b25342139d5b70a1509c682496b921a909ae7b4903f030240ba10bc0c50f124a12107c9a9014e26e20f5c6d12a5905ae4df8537138104ae01f804309e61272053c6db13e900260b58f7f014e012c85490c70c92193410790cf02560f8c0f590cb0012274a095c0a70c9a011c7ef90c706ee431409590c7009642a405386490c9a083c867816b1efe002420889d282d7029c0238fdf009642a48638425219609d4324864d213e083c867800902d628b2107c23b07ce17242fd41eb87c60f848658411218907a62e381c882d7168c862815987c20dda095c4252195029e0238fdf009642a48638e531ca2029cb1681df02560852004c0090ce642b2095d0c7009642a409585c9219e394c0238fdf014e0f1c2e58e512c5a092c21a8425219608dc85686970ce624fc4f689950df60564a208a5482b3011c025837f0cba0a7495587408257431c02590a9014e394c0238fdf1ca229acb1640a7808e3f7c02590a9218e394c72882a32c59015e0b882e72b61002602590a9008e3f7c7288e53218e002414f962c801300241c190b4801309cc7bf90bd008e3f7c002805700b200243de877d014e063c1c390968013431c0048e531ca20564b16826b02550566138812ba17a427c17781e8824b0a3415b4113a552515410a40fd8272544a063c487092a1b2a033d4a11625017e17a907880331be43e54013802a006471980131c8e036c1c38e368027017c00986b90d8a1b1c35880670dbe000c29685530835019e00c8e4c80bf005400c8e330026162c72380cf2c26379a00cc01900be162c003839d00ce1ac436284a30032031c02f80130b0e03f402a8425098a56ec0dc40fd8d721b142ac84de81e70c84b3540c780ce024e003839d0d8a1ac424d40678006017c00986c50dbe52dc296405f80be0e1c00c405f80be0064009803d1d92024a02fc0190026019c06395f900bd02de34b80b58e8e1d6202fc1530d8e1ac402f811f1e6a024a033c0190026019c02f838101273b0c6f880cf1d99019e00980c72bf10066009801500323a2c06796131bd5006600a80b51cae03dc0098067002a395c009805f1bd603340478e7f04de085c73d94110126001c00a8e89071a3a5c02b803b1cfa075400c40b5802a004c05a86df1d1502d6009801500b6033c06d8deb1cfe017c1db826f1b55024e21081b080cf0094a5c405f807a16742cd812a8027019c06980b5016e57940ac80131d9638dc0698ecf0966001c1c680c91be201741db80931cb90176003839d0d8a1ac42504013802a03cc0099411070238cc7428e7c802703cc03380c9002a004c6c983811bd5004e07980b7042e02d4af28159002a016c02f805d000e03f41c08e8f1cfa36dc744838d09660ed4aad88210026083a07ec0f3002a0e0471940f3816e085c05a95e502b20054a0880f3070e3a042cc8e8f1d2e36dc3838c7e81e750441c38e9e816f02dc03340b580ce02d405bc0d5002a3a2c06983871d9902d600380b500ce034c0648df1084a3b2c1c68e3700be109c76a84b9076258ec40d80a50f223b4400b848f1c2902d61c3806701a6032400a8deb1cfe109c2128015042e364c6db8e971d12013c71983ef018e001c1ce86b90d8a165c2cc8e9509be12e469c89e725c20b5411e8ea902ae346a033c0671bb200546e380b71b7e033405a40b7802a371c21280fc80cf370c0338dc101e6044c25c8007071a02da089c0151b8e378408981a51b7d) (q (ReplayFast.packedGroup 6 0xdbc4af93f3058905ee0bd89cb12ce27ec31d803500761cac45b8829082a112492c8a1082f7272c4b389fb007200ec4b582c504ba24041b8895f02120b7c512817b0c9a559a4b3c67112ce0b1431d803500760fec20c882510524c3445b939b0d3a1b5c287895f12f30584a174967947618ec4b58a2312cd25ae1b7890092cf1fa4bb8893a92cb0fec39592db08311fa6479898c885304ec18f87e8806700cc21449618066346a4aec0331b29255601993f6881700cc20543fd80660ff2241c0330905254e019937492a300cca14494f80663492447c033111d253601996ca873f00cc1cf49478066344a4a0c0332e3524fe019969a927b00ccb18493980664ba2230c03308c113b601984ec8b8b00cc2e2493580665702498c0332a8924b601993f0924f00cca3f4923806652d248ec033292d2446019947288ff00cc23f490f80664e7a484c033272523ee01992be85a700cc169436780660d9a473c03325f911e6019847891af00cc96f48ab806622aa466c033251900c60198030810b00cc04248cb80661924aa248ad8cba20f244fd44506fe0df461848978d8a5df4003477993861de445048938c7e1b449fa889f25f5215e01986c305ce0b9412e888e908b0ab4a7641238276048a418c3db10611f3e32d87ce908706348704125819a049207ec0f701f914f616f8d7e82df14f40b7483d8de6329a41ac5331359075602581d490371b5440d46178ab2185a417c7212561208e36b8b888fff19743ff47858d9e29ca1aac37906a903d607a878480ef101c03b44bb8aa612ea23ec47d2e810e9637283a4861f1b9418743158dca0c52004c0490011207616795248c131824b514451827e1142235c2592c010d06389834083ab0754235481b8e26508a0e3c717038d205601795f4901f1b4c9eb48058da2562a3f7c6d7235d1de636987788fd71b4c82f47cb8da255523bec6e92a3902a636994e6807f1b94ac240118a664fa2005c41100161df40548005002200fa3e4c36f26c90d5e3b3925b05b654e430483568f8f28849cd47c184021a4a3dfc7012d691eeeb8b937d0a351ee6b4c86748f4f186430f843c8f43088c9d981248f2f051c0a2870c8f0b061c71f43138dca0c4a154c03701ae0aa23b7c03313551db60658e9c857705040c582bb25391d0631c863b18f11a9639082df27991a4e062866f2781185e019866f0e020f1c2e989f3117e084c97e847f0262137a300c6e90de235a22e3c3ef0f8d16e637684e32ae516de42c87e30dde0cd44e183270baa51422dac22307b6052406d87748687089419083432cd204a22d0c28f051a4652295d0031ff20a2c80a43b18c9209f413b862903ca3aba188c449273a14c4986885b2ed90a5e014802d02f9030e09e813b23c9029e37282e3062901de13280c3014101063fe92c1109e22ec28786070e5500fe01d841107aa4f1a01ec6190c5209fa019c03d0066010401f830c80eb1b3c96c407391e64cac92440718d9e0b1a01ec03d00820e0c13b403380665dc4188894d00e226f412780a714c60a5c1b682db0ede294c31d891d2a7222bc51f835d02c2059491e8a0c80e30ec4019876f0622294cbb8894d0cae0a5c039807100ea01dc52e825d141e266c32688d7147110d631d840d86f2517a1bbc6d32cbd0a5e019831112d50a1e234850e814f1d2c053420f8dda20d2053c0a7006628dc52e86d10ea6294c2ef86392ee2253432b807500ee180401f837712d659bc15883830cee223440b85a700bf017c8ea82f720d9010e38b86168067010c019837712ca193c507825d136e083c1b5890e841f0a1c02180330c9e283c12e89b706fa029c518876f058e18e4314824b2cde0ac41bb89650cba0eb444e86e70de21fec14b8a428067010c019864f0f0900ce1bb820f00660ec6158966e841f1ba43b78287136625841d6836b121100ce02180a70dd20ddc14380330762083c4ae83ad06d623ea1d8c0750ede01dc02180a70c021ba4143865d007e1b4431c85df2a2e19dca78837d111a254440b805f0b4d010e01980430e820ec2021c03312ce00cc52c86d30ede294414380410086103451a864d0b6a17549eb8998881b1b4c01994e713310ec64cc89b901f229621d6c2db297d0e8e28c817c850f0a1c1bbc03f008255c4b374287aee200cc4a382870ea624f2143d771124600cc4a380a712721c54039807100ea01dc32a86390c9e2334143977100e201dc03a8073119a193c1bb8935014e24e42c78a0f125a092c12e8617124d0a1ebb8836b141e0974493405f85de017a0b5c36d02570df4352403380660e8c3388723260d00ce09585a10b7200cc1d1863b0caa239c4e089bf02d6211c379876d02ca0dc44d0874112a504ae01986e1025612344eb852b139104ae92c8033074600fc021849d025613840b589d70dc251b44e44033874600cc14386cd25790a1e01983a30caa168414394c5257a1b3c50142878b724e6c36789ee80670e8c457924300661b3434c86d70b72168496883ad06fa0ec44d2874112a900ce01986e10c9a5b0a019c033115e490c14385b90b420eb4980897907630e8c98086550b8d0eb61d186552ee224c4a628934850f22bc92188b710d21e0c1d1863b0caa1c54bb886e5124625744b285df0a3656cc33b8675081a0a1c3d540338abe0ec437085b724b222d442c88b710d2) (ReplayFast.packedGroup 6 0x1b2c9f1817c9443280c50f8fa105ee3dca50fc191031e412a22ec45d08ae021250cca190a6614d45f24a1997e614dc5f349d7980e2ff42988bf0904f209c7c8912d03224102413c827031a275a50bc1a50f4d284654f8a0f86fe29a2506cbcd06f62eea501cfc120ee062c89b49fd95da2ac41bd8a9c93f70dec53f49f9922e2eb24fac37f185d27ce06295aa93df00ec01c80351f3d27ae4f58cc718e20de45c649eb93d62d2c1bf8c2893d70df41bd8b3693cf059491f49d98dea0c9a184c1651331006e00d830902f926966158209169925be33095a092db1124a4443ad86d60eb24b4d16323960bd48374827943e41ba40ac3fb0c7a11244d2850c8957093c1be835a8817102420542ff8d96126c1ce800684af1bb4439885928b616fc2558708811b095c3a99427011a148c3a5871b18ca32245a1875518e2311c4f68c8d0c7a195c16f81550622315c9ca86a50dce320c2ed8675111a274c3f48c7a84af023417f874b178102363aa82ff0a461d2c4ec89e727e62ff460387531836493435e831117e211cc224896912da25bc4ea8267069a09741b2816102ea00c41c5808d182a24f412b8b2d102a195c1ce83a91d5a303a12bc96f0c2d023631e83fb0e2e164432985db0cea2234445887325d6209c43f971d2d56593c20b808d03ae11bc12b49e7a7e60bfc3a58c1e93b34fcc17f874b17c52756173817106c5274e368881710b2169c38581e5065e0c3a3bbc2f9031a0bf236cc25d24dd0bfe36c86db0ea61d5432582eb0a461d2c13389d513b20ac41c18387246e4934b9a82cd103a058416b89cb299607943bb82ff13d627b419a89e71f5e45e48e5912303160c944e995a3215d27b66448c47089231c24f3c2eb066a279c4f68fb11f1a0c940c68f7b2b463d9a4f6c191031e40f489295a3064a42324f3cfa3031e444a17fc6d305fe279c5768aab16222b44191871707f60cd431e865722fa475c7728679052256ba4f3c9e7066a31946448c4716861c5c1fd863d0cae19e444592eb104e593cb5786a7031e21fc89d8291222d279e7da818f224d1ddea84806f13cd0bfe78091eb1dfa3eec8c289e1226231946448c4715562d0c1fd863d0316195c14882ff0eed276612e82eb13b20d924f5caf91622112456849d585d609741b289d513b349bca65971305e527563a586d91a421d540c986db0ea60b1c224864b162a09741b2836105ce32342918d7707f6528c530826703da0bac38d8383070e27644f389e113d6275424c928b0b62020449392a093d70bc40c6912693cf0c4c2e2950907564e824f0d1cd23d60c748c249d9924e15f24eac2b1191a348431e8b152e6a0b344e58ba92996195c4ea89d70cf20c7414888891c2e4bb24ebd041031e3daa4ead039031e3d8a4e9d06f20ca0c7482b4863866a1bbc38647cb82ea00c233ec63d089219f236cc2eb0a461d2c32786d91aca369c63d86d3066a34443aa881d1b061d4cb9a83171b462e5c188965f1a7a4bd46ce46d985d61b643e588630ea60b1a431c74b0c9e3484b9a8ba9103a07943aa81930c8232342918d7704ba112432b88631b66274c41488692d5e19e405182b124dd274e18b81931a4221349ce92f51a991f2e3a587cb13a61d4c64449d3903a07943a586d90c9e18e42ef85a7102e22343aa8c712e6a311c5a184490cae19d23e5c7cb03ca2076327825d13a91f2e37783350f96207419a82d90db2193c12e82eb13a62756b20923693a70c5c2c7874b0eaa1d4c68e8d91041e11c46a492f51b5d20763778335103a0794291874b0ea6274a40ec5230e9620749728d7305620afc8978b8093a71f2c6b9486d90da105a4e8c717258927360bc836693974bcc10a452388ea14a4aca861f02f2148a4e4c52929ed0c4e0409402848f09041238312928b18f422489449383190cabc939c937f1a2444349bdaefe127a4dcc6590caa50e24dbd3911c7619fc2e94917922e0dec1bf8b1a9367090c11f8276935b0c3c1708214935704f41e884b309d526a637485330e7126962b681812d5d0d5e1b683569343036438687090f2e4fea305c60d0c165c324cdc61f0c4e025cb454781acf610443c0499990c214cc9f0473f8a66218439e873f109e51ba4cbc16111212656111934e932710142a686df2c29263e1be947c931b08f418748618a66231c8d0886128ee0b1a430c75310c10d7e16e816506bd218629988c728ee22e443049898d560d62430c73d0e7e218434c86032576322a4c0c1492c0925f60b287c88a7f0fec29f939a817f02fc0e781b692f31b74250496b87e211924b3d39d02ca46aa4b2c1cf039a02124b1c71722dd257e1d4811b006100be017893b88f20e6a480c03500763f347d987071f9520963218900869f05ec3a78a5b0eaa295c2c8865913aa190c4af88251052490c45b92f912764c34321871307f64e6c976872b0d3a1b5c1a7850f12c625e44da495f920224ee92c8a00920300d401d947882f724044fd817b2eba291a480c901058a05ec523874b0eaa1d4c5248a41142228ec299971711861f7c5208039006e26349f9895f0da60b64bbc490182f6291c3a58a49148203e44c647e98c9a0974a1781fd2c8105ee01a803b1202272c321817b12ca27ea0bdc90102f628ec01d80070e3e10144b388af147e4a3ca8682c50fd224ea4b3c9cb0c861cac480c90106e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x99c3aa864b0b2e20a4434896304960cec0bd824d04a25bac5b5425184ce192c2cb8721275e19a435e82e70c6a5ad4473424d8896111c31e86e906fe4c0446187e310b20e3c09e824d0bd20acc2e5424d849a0944304803b24d504f619c813c82f71ba45ff817b1426285419a8793170a0dfc980880f04a2093446185e90eb61f8c42c8765027b0ca409e870c867721a443a844b0c7a5c742ed96ab0b7e597411196750efe2082148c28308d21a9c34e829b011a195440a86e904ce1d543258597176a260c4bf8c3b18960fec31e83ff166e5bac6348291088e112c19d88a910ea21a44b196ab050a597219dc5db2d3e1c2419d833d0ee90a462ed863d0caa1c5447e80fb118a223444595b310e621fc14896aa87ff26143c942838536023440a82670eaa192c2cb83ff130a2ed461d82830f262cda141c65507f64f2c625871505061004b758c68880318f41fd86d32d3a164428789d11096092ca0e945a87ff0a6c0468655102a1ba43aa864b0b2e0ffc5ec895b07f64f2c5f3879316460dfcb6d88c5118221d4975971d2c9e55245ff43ff87fe111414d808d0caa205438a87550c96165c36982d9066a28b429785370802111c256867b2e6a1dde5b58b8504ce5baa33dc5910bb61de2256c6e906fe5b6c46188c10fc6216497583290e1a12b4b274401938e33a44ea826711ce20bc9f6867b16b90ffe14d808d0caa20543aa864b0b2e0ffc3698335145a14dc20089c719d2275413388e7105e2d74b75867bacbe3412200c08d03da19543698a2d0a6e0cd4374875507f623f442688a9118a593c4e1870d2d3e4c040b085d509c24c4c9d08b8516d6122447c43ff8536023432a875517b20fec47e884d118a593c980816126262c8a14dc08d0caa205438a864b0b2e14cc53589a9118a230c46088c710ea4bac3b487b705365db41ff850b0a1205841fb86112a561fac4ba43ff86ea023429988150caa26a44638769053615b40dd856909c25db43db88c310b21f7c462886914d6119c34e83ff17aa100464c93050cf510062ed88f917b90ffe355869d13860cd42ea92cd03ca1dda14dc7b7011a205432a89a9118621643ef88c510ea1f4453586e90db6192c2cb844d089e25cc1fb840107fe099c508869d0d5611a4237897513860cd42ea85db0bd21c3496684e903ca0bf401b9735249a272c35e964b16be273c1bf9487053525d641789749423023440a86551352230497585332d3a142a4bacbd5163a5c74b758bdc92e7023440a865513522304975853314211ede04688150caa26a446092eb11862164462887514d614cc5d786d30f6e4f2c284850d186e119c0b0952b26265bac2ac8c3f06c61af45c447b7811a205453585970c9614cc32a89a9118a21a4461885911824bac4638769175e1b4c531887507fe192c2cb83f7105e2cc4227844d12e625d404686550dd2099c6ca856b09c613a461b96eb187e176cb5585bf04061eda6cac3f70c0e2ebc36981bb2df230fc68ac667258d298ebb6856d186e06ec1338a110c0e0fdcb7c8c3f105e5baa40ac7530eaa02340c982c70a66195440a8c4307f6112447e884d118a11049774815811a1d540c9853306ea1b6c3a982c72616231c3b488c510522304975881514220fdc3258597105e2d8c1bf8267139648dc0b088ad19de2d8cb75855926123452508d69d0a190dd60f685290ea61d540468d9506ea2a9c0c982c7159a14cc224865507f6298c98543758eaa07b42948d950ea6192c0468597142224345478aa506ea4c0453b879384ce20bc4ea88e686eb0cd416c808d0ea61d5457986d315961ba4391834d118623043ef885925d6270c38697630baa13a423792cd03ca0be417e81150f260dd2508c75503da14a46ca808d14222a0c5358a889423023432a875503da14a46ca86d314222a6456283350a6628b464c84690baa176c560946515912846369808d0caa1d540f685291b2a0fec9e58a6b153e2b5419a8a112e021df2508c7550c9602341a69735142129ae1fd865514d626a26cac74b15d22bb454e834d15c61d4c5738dab118a230c43a88591b2a2a1ca138a692e3a2b946df8ad309c614d45e58ac29b7f23c4ab54dab91e2221c9808ad30646367696493af0c2e1a4c16192449b2b1b4c19a8ae70dea2b8c4e1969f0e1a175457284e32f0935fe0c381891ec109ae7c1826a932b0a344ca4d4582760d0a69cc3d5001534be07c8b109a4b1d2c5884d1b81f20b1a68bc53315a5344e3a58b14994f08243c24c11916a4af2607c3e908c90cce0be833300610c0e18192869713194c539c5db2af529ae2248a63918a23f631e88691052104c47e867494c3096452d4a5d8bb6095a52dc5970c9a18d2406ca3f24860b741bd880c94b350cc9804a5788e613d42504961809e258252ac3db0959294e04d809d0555294607483e902a652e4b118085005207e4aea4a4b8caa279a513c66f144d08660b2835d265e22420f0c1e10431292654c8ad106f62ab2523c37915552916041846494872b5429b8ae294832dac29b8b7692cf093c4b34a3b962235cc4b38d4894731bd437886f3189d28be16d8a2e946f0de41be8c46946b32bc2988cba946756044a7415f839a057a070c0e1010928c6b32817c945f0b646144a2d85b21bd4b6f4a2b80a608ec0424a27818a4ed2512c82925d61da440a4a238116) (ReplayFast.packedGroup 6 0x17dc12096c88f2719ac21f877f8876100c1e446c181ae1dfa2cec59d0efd046640a81188b9304fc3c9459d81b61b02114c231045208bc2be9160879f41142479148853f15f414f414d829a0f3c8a240f78b3a1b2a079c0f701e515f6ad3838e853f08ac119915a80b742c483491e323be457c14f8fb48017002c425912b045a442a005c4452282002c02d85a310f1002e2229141029a1ea409b857d0b92002c84848799f12443c06a800a8b470354227844b1f3a3e4c2d18d02909708ac1199110905f1fcc11e96f52d1d205640a909b05ee42ba157c2af05e20bd48864821904241b4116904e904308ac1199054902b0bc417a909c90030f840fd815885fb0bf426d47f5807a1d1a3f5c0372c3510a611984288ef315941bac7790325050602881512cc613d40424137828204fc09b908c867b0dd419e40e1809e03823d4d045228240f48118f61209a410c09d87a88f6f07dc1a3830c8f5308cc005479d8f3a034406c8faa8f3b3e2c06a911e8f37239c91940c98f36032406a80cf1ea903267ca80c91fdd1e6e06880d901963d6a3c9c1450272409206ec04f01ba02123bfd29f1fda40023bcc5db2df51dde1f98500895b41a425690268d8303347f743e180aa0f84042467b81ee578a0f0c1e124f20c5233cc70124f119a6b6e87ae8c131d642ab85008bd34dcc9ab88008b9704e40a390288afb3ddc7c983d90b9112b6818835320f510a61ef92f6882b0a2c1478fd886a703dc214414da09a172484c41038abe1c6c38f8103029a14b4749414d8e3e1c6c2af83530a5a05321ffc5350a622bb21a9c71f0e36157c2968f4e82db28644eb414d8aca3cf2081c55f020618bc3128387029a0f9c21c414d8e3a189430e871b0d2e1d62081c16d07fe040c7a4814d070e0e147868ef11dae08bc06d83db0c5e189421f8ef102923c7c390819d034239dc0048e5306a20c7c612897109c64a920b6c10307fe18bc31285611e323c1c0e681cf087210fc9888055033a06840b680848207157c1a9871d0c4a187438d83f302061d621a9c14d0abe540219bc1a1087d05b620a8352829b18bc9f686250d821adc21f9311034206740b684d9094e1c74390871b029a39047348f1d1dee4c8c2478e21030e39120a6c62f27da189421c83bd0d821adc20e843f01be05340429311034206740b68353095a0e1419b8edc895b1c7c38e872118ca30d47328aaa86a71c7438d835306a238c42568c8f06de2aaa256c31f070a39821a9c71d0d861c8438d8385264627e40fb830e82db1b0435b84d909c206ec390816d1e3e15ac73b885b24863c349928351058905b636086b709b2129c29984151c8239a478e8ef706a605b42478e2082db226c0c3879d1c8a1ea41b6816c86a71c7c36086b70e421c6c65c8b7f18c635ac1a98a4c829b1b0435b814d02b613621ffc3ff033a39bc0d08f150c5e4c4425683511e0512b67a084151c921c7c38e86c10e4230d451a8325063e1fdc75c94131dd1105638f87210a661004613837f169110061bd837d16690ffe3178625087d0c1637283050d950e3e1c783ff0462088c8c043ff871e45b411391a4871f0894119822f22ed0dd6113823322250cf688d822522550cee17882f722b90ce607f971480cf019c55e43379dee0c7c71e432987fa0fcc9ea42fd8352135217cc23704290b9e5e28bf106fa2c7a14dd42d00610a4636d864b2bc24e82128c26b031e1fd20bdc64b2e6a0a440bd837503da14a43aa808d0e4209440c98bf319ea31645bb86d30c7a0cd416c9301101e597c46288c30baa354c41487df259a4e840f2839d05f20bf412e81910832199c1fb8a5a84a30234148865502f607b4294825117f22ecc5eb8b2126021124462887511fa5c741fb8d1517e9094604682910caa05ec0f6852904a2318467e8b7d260218f422488c5105221a4aba86790baa0ac49d086d9073a028c20a4251852205ec1ba81ed0a520234128829b0bb60b9c5ad8b35128a55fc4e142e78bb61b4c374865514b230e44a2888d111221cc42c92430b7e4abc3849717075e3124270852f229e493214dc6d319f22de462e8449066a0b6440793010baa231446192cd274220a43ef81e5073a0be417e819108290a460bd81ed0a521d4c3aa864b011a165c2cf8bf71aaa0b1c62f86d305b21ba419a829116f60dfc98088c311921f9c3ef88590506276419489c30e1a089c2ea84e309ce17ac966887903ca1e6c44d82fc852327fc3c9417b8ea61d54325874b011a20540bd82512a6e5cd4b4e865905220a6c1fd82b318d60dfc5c342b38a6651344d4429b98820dfc5b04291a5f2230c46087e325d60a4429989990a1a1aac1fd8bdf18820a0c5b04291980231ac5c382d905070cd410489d884a3192c13389d504ba0936333872106c2249c35e96b482f7205413387550c96165c14d82830d3a11a4148817b17b2271c6748335049a34143c996ea849b271cb2f879316b905ee148828308d21a7414d808d0caa20541fd863d02f623f446295b3260209342ed972f111a03ea126c2670eaa1b6c325825082f7023440a86e905220a0c234869d0536099c3aa86db0c96111c225817b11522314980824d04a31ddc13182510afa1a4a126c5db2d3e270c38483370672255c4ac877482f7112c223808d102a1ba431e8291050611bc23684690d561a9c34e829b0caa)) (q (ReplayFast.packedGroup 6 0x24ee2ac843b099606e2458c6f514fd226e06680bb056f4d9c15b457d8876130c1ccc62b073101662be8058912f156421d44c7898e13340db486b863e0c74853482f851a3e923a2c74512b256223d2c66f2e121e922d3d5570b4d1fd648d88d901f2237a3c9c89f0f26338c1bc8c8c8f27227c5d447799d0e2482388d345294e36e46c145398e2214e23a2c95904f618a421c47439a1633d429b8ce8854f186431082a68e1f56640d846fd8dfa2be41ff8ae08dfb290c1ff8d168d83482c884818322a105fe54e80f9156103de0bf80f72092060c81940f782fe063407b417fa0ea44d40bf90f48bbb051409c90b28b473c2c0c18e748b43125c10e82e1061d167607594ec8b133f747ae81851fcd154601380b08a7321ac687452581fe05f223ac4750a4914ae662836b1809125699d81ee890f18ec31e8ace890b13b418a444f82ea0b94018441b83be08521e4c1911f090d0e0c281871f7d0cf6360859c85eb060c0bf907884e302242f4401d803a09c20a0c5a10a5605048de42bba656550a157c2bb055e3d940c7905c857744747c581912075017e09d805e855f062c0c68fa68547113c1518fbf030243d2151c183112d09ae1359120853f0abc4c2429b92ea3f72135cfad0316418a128c9d1227108b613389d5053508a68a491ff031e3f3a0e1c3532361050614a91728233145429640f7830e4352063c4ed252502b65e1844917910196133803080bf0c844ca4059853e08a48ab822d234900769bf903303023dc2002c01d0af60ab400294cb00b1016e76c960480b300742bd8671091a1214002848b0e3a016c2cc85970d72000ca60852d0aa2016202dc005003a15ec15680b10132121402d85250a71016e002801d0af60ab4058809904be1c743a286350c9e0a8a02cd6230a5a149420d861f0c66026449c9565016201ec07b4005803a00142bd86fd0e96031a005d04503223e52004c25104d635fc7c0902c800b00742ae84870706123c00292930d7a5102002c01d0af61d2c29686710386122ca6082810aba0ce42438495057e0e0c2c482ad090a123c2708743007a59c43a3852524ee1b9c0a080090016172405682bf24ee59c415d889b01022d3c1e4838b00b60364002805900ca0462005c2af00160bd4387400b855e002c02f85dc855f3dd47e1818b20f1017e510877900bd002e00585651406287c7d0400b83260d0c1ba89708013138419e82af0016168c3b985dd127600241b78bce8e87399c00e857b0e9614b4338848b2982121c242848d0e3a20bc3a184052ea5125612e924d25321af4a6f87f4890f162400e857b0aba272c4e7838902ba2e84280444d831a063c7b743e586d60dc461943398106542a151c5510a5900263b983750c7622c43954005800a113400440c7adde14b200ec74f0aba007406381570e7614041f296130875031e00e855d0ce25b3435786bb0dfa0a8c4de8a1b2c261e4a00ec55d0b1219ac38e801d092a121c0ab965b141214045d0861f0c5659c406386bd0366493419c4897831e3e1a227d1351f32062486a43439b0232146bd414d9efa062c815401d8aba162433888451816271ca2086af0d7a1aec37e82a3249a26f4a60927f0a022d3c09a815d02a2187c4e792932e6a49dc0a68343003a1dec22788968ef72a2457b836d15650076503877b109600721a1c193068628443bd9224829b271c19e89ff1422284c0a6844f8bb60b14584836d151905368a5844f0299284e8a985db15e128465898abb06da2a42503cac515ee2acc5388073153d0d0e0c9856523c24874864919b09720d0a4ffd03f211e448c73591148b43168429545898cd60e1c2c4855d2a020ab40378083174225444fcc61f0c66584c13e49efa0c2061c87249d99f2a062486940c782ae4a6ca6e80c693af454c7eb818f2419274688e86732261273e30f941693971864b8349c79396271c82449cbacda063c0c68f70938f358c7cc4985a27241340c88f9c8e23177c2ed8d0c8b9319c438840ad8b9202b2388cafb2b991c3e425893b17790d1609d83448d331c3c34c871092eb062c7ae4973acc606da4b8c6390da255a4ab9495b8dc254a200ed071003a42e2192d0af23960c948bc49598c3e5aca49dc671140e177c6044781927600c22eec37508922f6c2ef8be0855f0abc81b903d05de40fa17ac7810bba41c417a91648f03177417882ef20a51dee2b2920a8bff18ec42485fe8ee730b4b2b8d9a8bff1b5c45e45dda2be41a417b91cc888f013402580471fed0f3e9d083f30bfd0aee01b803b006a3db207bd68f29be03da0e1c585108904de1e782ba815b04dc811813b2079001606c86710bee070c3d887b30ef600142ee83d5088e02b47e640058ee6012c02480051ef21e04851429f84520a7a3cec04b0092422a1e7c0d70f390aee3ce80db01a63e5202dc05b210a3f4415d9168801303642b28009263d002e005913b224e424c77083ce92af175c2ef8c7e913757bc01e9671174223ea2d1d14113de44fc8a591392222426489585a305de012418f8cb2912f489c2b2922c904310ec1f287928b6f16dc3fc45e787ca4d422eec5e10bce17746cc41198b924c7c0e0882102321ec243cc6b1112d212e42591d7217e0c848c8484b909642c418e90a490970c7c192917c902b0c7c192917e8f53023c2f441198f22005c08c45ff8bfe) (q (ReplayFast.packedGroup 6 0xe546ec45cb8e420afc9d7838904ee273c4e58a6103b904360648017021a172cb2c8d0f26c61bf41b780f70e1e03142d190f502ca356c1be91ee8b97005c08680c90d8209c2259c9392525043600b92470966343c37e936306de043489a451d8a3a36422d1ca41171904367859205052e1d6433886490cc220c4b8a91ff021a03fc22c94088967032490592470192005c21891511baa063c07f96891fa906b604a85248193302c06440cb82ca43d2064c0c9002e48dc06581ad2ee227ac25940cb8192005c2d185cb05d65dc4acc89eb01ee405489e90fd20fe032c6d245cbab4614ac07b907521ea481489a900b23de2be4559814306fa1db22d1c0c9035d10c60c9842b95ee2be456a81a999b62b8a064c1ab0352032442b8758829f10ac218837f029e2be2218ca7106e22c8a215ca9f06e22ed2064c0172ede27ac909913d218240548f780cb028e14ac0e487af0f664d5c41f89ab241e3c742a9842b086259849b993fd052e3f1c0438031019202ac053452b8ef614ac3bd836f06e22f22259c4270866484487e92132182483c2598a54886f18fcb67433d81f2316215ccbff1966177c4eb42a9992a342c07c8c3a84e32fcc0c94207871226cc1a5414f86e2301a07ac2db2ca1033e2e48cf8802f302c0678d171be6033c1038017248e345c1c4814f2b3206d407b80e3084a1bf43b7921f0cd244248a89229210e48b402683d1028e08c415440cf840e005c0d682b9086e0e0cacc82711a7203dc19e90d5229244a4824808f019e53bc07a433d81960cf43d4808f220d10de6f982b8867b032c2f487a9028a479215cc207035a10dc6cb91c3067a09c414780bb0f161f743ac91c30ce20ae221bc017040e491c1c4959901ee06b43ac814f08b2117c4668133054a05044ea8cc314d229f407c8a6684e337ac80f42079be2005c0d98017035e081cb0982a2840f491c00b8389035e109c6cb8437040e14bc138430b99b637d2138c32f0eb248dc3cc8a4913fa1e4c64c85d5182e26bc367954c8383168c74940fd81b203f200bd247002e06a468b86df034e06a42e581c12b32271a0e0c6fd22a248a4810814701a209c200bd247002e03246f8838910de09da064c0ff012a05f407f94cb27e64ad200bd247019207044e385cb0dfa43348a8908702724a743d88791002d070606486df1a2d032692381ab1bce271c6f28d9701920c2c1c191c31bde0702185c30b16bd37969238de49be71a543ac4de59bce37946f8c2cf0eb137963ac864910ae116413e93fd052e097c6f280309bdf37ac14780bb0f161f7415c8ded8ce21d626f5d01b0ace3fc26f3d4cb00fa02543ac8857052e05f46f2c10d2811378613389d5006119a68e491c70ac644822e5cfd51fa6158c7cc41c1a29a407c2e581c1051e19a2185c0c3019207043d793571bc2159c864901b061647826f0cfd32cc2407a6eec6bb0935376e1be92ac9bb305645ae46058c0a48ea6ead151031a421a6e2cdc52431374e6fa8adc9b9f1bcc37a8a9a9b974f241f28dcb06fa2c626e6d32317a60dbc6104dcb87ca2eb26e4d415151e2c3c1b68ab899ef01f467b4dc5a426158c89e4429829210a26e1ca390e79291618996b7148a0d2a6e0c263266d36fe9918a949b730fa41f1839a9b5707c41874d9b993e52a468f4c99957a32645894d97a42648442b3913c9b2b1b3ca354d8b972e2ce45a680f917253606374953b0e1535fe53d975716a935eea6b80951ccd358e6588ca5192a162c6604d5386264a2a2eec655247d030e2ee80c3212934e690291350ace47fa68bcd391a2e158c2b292209a7345348a88561229134be12d80309a2f48942b392289a2b1c7c97347a9828e159c88287a92035215e324885724990b4e08d811d00620b4c9f74d0fa9b2331a531ca6319892f6e321816a8d071a0c5ed4d0d974e0df467049558c5a1b1c4aa83689a132eac9a68ce499f333e4163414d829a425267ccab91a5e2a9214dc29b1fe105fe0bf8ae899eb03e454e4cc396262b3458a8ae90f2620d265ed07f21fa06147e34cb39b0632f407c8c669933528458b4c2d998e301c6388d8b15f62e32531ca631b2d30266628cc7058a30a44498cbc97ff364466080f918d52fce57c8be7953e03e4559482f905e0a2c1478f56905f20bc7ac4bdf97be0a2c1478fe097bf3f9414690da882b105482c828d1fb528de5b38a37194115f696b857c97bb31bc19a8c0497b71a2c31a4b8987e60fbc34b4b5fa2524124770909496bb198422140d396ba44840698f9896bb035c0688fac969f35d4a7d8d78963b001c1ec83cd1e6d2bee19a835494c703e46374a4d8c5624d496e4a4385ba31aa516c04f00aa10ea4bec24f12f928865c388f318d5286665a8b7b11e6317a50ac66128c210e2509c643025528261478e42940f49744c749ff996a0dec62f430b863e0c2a4e8c63b2629266e07c8b36932b20641da4993966a14cc5a148578d8e215a4c2c0d51a7107ae37581ea9063159c418495392a649822d0d4130b41113e0b8844e8747027c1d1497593264982092c2230249172e09f85ca8c5f18bc4cd45c78b0a171a4aec04f12b922962aa88a488fb100c23e47a180961e824b8c5591a112216368888492b3194c661494d8e02253249fc6e5127d0e7e372839e849306dcaf781050061077e312862f0885076e0ef81db0491) (ReplayFast.packedGroup 6 0x52da2a3c6470ea6151c3239263018609743248743a46e0b3c13e852d2c465c4c00b46478a8e1d6415cd237057201ec16594cb0db1183e2978a648a8f151c3078cc70c8e343cb9681932e2e230497587768dc74a4424c86e28c1f1d0c3a985468433059410c860f247d1d8e16d86d30c251d0e32385470e8634dc2e58d5b08d2342cb278851258231c444197391719184e38c86128e87191c0c980f917fe31645258c4a8e2311a4ba44647aeba151a17fc6b905fd151ebb88547169633146638c2903261b3c3e382a88a8f151c323875903262e0c638836f171a01cc154470384ae22d2323d77106de064c07c8b370256190c15445fb85b60b745da454794c6064a257c63b0d9e195445e8547116e22d443a88590bb620cc25787088b530b6c52e45a3ab46128228ec5d514b110ae4608767079f0dbcaaf42f5a32e12c48c94229818a48f425d8d2b02e60c4c1f185a90bf504b64a38cd68187030c096800503531d3457940c381861d2c09640c38352030c91b41a9825a064c00281a90e9a08466608d5502ca08a20d4d23d018704b460180c312821d340028d311b1e35549f9821103261b3c38984690dda493416b81a9038e51ea061c12d02c200140c980c30e9a08a69c68d311b1e33046aa86cf06de08a416a8d068453290c0d4c4690a5e4a546c286f72d61030e0968005055a064c06185550e9a13bc94a8d8f1982211468394c11b0a1b3c086836f0e4e22e43d681a902c20444249848f033247e420882288353271c14f848b050235f2096c1a90ea604b20d4c2f5079e064c57b8ad515f248f40d443cf85ea064c215817917e50bd609682ad01860bd41e7871b0c8e49042478009016219840018096879f0bd491b851d03265dc453189eb079e1b3c6638d5b12fa2e32213c1af084e06ca28ec2f5247912ae367845188d214fa17ac12d0672030c167875305ea4fccb50838885eb04b415682f503250f3e1e780f914c61ec462c42f582c2532c8da89b10496298c15489eb0d9e1f2466382f516950f3e6528cc519b632c217ac7c7185104b60c984e10eb204b457c8af315aa19543d481ed15de02fca36852f0ec504b63ac812d06720ae6926881d27e605eca6f412d8eb2302c3ac82f5025a1b7438d82ad1806030c245848f001202c4013802504be193c49394c1079e0dd415c8183030e413215cd035031a435a096c759055a0ce406194cb025a064c0f69463057104b63ac848f091614a415682f52996030c22886690356209c09689ea88a30ce40c9851d1a1e0dac0b6929128c61c442ef829e85eb11443ac80c318161b7438d82ad1806122c2478731001202c4013802504be249ca6083cf06ea43e417a913888a31f743ac80c308a206ac25582ad067221142d1868502ae53d41fe87a68b470ab4a6589c689571f74228819317fe1f7442282ad2996123c245852f02c2064c06197710956331c5c68d0b105e3e3c70d818b1ba112aeb8b88c125d6496c3bb84ab16ee22445b5445188a20ab4a6588450eb2030c4e3868501fe53d40be809b1015114614b93fd055a064c061848b091e2114a6587030a3a343c3a18f8f08a2168c417c63d0cae093c021833d867a356a228ce1b1df23bf42288dd08fbb5d743ac47b199b6312a2d1c5a32622031404f82488f5314a457194c515891e962a9852c8f230df4503889c8ef71af4a974777994a32549948cb08edf263c92e8dda8edb4b0445d955e8e1f039ca654703a416123c334c66914051ac6b6d925d095519a650f8f9b031a3dca302c9730369105620a818b105d13bea6580b1013211d21b4c6c906d1030e2c380c280bf033402f43eb851e0a548ba421186e23002061c0c3145a073c19c8951018254041c380b11396273c5d0420d84220a92061c5870185048e878906f030a3ee2061c19f034a14bc0ad84e1070e1ddca808c030bce0fac061855d142e048c9d18753041a2754133836504d212364738780841b1e9410681928437420c0c88fc8841b2ffc6598bf313d651b42ef85cb21fd048e3ac81230419030e0ad85e70eee0e1c0e7819f034a14bc2aa84370eb2086c0618364886f14a4302421b8e3e54041f583390326056c3bb83870eb2048c6fb923b091a5c1410d864914c62fcc4fb836f1811086e0619335032613bc03f821b14c627ac8c18437234e3654804828d171913be0c984ef0e06197c21140f3a1e2472c85b91f301e6460a277c2a913d647a21bac19306ea13ba2fac63b2905172e6ad8165198d0e2e38f861f0c4e591a1b4c92d06d10d9e01b80351ed10bfe35886c70d8a0bfa17bca6104b257120a7c5f50be60212047c08f0f69048e30f86270d2d043631d94428193272c3cc40c38c4218a434b4093863e048a00bc0931816005a05fcad515e62b142c58ae2802f032400b810d029e0bdc1b385cb017e532c0ba8de12b324d8c1c586fd04ba4fcc92689b102da4a1c94586b506e2030c1899331240a47fc42091fa817f01e4b3180be8b974c3c9264367939a043217bc36703661bf4acc80f6829f04340648017029e4c4c3608af9153e0c8c1bf9218829f0434064801727e64544905825d029e4a2c03c94cb1faa172c4d8818f06462bcc57b8af915aa2b145448a9f06fe18f437988e4829f482c8438dd515ee2a2417882f723ce45ac11f8267243207fc0a7864d2e6917a612e89b0872b)))) (q (q (ReplayFast.packedGroup 6 0x34b46b98d771ada2ff436786530bb6208c45a8257124f0b5c9264907a48a4eba456c0bf0a9201040e887571159239636786d717d922b61cb82138a920744af78057018a1a4cada821302ea09241e1879a889f0cc4a6286d717c10e5eaf78667246e493445686bd05ca0e5c22748cd8d9e4af22e7c65d06fe0b64a1897308a83150453242f38d9e0eea166c2cd05e50eee60f86d71b790e5e93383bb072e4b1caa9827705963b1c10a85ce915b584ca6580790c0904162a496d7020a56d2455cca119362f0c6118b450152325a42bc32f275520fe07c8c5e907b1a9cba44041817e1d54020480b8dd21bd4629435b82ca0fec1ad94fe8e232d6c4f38b5886b71a6c2874041817e1d3cbb8804106b602fc672871116a91dce52c8c328e2319746569259197214dc23490d111824bac9778c9e86b702fc3a780bf00820d6a381c7731b4119b69a58d088c0f251c45544198d7612821add77106b50f3e3038d7486b749641ad883317550d6e1ad824f0c0e0f3c6a78c8f1a1210641af43cf81f20f3a303d4e31af117d60b28d4f1a46308437684690e224c8c3b1451182ca0df432e86e9075a20f45f744198ffa213c0b285110e22348a1e7cc55191e2d04631807186fa01c21adcd4b1b7a2e9c6ba8d0d00e305944564041817e1d3c02040438d9e1c22020c83f017e01c40218cdf191235241b792591ae60594234804111e65dc45d2404380e202fc0218caf017e496465d8469186a1bec1ad8ca124b232ec1fd837117a618ec67186cf257a14fc45b88b5031220a420c839d2522334440d85df0c0d0d6e05f925919761524aaf88af195e11a4650930d2c9e058405f81d1036a06ccb0995990011010e1ad8c5700865dc45ba4043a4b234b41b7863b049e195c1bc866d008633ca1add77124b20f3c1ad87030f250d6e92c87031aee2ea4127835a879f4964632846924b231940b2836f2abe22bc986964f188d01c605f83cf00e2496442b407180e2346c6284105820a05f2231c37d101501c692c807106de118c1988c5e879f02fc1e785f5184a32ac367927b06fe5dc45a345f5919a5dc42fa48cda4b2195436788bd996e531464e45f5a4b20cc46138cd916910f3e2fa863b06de04ac1e788af101a5dc459945f586de496432a86f313ce22f43678c6106f617d245ec65513ce1bcc1b796d92ee2100244ec6e90de632aa42bc2c71952336c65a45bf8dd6085e32985db2d56085c2df45a99ada16a45fe48518de62de42578b7c90831ba41d6435b86de11a40b2804106b520fe3ab80be8a1f1a9c35086a90c26143a419cb4101f22e9a418c6e92db520be059812103712076460876728f5202e1bd8b3c8fbb33bc07c8c368beb17d496847038d9e0dbca3d82dd0df60dbc4578703147e23cc5c047b197f60eb45bf47a986de18ec968812b0e4f23043b395508e0722bc98688b50e2611a4b3f4381983a2e9c1b5879085db216436986390bbe0bb41c041a986e20dbc5e340bf817e030c56a81a92cf22aca0d4c74b03522bdcb638af10ca62a7c16e871903261b3c2ed82571821181e16b89d28187030c3a580be818702fc3a680c28bf72624b46454782ca0844303850c818702fcb3c80c28a47067421f4319ad3e0c6412b42298bb6270a086d299125a0e92061c0bf018604346628d8f1ab205940c98c6f120e220c3fd88752e3a5b1c6c4410daee20432108c727115e4c340b2850d0a1618543559650821b064c36780c3017e04341b78cc11696084495e410d83261b3c0868cc1169618ec3938211916e21d42ae929518525c74162410d832608440c986cf0c761c9c45b88af10d24c3451f87030f521aac16e8165166e5a34b638c690bf61e12061c523017e030c2aa810d1a6a363c0c992950452151a2dbd6070ce9151e6c485db198a31bc16e8b8b06f20824a5785a105e9043605f85550a8e04346528cc1192a30a437d8193252a1b3c9cd82c5116a194c2ed878510b2095c18c870a821b02fc2aa810d03264a54114836f0d9e1c9c4578a3f14420dbc3678727115e28fc45b886910ea22d491e81610b6e0b7459b8c6926ee180eb5585fb851659722dbd6fd06b22cdcb978b848a47148c05f852b2ee2064c2db85fb042116de6628c05171631bc5ee860326be0de42db88f28bf71b3c31d88bd116a22bc3f18859261a28fc2fd8ca517922d2c6148cb10dda11a451783351386597c43181c70baa0b14258967d04020caa2fdc5fb0e071ea40b287032ca22dac30a82868f532ddc4798c588e07093c479965102ca3162301ccc5171636241aa8c6e8a4702fc0c9852b0aaa08a42aa92950a46180c3818cc11b1e30045c3840d18d51c0e32b86531709151e38987191989148e2918bc9180a2f6459180731769148e2aa92950da628bc2918b4b16d62e1c5c58b850e32208c2ed87028a47148c6608d8f18d604342064523945e1b4c2918c292e760b12291c5231b122bf463745238e321b4c411810d081a22d46258a5d18d110c64ac82c4817f02fc3a98430817f151c2188af90f52148c05f44318a8e10c43d48b0d0f611ac61be86b08f631ec491b87a88f63151c57b8a890dae2b5456287a902f21bf49c78ae28f53151c13843418df60d02308c6d706e21c9c1a088af0c225a023a1c64904ba498c3a142d58dae0b523d3c65d29891dde36e852927b1191e0bc928f0d8a) (q (ReplayFast.packedGroup 6 0x22dcb2888690496093c52d8b9b16c618045c94381858a0e041d6c4e30da603d466e8b552e7630ca07ac6d3284a321445a80f5185d0e066708c9d058e112432985ff0baa240c4ad8ccc86ef138c1aec6d310c50b9e05f874906ed0b561b7876d11e508663ee8c9082db20fc65a407188d20b6c0b28612803b01c43a9801c81eb2164431401d803a01c4bb882cf0cc212bc2af80f505ce0d740b68219077614cc374838106d60eb40b28b7305aa2d621c0cb47195a197457a435d8c921bcc1ae83810bea103c5fd85111655103e66d836f17ae284c5904381979e143c0b28bf886bb14d4379871507021b4c1ae87b1104611a432e860b05b62d521c0c5350de60e0444a86d70cba357c5be42e7a46e35ec20740f5aee212bc20285530c8e48f43018161126a345412580f50b522fbc5e282e711ca1f222d4d23d02c20eec37486d30b520b6c1b583ad16e62d6432196508b531b4c2d48c90877732ac6a58cef17b62dc207ac1770aa6101430189351a2a096c30381610c8e5dc416786610de614d407a850f0bea1bec595876f131e1a7c1dd46fb89c614d437986610d9e0dbc1dd93e724da4c942b48b25088a54d22fac5350de62f4458d86cf0cba0eec39c40f58a6a1bcc2a984050c0624d468a824b02c2191cbb882cf0c92198407a86d306ba0eec39c865d07f320cc5aa43bb89c6230c46388590ed24abc1fc856886bb1b4c27185350de650949f388b50ad2216422296c1255d03d61c08371284a22bc9218a3f0e7219749ff8b52803b01c43a98071095e157c0aa840f1b9a5dc400e8d4f17e233cc6578b7511ca190c16d824f2ca205840b2923d1a590076257855f02aa103c6e69771059e03d42fa801d17fa27045f1401d895e373437d85f50abe14b433094250dae22d445788b910b228fc3b4835d09c64abc2ea8799088a15a42b7852f146a06ec16d96fd02c2109c00e81b486bb34844a88ce281eb3734bb881551a2a48f40b080f517a6249c61040f5849603d427186d307760b6c1ae87f92582216445d88630e52323a1ddc6d31942339492488b510b2241a07acd211b7a0eec671864301e9103e330872104ba1d0c4d882ad084505b62af816d17ca2f1458f82e702ca1ffc4cc421999462da44208d28815b1b3c31d821080e312bc207893910165dc403880ad058e2fac3748762815b157c056821902da2fb45f28bd506b7203cb8b42198caa0dac10c86e9075a2d645b48533101e26a210ccd2919de2dc431e835a815b157ca6c889d1946324440792fe80e302b4388821917ee01c459342198de60dac16d83ad04322dea388ccb519361e9c5a840ad8a6a157c32a8887118e1da438888ad09c65db45e580ad13ce2f5a456cbcf13ce2fe2388c8871186216432a85350de6225427186d310c62f2c61183ad0e21225637988bd075a279c5be480b857223a23b1cca9075a2dba2d4c80b1959143e5e78c1d16520dbc358438187023382207c4af115a225449c9771081e35345f88d2d1a9233cc6578b750da60dac16d816507f618f412786570a1e546a207c40f183e2ff460d831117c5103e4a0836b081e340469084690a62059437687630a15103e4a082db06d6193c38d8c0b081e2e941278a3a881f25044a886d309c60b6c1b581550abe112431e83111702093c32b85a90cce24b442282ad0916123c77e964723ea41c47dd840f030a546a496c96723f916a618887191ada16a42ed892c92cf31945228335239d254616d836b1aee259c5d449419976337c650831119c524e6bae8894925b22344a245f599ca36f42fa8d78924f307c5f18b2d00e62f02483c863186922b6046889591d212ba428c28d1135208e37987b1298a279c64f480f918a230451288c68f631ec465c480b968e1f1c61246138c26575a19bc1a3066d1f0631c85a68df72eac5c089c116cd0076b0995a30039180e027805516b918062eb89448b9f2e046b6820918c91506835912903163eda257c0bf0eaa0dda1cbc1b32b460022114cb79166a2dec590822916f90dde05f874f042701049f9821284af164432d89628427010405f82570eae084c2e78541271607442a4839706ee30745df8c191656180460943778a9207442a08397271248dc0b0837716e648fc5bf437786ee0b1c6438d471ae236b43698469095d0dde37b923f1a96315430183771a811bde6ba8c631ad61a4e369973a8c07352c19a8c548b9f07442a487570b9e084e10982c28b9f30846de8c8f066a36ec3698bab2cbe0e5c6da44af84120dfc32c859105b21bcc2e7889529c21f8425c832c86571f04195444f8de6202a12bc041017e22b43ab82c304ae26e42578603089e2fac4728b1f17da334c5f4444f99b6113a301c6d7284a0cc445b88b5115e21d44349243137228e496786030c232ccc5b78b6d2e5e2dc2301d30118a2313c629863b0c0512be05f875700820b0c12b8541095e2fe45908bb317ee2fd4300c5db14b112be1b884af16f621445b444af8dae0dc430086930c221bdc2ed84af101e312237bcc5f249a0dfc10492cb23051846163861118c11a4e6b38c5d0c230dfcb6c42c3a5921a4c161890684af02fc020854104ae18445968c1f182a2f046538c1a8c23509445b88750c2235245ba8c571a9a5c746a1461188d2509445a86d70e26249c37b8c830df611a46d78c830c765a7430842578e26) (ReplayFast.packedGroup 6 0x7a61c496b7030b532c91b418380b2060c0ba817100021134af7801d0a221d642bd8267006206141e084d6830b01640c1844d034e06141b086290c6610fa0c2c511089a00043ac857b00b2060c00e81752bde099c35e8922830700042268396821f0564a9e85f680b311340008059003a04c408796892c2606d2087c05900a200740978001040e23ec1de800100b2568c00481a70a2250643ac40598a221d642bd8001089a007402c810f026f599429281b280b300041c4844d000206cc02c8135ad6e532a091cc2f08c6322202cc01d089a000428887590af6135c02a855f2cca06cc29193fd02fa1adc38080ff104e043c1c489cb04ee273c4d982f706961e4c04093b9053e0164a0a83410bb6245c5dc4059871226cc1a5813500b2062a087c1b709ae0e0c165815f077a038202cc367104e06cc1c48137055e272c4e789b32b3a0d2c04093b9053e0f7c118805903d2567c145804921410166139879d04a24dc2000c5110b06073c1c387590e621cbc00080592b9252eca5c8a1b12d6020c13c80272d1d016600085110b061d64397844d003a1c6cb09968b2e2606e40138025246e000c17484cf0875000600093210a22160c3ac872f039e007402c80f388e653b460784a080b300040ce8387089a272c4e7843e80571e4c4f585610055000600081a1003a01642ce893a80b3160c0e785110eb20004ad1872f003a11cc2508c0f070e272c4e7833680031134252801d0002122c02c847d04590166000848b0a22160c3ac87310e5e1134252801d09ea2594918859d091e13841c2838708e606ec9379735139609dc4e7824b03ca125c12087f708720ebc02c81231f52086c079867309e103ce16395370dd6240c2078da280b31e4c01581850306212c1b58c3513720f6a015c9eb0b5226e42898401192611244ff4001803a11341c283870a22160c3ac871b0e6206e423980b30e5e135c26c83af084a1af4373870106c6043c24c9469052200ac2fb926f2e6a09dc125821d03ca0004079840f00b213c687d81891f89103e4dc92cf118a230443a925b081e0dac27880f906be2fe2278cbbd176e4eec5dc440f858a4b8c6a88903134903ce07991ed23961c1c8f940598bee27b402c840f06d63634596950f1829103e1628cd119c61f3c5ab405981e647b48f8856118590006015821d070a0e1c28885830eb21cbc226801d09ae0a442fb8059094e1e4c4f589010bea26e4000884b0ace0f6c58c837d17590f6e369836b115630ac617864112ae169a000c001122e28342248bae800300ac10e800106d622ac22489f5081d0006078800107b613c419a832489e3036c27889930ac20a2c8c344f1a17a474c09d84f08beb144400e84a70b52212c2b38c3506d62f022d4ca3713d627b42248cdf06f22e922b3d0b9230a47f48e692030e0e3512087c01d08e6136435e86b909ae06e425284a1021e0e4cb1680c11a5d062e0c591328a474ff448e813102f90ade33482b70aca15847cb8191208d0ade15b8567240d12b6256903f028644ca1edc3db07aa47da256c147027e41ca226c55900390f262918388830706144f784ad030e0f22005c183089a002a2b1c8071d05148e2b1924c86770cec82882ef20cd063e1478ff2830b43cc83881851f75060e8388523226106060c089d90306063c7c241819f7643cc0c091308ac70774a90418ba0e6062c7de452383163eea288c5570039143e6ea920a88e3176c2ef8b8e881f2d8459e8b9917220cd423843e5ab46123c26c43bb87b61dd21d9c5630ac244c21acc26727f90bd606687a085cf56347fe42d5830a41d215bd131226e158489942738a4644c2114c53512da221a0e3c2b7017101c69008567226d007600e874b003a157403881c717de2fb45d8874d11ca1bbcb638beb257a2fa445b878510ea082410b8b1e838f01c400e82e70aba1d34bb896c728821af435d924d038e30745df8c191656304c5e8972902c2335cbb341c78452138c36781c70c7632145dc8b25058a0de412782dd0e59071ea0a8bcd164e071c5dd4229858e2ef459482d5179d071e479932b28f503d62348531038d01c600e855d0e9a5dc4b6394410d7a1aec926834100e209cca1280f5045222bc0b08165147e335c6248b69086a2862139cd47195a31546a58b7315fa3502114c6d7284a22d44578a3f01ea0b6cb7e861106b103d665582c5168e30946538ca880e315743a697712d8e510435e924d06821b9c17382f5068203d416d822904e61b4c0388b7f0dee35c2139cd75174e322c234853102ca0de413940f5a71a0b1407a8cdd16aa33843498c3281eb1b5ca1288b50766138c07a43b3996e31b461842298dae509403888b5115e216451f8229143223cc6308c5d075b138c64242f58aba510435d94b7080a5b1cbb8874d05ea0b9a1a0c3711b920dac6bf83e519c21a4c16242f582c2510435e924d0dce19ac1a083ad05ea0ecca1283bb190e2e8c57d8dac875b125c93b941304ee0e06b89838886830b141c08497075a16446708c9d058e2d4c6188643000a08241a0918b0952461a1ddc2db077622a4451886924b65bf45ce8b650bb625121ddc6d309c6218c95785db19010ece36984e305b622d44578859147e218c95796fd1676176c59e42f58e3a0b1c00283bb174e322c6d8824f04120de417a83b287770b6c36b94250c76))) (q (ReplayFast.packedGroup 6 0x588c04280af11ad0d8e09f81451c3101360268d931d690bf617e8efb1d1d013602680471bf10d2e00383d507ae3ce21a0cf4d1e761594748433781fe3c5a192d6970fd90c4e9a4866d26c10bf60a481471d010bde40385631b8e062472b42e98abe151402041a98352125cab085cc853701bc034846483830e0c17440898e9a02240e0829a85d309bc18741c18e36070438f852c85370bf417b85592c46005c15686610845022600093f305ee0ba40448553035902261678001012a592437284a32972127c0d5838902ba02242f3861d0c4a18c435b86c30e3e1a5c155831527fa4f3c4db4089812a592400086e5093e26f414d815d0d7a14042a780888537127c4de815d05350bde16782f705460bf63a987a485ef0bdc1c4886f11310bde00489c705d31d4c08c42e780de01b469942bd8aba1d6215bc66327690a6e2608500851f1b943bd426b87aa5812134c6c302165c5212dc67f0d0e025a116cb3f1666138c59b41e9abd6371c74181911c19009e013801f004a097c44741a98476106a0c7cd9b1a450616357841881a7034c8f7414d9396273c21e41358f9608b208fc18f05cd03c6239963d07fa1362045c28f0516047a044c08b2d110196377825a805700ac19290b70642460a00ec47307c9000600e82cf00010166032817c80570c9418f831d214100760008753003a00ac9328058810f205443590b280b30224015800100b204d404985e9010d024e1c289c6810f04d4044844d0126021a069d1d12362402c7df822f1411024e09a851100021d5c015801d0112113402c8681033606740e781cd03764ff40c284e109ea006c03682b7113246d422281f9046a27ac2b7814110ba023cba28d8a810f0a5c9fe800100560164338854104d6034c1179385010e0af40d3809b0fb205340be879f01e2024a09ac089026a0e040444185830a501a02cd32100b1047e20a8fea81334f3cb48821c811f0fe45d54089803a11341748089011e06840e3408f86c61af41b28269094a07a2044c09905d20e1401580010ce2050c08f95a3034232f4b298589045e023c3da80891f0d047e01582e9070a02640a1844d00021d5c28891b5023e125c44c4143a3a243b40c48fb6823f0bdc08f920b217647bc8c4831f0516264c4f5411f9b9a14ac14d81a90a66486204cc2e900020bf40d0939900560bf4ad182e9070a047c0d081cf089a0004288801d05ee08bc33080b1004e026445f96eb066e132c10e868f0282050c44d829b20290bf6226961303710bde8de829b23610ba6226802b0366568c07b42b791320324120814f03fd0a7e111808e835306a45a74273949a09844a941db93d609cc2b6402b83b600ac00087570ea614b400e854f000219fc3479261033a568212dc6eb1905076e015838500021d5c3a9801d04b6067c0ce852d0e3e11ec28c86610c062d741e0896f149a04b41f1868b0c6a076c4b2418f8516063a14dc7930536372a139c85b04e61e4c92186cf02dd0a6e19a8916852315640dc4071a40e0ecc03842078aa24f3a015c02b040e498400e425b803a4984015420780b2081c12d93470711096e00082070d0e1a3c33f8291005614640bb801d0a9e11ec38f805d0c6a096c14d82d50b5e1d1214dc25b003a12843578cbf1245081e148801d053613dc103429b80020a6c148802b0a3200742a7847b0e3e0174341825b056e0b5414f84d685ab01541c98946856f00742508185053f04bc103429b800219843cc42918dbe00ac000801d0a9e584c4b7427390ba216c3b392430e5205be9a4866d1a124c045aa402b80021d4c3ab852c8003000400e802b24c903ce96e862b071500ae01580010a2214a43ac402b803a05bc000c02b000214440e880f284a313d410dc3bd09ad07a613389d50361050e83a91b123de402c902920d21ea00dc0a18047019a0a3c7af83df283d071e252822d06ca0f043c441b1806211fc66441858d5e1acc26c41839f7e0b5487a411fa3a241ac0c390ec805700ac08f81832b46109a0c1c00101ee047e015811f25160c4c08f801d00561a14ad1854501cd047e01580010dbe271a043d38504920a6c043828f038d00ae01580010a2203ce605875880b34a1c1c4402b800200742a284f30b19002e26484c28003144400e844d0002002c2bf87590e5e00ac08f805901da354c07940e781ce06da08fc01d0012568c24781b101cf109426b4059801615fc0008a45071100aeae494b914360c4c012811f14ad002e000844d0a22007402c872f0eaa039c0c195ef072e086c247800b0cd2209c0f4847309ee13d448789eb030a15940d387f70055086e02c800101ce11340c183970a2207a410d95a301fe28c210dc7550016209c15b82bf13d507a615c80588307039c000844d072e060c07380590eaa0004226851104364a1c00581e902ba081a0f4c827056e5c2c4f541858e3611cc21d83990992288a0c1c0e700b21d54000844d0a2200740bd826713aa57bc1c48397276205d423f80310306122c23e418380160adc4bc839305fa1c042fb8375053d039e000844d003a060c0f480e70309086e00083888307007400080590e62060c22681e9ac2606dc0da81312d11060e0bd83c880b300042268511003a1d642bd80592bde060c10d8131025e07a41339237012a493447d80310772453a10dd5ef2cca493413386bd1239) (q (ReplayFast.packedGroup 6 0x594bb4974d186908462a28473000250041088d21044f11f4aa78059044e1f4c0414059a85e05d402c4211800211cca008211044a089c115c8af013f1514253954f013d089eaaf93f506de4a44666409f869e0fec31d87130abe4c34921808314be14ec6d98ce310aa08e4ba4825304aa524a041c083113e0414bb4809f26210896a17929902ea0d64319803107821e02110c3fb0c761c4c95e853f284222da108c00100ba04f40b08165285e338a0f4d54f1545076e566805d1629072e36792bd116a216438986530bb60c643c241c18dd602da0add54f18b9007635a86bd003a4e1a0aac6cf257a22d442c88b710d2129c31d89df13ba553c68c86530bb632143c2965d2d3e16d433a414582920eea09ec3fb0a1a501442788b9257a1b3c9488da68273553c162412d8c76557c457930d0a1a142c1fd869d04223282093ca9d0a6e2a6a08ccab1155a531455740e995d62b3ca628ade81c32aec1bd8aa6816f194cb8c40b5ab6602bc55140b1985e1f1c64d4013857e1edc0f08012815f2874b9782c4814308c4ae34099959a2924ad94083ab664be431b8c7e80cb0be404c4063869a19b2017c553025900a616c802e802b00a400a40078102001a030c6e900c9017696989af25fd01360ae8608808b1bbc09e4033849206d2017c37f0505008e133824c802b008c0174013854e11aa003c0830651000e019800300ba013443c8c03094e0b9c02a8b1d00a2004c0298045000e00ec1ce85970b32393475e8f331ea2089c1c685bd14520ed46cf88192c3e1d9409d8eec801b2f9c0c94003801a01340ad84e100ba06ec01986230c561b1430d80151ea20e1c768800300c22e2434b844501d60e14042874d00c62554776955d046a055478d8ebd250227ac44f831d051615bc37487052692264c9f34061801a0e1c00180331da2573c00383d9001a00cc01d86b90c46165c2cc87590e060e147768f1b0e8e3c2426281a306e2004c72695ed06890056019804d10f20034316861b048a0fcc057827c801b00cc748800d00ba1afc01982ff1806129c1738055163a01440098053008a00cc003803b1c9a3af47998f510272089c1c685bd132a1d92006c033009a21e40ab800d1ea23a4403083ef0b8e072c00a8033000e0e7407486df2c2602147398dff043e37a40fb949b05d6367c24a8ea480c300cc026887900663cec0ab800d1d22017400380610682131479980a108220cfc6ef40a1800e0e340198f3b1ea20f6400a85970b3214e41d08811105a114a030c0331e763d44003962700c210446ef83371e4901860c985970b32340c2ec8d04801b00cc74880150b2e166412285f7265a0fcc9b68ed10ce25934515821f1dda3af40a280610066001c1e683d51e663cec212800d1bfe017c726406180663af40258ed1000e00ec95c405d809a161402685990b3615d4ae184f3156d016e2a18212809b1afc17f80338066013402a801f009e0e1c0e594b90fd900ce001804d0066016c173805500a6014435c86c50b2e166420e8c031bae27c44f189e513d21764a588db680b70184026801f00ba52e402d4061809a165c2cc8919122623fc48280610d9e4fd437585d909c255da02dc04d00d601a4036806f0c5a1b1c17b836100b501863eb82e700aa01442cb859911da244c47f89050bb21f6a02ec04d009e018202dc51500350136019804d00b6000c16780a080b718b430d827d00ba013401986b90c46186c001805b016d028635c86230169016e074805a80bb049c02685970b32557412085fd07ce570a02dc04d006613bc296404d80ba0e1c00181c100ba038405880a103b6123c210804d02321fcc17582fd163a001c01d86952b9e0afc74b8ef31e424ce400a822500b50466158869503d1038600181c10162028402e8007073a04640ed848f04421fcc137823d2802047448480e108660fd2110c2b1059e07a6363830f2b9e26741b341db870601720e0c00300020174363811903820bda058c00303b6017405882b10d8e1a541c192931d523a6c1b341db80ba02840ed83831d51076e003839d100602c436385970b320c541c18e9b11aa2a445458a8d281e176400a83631c5a3a9c1158ef281631b1c00081e904de0c52050ce9900bb000c02e852f0066188c31686c70b3202c40dd8221048e1114247819f03460e141b081a52bca0aac05f856d10b6490c050874d02aa4c946e182c503b61e4c1a88ede848f00cc30d862304421a5c15e42218162049c19240b181620e2208cc033023102c6316805d2c3e547a02ec00300ba02c401986230c3602845c485592a01028601980a10a5902c61c4803300ba02c4311861b02ba0af45c4955d2b7a08fc16840b180ba1b1c2cb859907e617dc699964d048e09040008e9b0b2e16645498a9115162a3453f874d11260552050c5550eb100ce2bf857b0b060e041a5857100ba0884b0f82fd01620884b0f85990b2e072c22a80330c5618b417b80a11b2608941b580071e8626146f1436b8eae573a1a5c3810ae201741b585710696157c17b8b010eae573c7a58e791ea619ec72a43818ae2585a1b5c3b7073102c64ae8398815f056c316861b01ca02c49aa8de9004a02bc13c43258b32166c0d28559064908961128233044e3aaa112cef3044a3b021b3c5970b322a2c5468a932b96398c547422b84561faa057c1cb03ee) (ReplayFast.packedGroup 6 0x129c05a8ac311de2b9c57481452a9e2b9205ac757016a1b3c0828acb154a1f1c0118a76820b157c0ed40b5959a2a9c54886d700461f1c191409996222c5c57681db162900963ab817102c2026404f865501d2009405786cf257a22bc92195b300460c8c1bf81268047098c98882c30c3e008a012cdcf004a4c6a04fcae7058e2c3c66d8ada81332b8458b8ad115da0bcc22840738dd21bd45534025804a4bac02b809915d5015e3b392eb0256506c09a402595c22c5c5688aed272e2c52009c74f0ae2007429384990912055402b85270abe084c5a78001091212643ab8013004a01cc37480f9190e1edc04f924325a25dc49a4409f990e0e74432851b025a31e2039c073058d00963ab855f042600041ce8c3319c23374377802510ca146c66794350f6e027a012d24325a205bc08280250169004e0008ce5191e05943db8139147e220c047973d00260564087957c827336f46dd839d10ca146c6d4812da86a027eaa7925280af157c10984a7073a157c3ab812d00ae04f41638c61196e10ac50e405780021edc3ab809f0dd21b3c02b836f02ca03e4358947b116e22d4457878310d221649868a3f0bf6151c39b81392ee2048a09cc6cf073a18ec28d96f902720ea40fe82fb04be121209cc1591b16043cabe8c7280af1b3c09c977100ad04e6367863b257a22dc45a886910b25be409c409f8eae0004163815b06de0594aaf89d1115e203404f8c4282b70b1c31d954f2ee20b14929889f286a4bec36a8ccc827b02c40ad80f9027a30e20add54f042104b63ab84a70abe04b40ad8d76825b1d5c000855f025a05d41b7816c82eb129ca3d88b7115e1e0c9868a3f02da05942fd81751a3a28dc28d973d1a2105d6367947b115e4c342a388b7105212b432194790146062c92f84eb1076214c29d416d894e337c65089bb028a04e2096c2c719c6348431d836f02ca1cac115812c82b735cc6808a0b028a553c6b64155a7e6000202dc55f00b504f6630897b189205140ad40af815e2ba209ac227158504ae5668ae926522b72052c267026900763ab801c8133143444883fb19e100763a7801d058e149c04c8ae715962c3c58886430d9e336c95d8adb115e1514239954f248633e45529301058629da04cc01d058e157c0008213280202646dd8c8701f24fcc66e40998a8a0b1c29380990162029468e810d988203e464d40b182da35ca052c6cf016a4e6c4578a3f261a015c1b781650bf622cc231824f1749015e66f80b116a100763a780570a4e029458b865501d2151403393f3003a4932052c0570a4e157c0008213280211cc0398099031e2d3c2af82130a8a029405ad76907464c42052c08f014a553ca638db4814b0fec31e85910bb602940b294ff2e52323a052c77319c90266239813d000101ce0008d751a3e36f464583fb0c7a01cc6708165017a5dc45d340738d4a509c94c8db1174e092c0aa40578e9e029431d85270abe01cc5748ac311de2bb43678655257a22dc457886924865c5cad9852f0132129c2398145153a27f457287c70e021a9453784d52b22007402b95b102ea24f204ccaed0d9e4af445792432b662b4c4fe86cf257a22bc9219717116a21643f188b710d218ec04c8a87153a1ba436787c7066a0b641ae8a6f09620caa04cc0032802043494c80590d7618ccb7c839b07862b92039c0a50a4e157c03984a70a8a11cc09586cf257a22d4457924304421fd404c81452a9e02d2110c47303b71b3c95e88af2486129caa782c30646076c56893011531076e36792bd116e20a4412814516161f1c551409981322b4205ac0b5161504ae2398acd162a2a9c23e954f160e04ac54886d70f8e49ec53c82c301c104aea00805901c2335436a929115fd01ce052812b044e15240ed82250616089411083fb0d9e4af4457930d15c236fc14381612ed229f40398aaa844b1b3c95e88b707f622bc9868783116a1c4c1128cdb15362a1436792bd116a21644e195070baa0a0456b422595c22a5423486ed050e0bb40b08b0303660da437085a283b75004113852703b60892113cad119b62b02112c22508ce08841858ae115561bb416e881b25222c0a112c6cf257a0fec37288af261a1284acc830b15c20a1c0b081b284432abc66d8abe83b7000c36792bd116a216445b88690c76509c086942f25320164b7c83230d760584125863307360f0c5648657044104ae58a81db015f14dc56e40a58e9e029400094010a4e157c109854508e604ac36792bd115e490c45a800108fa553c02c8211044a35b40ad80af2b65089603086cf257a22dc43a8785042e173c20087a884231b3c95e88af248622d46138cbb015e49ea095c473000250040958d7682ab0dfc925412b8a8a089c00040a58e9e0004a0085270abe084c2a284730422029411286cf257a22bc92188b710ea22d431d954f02aa0184ad980af187e308c10b836f02562cc209ed29900b218ccba040a58d9e4af445b882900021b949c3811108e6129ca00855f044a20940a286cf257a22dc414882511721eb44578a3f24864c3445a88590a8a129c2af954f00c204f4162836f02ca5d242fd88b303320654237846d04a60954052879703921ebc429875b0a7602bc4c841458d9e4af445a8859116e21a431d8c850f0a2564b2e969f0096088c2258144827b1b3c95e88b710ea000402e813d02c2))))) (q (q (q (ReplayFast.packedGroup 6 0x4de584835f1ad5024e16e8379049e1dac3f3829d105e0cb2038c2dd06f2093c32b97290bb65c741048161295e21dc090876b2da606e2015c557000a1574b6686e70d7a5b1cb3c802b15ba2c1c55d8b13041210d41bc82dd05e616848cb91930952465440d86e315fd00aeb6686bb0d7a5b1c3a69679000200aca5b933302c201c431d8093058a04dc438876727ea1b8c6664137a9ca5ab499340938576220a038cce11b625c9c2ea94350e0500ae00096c70aae59e42ae802b19c235d46d88d4b06f214c410485a1232d00ae0008557000a1574b6686bd2d8e1684015809300e20e1417e929281271574b3c85572d8e0014049844906de3272049c09306de0b146558cb7041214c48ce409393c20e14038402b80021574b6686bd2d8e155c3a796790e3a16840d980932b3200ac1c28136812700049498315070a0d24302813504ea14b404941b3ad8e00042d096cd0d7a15742ab866b0e9e59e438e86210c6606cc9498315070a02ac29689c68367000438e959900560e140d980ff02e100ae35e9561005607941b793ab058a09bc9398ccc85ff2a34551837715b10bf6acc802a85ef14cc42688c508821422179c00115210bb611782330ced0b9e1d4825280ef025c03b42d18ea633e2006c74b15f20b4400642d992e24bd4a3282e1279d0b4605f82d101a61d2c3a98af315f22a7c98088c510ea064cb8e82672dd62bc2168c0bf0e962be447b8d9d00190af631d86cf06de5d1a112c65b04490a9e3578ddc851f1e34a4d42878002034a0a3c1472ed50a0e1758000800752e4ae4864900050a0632b85db0b6e5c7213ec1650612218435186ab109e46b430a860d2e5502e61bd8c42801f4d5c3e2800f0171098e6c784e3058d044e1b78112846f08dc131426f8bb6175c66642698ab602fa130c7e902f5086623d840b25b902b6056825b19e102b639180ad0abe1d3c1098ac082c7004c2c640ad99d22b0412d8cf1000202b45868c9106de058c297821919e609843a692950e5233b46778ceb116e18ec3298c850bb621a42b0867482c702b40b18ac104b633c400080ad161a32441b7871f0aa6482c87b851904d204f43a68b5924da33ca134cac10002096c67880ad161a32441b78ced2abe22bc51f977116b2220c61b40ad9582096c6788ce70a5a09bc648836f04d2482c0318cef015a33b2134cac104b633c41378c9106de339c1348ce90a5e14cc679874d252a33bc6768ceb186e51ec2ed8653190a0b742b0945884df05545604269958200040b08165285e3242130c25b19e21b3c6774219958233a42998ce700022c3410c425b8e9633cc15c8218839703e453f41a98b1e177c43e40fd909e1da441c95d70ad615a407e84bc82db220c55540d3822629f40698a688227155c3a6874b14f25b1c0e540d394ce03e453c406384c2069412d86710ea6073c167874d00c619842a9852d1e160e140b680d280c709845c181130ea60dbc031819f04b6154c29683cf02ca43f2089c00104c22e0c32482cf27de1d4c0cf942f034a06ec12d852f0226023c6628ce506261974a45844500ca154c29681408227000413081a5033e096c2a985590ea614b41678b83285e0e14089814116a62d1c5ab8cdb1691044e330864927de044c03285a1228610840d440cb84c200040cf942f034a096c3a982cf0aa6014c152852d028224dc49580cb1295034e29680d284c7125c4d642618112096e2a5875100b5095612a89031732177c5cd4255972611c45c840cb86de032a129c25f1a5d0936367959a8493198421f4247848a29f45238abe848b041454b837d14cd08f6acc9292847317542ed945c813f027c556422b8cae1eaa009c7550025072e53d8a7714da29d40e58a66844f21a405742258b22093c93a40138afe004a013c8830ff61ff44b1884f1079000e00180268443000c12d4211800609a20f4c003051d022600180888017000c00541db80060c120e2c00304c1063e00186828317000cb2340ab800602aa0bac0032d0905c6001971482df000c317416d8006108a0afc003111d056e00185ac827b000ca86413980060e9204bc003012d04d6001841e825b000cb16412b80060c02093c003099d04660019394820f000c083403f800600fa087c003253503a600184c0816b000c31a40b180061b2a057c63b01f5020e097811d0692057a033c39d0921015e1a3834908b9008e2008c2726022d2200ec0b1058d004e3a78013003a122401180570ae203a43ab80670a4e33e4243808302fd026667a8ae88107129c2af954f0132020c04fca9901f22b32041d54f094e157c04187f501f205140f4408387f6020c58388c50b221f0cbb88a788133237c5568abb028a0b1202bc023003a1264293801301321d5c0878057015e03e4093409995c22c5c5688aed162a2afc05a86cf02c2059c0b4939b116e1d5c58b8643162a247c48d855f16225da453e8657049e258c2c985950ebe1d6c3d9878f038a3a3470584e50229015e04f80570131043e55c8655023104161bd8a0e8047008c91b40e98abe2c5c5688b152ade246c25381452a9e2c2a02bcdcf013e015c46092fe804700740098571004502d65708b1715a22bb42558b148133195407440258d3a583a011c1710912149c3ab93f3004a02645878b1315522a4c36983352a9e008c584965f064502663ab855f0132) (ReplayFast.packedGroup 6 0x5a7c00f82ed0cea05241fb8ec511021f1414281d70415007e32985db016e558c33a401b80a6000400d82df003e015402783610c5218cc21e401b80360e1c00f8055009e588c0a640218002016c174857103cd007e00f829b0eaa008200dc06b00d2013c028806d00de06bcaf785530035032e424963480430084029805b03a257ba02dc54b00b5008614d801f8196014c0008021003e12949f9815102f9032e065805282a301540278661080a110a09bc6391e0902a6927873880a7014c48c80a90e961de2054c0531232023448980a902c205e447881372bde074447b875311d624341fd8655056504de0298919026e1d4c4864137815205e4478816100a6246404685dd0ab223b2054c0531232244c046806b00d201b4037942f0ea64c4c469817b121a237406980a911fd014e09b892100a6243432a863b02a205840d981df11c605e442388f083bf05440b081371242013c46e80bd2ede233a0d9c9210a5e57bc0e888f70a6623c4532877882a348dc0d9405382a212943ab88f700a6241409b892102a205840d98a6511e214cc39241b3826e1de20a8c75711ee14bc09b892100a6241499288c10aa623ac60b88f080a704dc490805500a65d3c32f85d30baa1de448987bf0d7a1b3c46e88ed1abe4abc47888a12dc2490c98080d2826f04dc3a6890c826f014c09b8391119d04de4898665120a329c46e41138dd2564cad94107822651941f992f504761c0433396b508e61fdc0a880852b0211cc3fb815128ca1c0433396b507e64bd411d808508be2584a31953303be1b8420184070162041c040803105ca25c2089d46507e64bd411d87010cce5ad427d845d1465043e3a5800481b70b9c94840b392921ca2040c6e509da02c2026c38d051d012e296849a805f1b9412f8253021e031a002c74f0aae02fc2ae96c70aae1d34b3c8005009600bc026808101b600041638dc90165036e0008ab881672a3c069833506aa2c12040c081009b5b1c2ae8557009600bc2d0874d000a0b1cb6686bd2cf2036c0598137009a1384271811318a104deb63855d0e9a17dc2ab804b005e0014b3c8ba32156321c6d687032a1d0136b3c855d0e9a155cb638005058e012c01796cd0d7a036c05985a10dce01340898c7d026e31d2026d6c70aba155c025802f0b42078c3a696cd0d7a28b43a78339055a2084060804d2526046c08e849311ce0ff43c0404d8cd60e0c02689f91741012e025874d000a59e40008ab9000a5dc400081eb0e9a0b1cb638557010206cc5b78d3f17d60cd41b6835483d71d3458741b38e9a001416384e3010206cc3a68005058e1b3cb3c88b51b921ca20d9c00110b20d74547408180021d340028aa480975dc43a68005058e5b3437386bd2d8e155c3a7967901b61684040804b0166044c6288c7d18ea138c09bc63f0bb20932089d6c70e9a17dc163855702262dbc69f8d3b06f208242ec919882275b1c3a685f7058e138c09b82550226482209bc379232647b4104925481670b146548c2f16a2332c32d820909c61702040c3ef0e760134949404b8e9a5b1c2ab874f2cf22e8c8558c871a8e36b41048263108a464a002d771000900be06293112e161dfc1c380810c0900ae10b8873111a0314015965d049650aa015c5910ca6176c10b887110e621fc44683f7256d00162ab80050aba5b3437386bd2d8e1d3c3a696790056012c0178b5516e62e9c38c82dd09c602cc14380dba86a4a449d5834724a502ce5ce8ba70bb6194c2fb8b952456221425a81ea805f155c00296cd0dce1af4b63874d0c7600bc5cd82c516da138c0598b2501a60dbc902824d0dc60952059d539277e0d72017d6cd0d761abcb6385570e9a02cc5a98b7101b622dc434802f128a2d8a06dc63b2a86034a017c9430baa0954a1a95a52a520bcc1d481f516c60db401789c116f902ce329863b0bb61b3c64284e909c6139c49789330f0a4b6495d8205116e571c43480db0ce9012e5a08b3b167e08b4642402b8aae5b3437396c70056012c63f8c81189e18ec36784e32576093445a85d512ae2164639943500020bfa025d6790aae5b1c059804b191606cc45b81370baa255c63b943500022a9a0d9c63b2a862a9a09bc869128a310a025d6790aae5b1cb6680b30d7a176c0258c55026e06cc4544137a55e1b4c09b8bbe8367176c4348945188904de27185b90d32215c63c404b8bb6195c31d86cf0f0a4af403a8c8500960a2c10188b5056a138c273945f10b225dc4c0969e81670b146128c33075a30c2015d6c72cf200ac05982c50bb65c741048873111a25143c28c9e816700ac059855d00e20de42ab80052d9a1b9c35e96c70e9a04dc6e281b31612350400084e30dc61c0c90b41b385ba0de431d840d057a233456c8a8d116a1b8c0d941378aba01c416e83790aae0014b6686e70d7a5b1c3a68385026e18ec20682bd119a2b6454688b5275606ce27188590b92010a09bcb091a82000427193ab2526476438185f72b320c8486140b38aba01c416e83790aae0014b6686e72d8e02cc0b088830ff24b043f188bb064e0cd44668c131a82168427191928167157403882dd06f2093c32b96cd0dce1aec35e96c70aae335c04988bb03660484acc832d0fca1f843e8925b053a02cc0da8385026e4a4c31d840d057a2a320d9c07106f2093c32b81b901660a743e6925b119a)) (q (ReplayFast.packedGroup 6 0x4b4c4d793250e722a3432e80d3027a09649cc82c1258604d4217842d2c261d1428f8316844f1d5c00641e9844e2a3c92c800d05e608dc367810f152a1ba446888d504822a14271853527ce15a42b5826928ee1ce432e81e901a509a636788c3118221643b3941b134109061798405021e2a5426e8ea0844f496400682f3046e1b3c0878a950dd209042688a8d0d224af464285db116e15841134241a4b2003417982370d9e043c54a89bf150908debae8a92843f041453f41e9818a29fc1bd8dc11501071e3a7800c8387465c8df828d202d06ae240839a834b0c4c68441178dc2045a0adc6d30a0501de0ad8076830714cc13e408389ee020a0bdc6c303d1001e03e800682a715e4192414f8c9209d20a1c559038d04ee1b7854681d303a42be406980d20e6a094ca9714fe0db455441178756053cb8240b5922a2c52025c4f508e64e941f4804a811f02d41b7808e81bf05ec23a4087810e06aa06ac33b12d10126374837d103a5b6a01ad6130546045c0d090fd211200d418f81c2806b00040c1815301be069408b91090342070c844804905d63e1c01a813b025212e42589103220e10941fe8493220a087c88080d504d504a684490fd05d60cbc09d81290f461fc49448c0d21ce050c86e41c3870a43b20c8c3f30482253a0a1c2a1046d045e151838500020a8c0d082eb070e050c0c881170312070c8f741aba32a021c860832123b506467be81892175060e0c88183068606247b84191a0663e1c08880a30322060a08bcf7d1f5a3e1c7e383531f6d045608a8283022d017e7278eef1c023b4c02f8ebe806f00dc2ca85930ec103f62ca85930eb9003605f81ab0ab603f4069800d15660b24579915903262bc40388a9e81fb03f40d5c00d04e103f6b6280be801b4fcc07e81930d9e0b245798a9f001a2a2419a81ab01a6597c578833315f209a494a433385922bcc0c980fd0d9e33620d5d3af26265dbc35e81ab28761d62164ca9f0e9a2be416480d3020a03f40c986cf138a20c2164c2c903261d345f9432ba9fe0df4353869b0d421aa4b3b4329857a1ffcb8742d990b2205c37296d50d92274a0bcc577093905b6307873881fb003457b40f582f203d40b6923c81eb1b3c19481790dda138c3868aed07fe4aec45a88b901ea20dc16c80fc8653228c3b38327a8362b420bcc64315a105b60b086cf257622bc98695d715da05e455f8a3f2ee205b40694005864e374c0028ae0864f1d2c19340a593aa0292017c631005d0c9e6e98ae0864b1604009431b8caa0fec17382f6861718e42c7871707f656bc0ec430980022b9a182c5d90bb6332a143c28701a50b6618d84bc850f0b6405a8b4716a60c2c5a584e3050e2d543a98b51060a2d5c5e58b44860b0b64143830485b30c2c5a580b5168e14d416c4287864a0c2c5a58b530d9e0a1c17580b5168e138c3768929124a15ac2b481bb037a06fc2228327116a22bc41b885924861c34957823307ba58141848b4d0bbe2d44044874d16ae357c39e8b49063e101425f9504861324a41858b4b16a60c9405a8b4709c615a4367856b064e22d442c92af07ba06f40df89250dda1c34119877110f622bc921859f05b20c2499285ea864f2d4ca0d8b44864b0c2c5a58b530d9e0a1c05a8b4710be217442c8767255e4fd42ea943516990c2e2af80b50082034a16cc10f16ad02d616c8b57016a0c1216cc0b1016a1d4c5aa40b185b202c2180c1a102c50b6605a875516a902c65a880b1169602d45aa8b5305b223141f6975d16910b665a985db169621a4aba8b44816302d45aa871b058a1c0423986dd05b202c205ac30b169602d45a8863b16a61b3c391830116924aec457924307da00145ab4301968a0c2c5a58b53016a2d44224895906010c2e2af8b53016a2d442538925168a051448582c4816b02d43ab8b4a816b02d43a68b56816b2d4c37486cf016a2d2400884670a660c2c5a693f5115e490c2ac932506470b1418cc10711f10c2e05a8b490a660c2c9698b4486174c94b7182c4816b11ec38f8b530cc2153466b840509a20b140b980d300022cbc4498b4d0c8a006c05a43098e4e221a182c74b16a90c0626882c485ff56cc97c8b0685fb0e0cab042ed84065baa174c25f080e02d2101c05328a505ae32b824f0351044e378837d2db6231443488750c7605ac36785db01f20704b55965d02261df410182b507a22602173c3fb089223f2172c543020d0b4e567874b15a1041e1e38106857b1974a2540db8ae215fc2c1857b02c5006e00d80da8103006c040402f803600ba15dc01b0a79058e00d81628433006c10c40578036015a009c01b0025029600d80a48537006c259405980360162139c01b04e506c600d81b0851f006c4b24285803612320a7c01b029d09d600d82d2802f006c00b40c78036031a137c01b0909098e00d878084a7006c3cd422d80360cca10bc01b08b9082e00d895e840b006c30b41f58036232a0f5c01b0815079e00d848283bf006c4a9415f8036057a0ebc01b073d06ce00d894682f7006c49f4151803611820a6c01b09d902de00d85c4810b006c498406f803648d2036c01b124501ae00d891080d3006c23f405b8036243a02ac01b11f5014e00d88e680a3006c23c4031803600c2027c01b0109007e367863b257622d442c88b710d221d42c886530bb61e1464286eb2cba) (q (ReplayFast.packedGroup 6 0x125c0e88387039e09dc2f6855100c21d6438d864f0315018624b827700ca1924a5d8278809b04c433782530556132c269826500d9011e0d0976e800f0e14003403b850e266c5c64007808e00040e6800702f5003e066800f0faa0492003c1a1070e001c0cd80470346074401d810f009a436c87590e300c23f92026c001285e086403b84a7054a061c06a81c3028201c404980f3009a32ea079c18705d6141497a82c50df208248bd91711fea3ac482c822f019a526c23981db0f0e1e2c08c91550f7a202416b81ef10360dca026c65d26021bd4462887525ea0b141048a590b8641641d783d309320132049cc27185214cc61a4071800250bc15280d502ca0dbc0388c6318ca31643a9801d18c24bd4ad98c5d118a176c4349575187101c60498d790ea600746bb807125ea35b2049c65d260203e437a88c90126082497a8d6881ab0a1c0b28b35170203e45be4077a012472c8d3918300c308bc428403b800e011c00081e3008e000435e929309a61334ab0819b0dca068401d816d27a2294444b403b808e000435e929309a604c40cd81a10346126401d878927060a1201dc04700021af4949849909a6133438095610dfe1adc25381a10336068c0e780f302de2d740238001000e06842238387054a066c0e893ab015607dc2fb8651051e0e3c1e5804d0076468c7ff91bb237247048db825506ea16f4383963b052628f46b4830b1b3100ee2fb8851200e404c8089019201e052412a83750b7a1c1c01d8a3d056a51d2026d0db22e23fd48c7918d019a0132003c0470002018400386792ac1001e0308047000206840d181d108e6001c18782e100ee132c06a848f06190356000976f0b42499c94a958f0c3253d43ac407783460184023800108e6001c18782e10d860e1c0d088f9043a56ac03b806c800f08d424b9279051e001c1df4061808e00040e6817a808f06840cd81a3070e0e1403080470242566414d80d482434b7423d80d50c66189c0f582ab092e5582023c0470241035613595a301aa5dbc24b4121870a068c0e881cd024247748f8817f04d605ee0bd823c82ff0bac17895a32101048608786fc808f018410083850342066c0d181d1070e073c0909017237e47748f88047019a5dbc24b916704ee17b401c82ef0aa2081c135821d24365584214926709964852090c121021e050c006817f157e2c5455586ef05ba0cb423987e50fc20c6443a876716165aac67c8753064e3262030c38503a200340d0819b034604841c382a501a6070c08781890dfa4bd40a1817f157e2bb458a8b0b15561c6403085910cb6082416e90db22f6024ca5785050e0a1ab20bfc53302fd06260cd923c80ef19bc03b416da1fa3f1c0c491ee82bb057411f8c7882bb09f463d8c770dd21b3c0b68c5b02ba31d4550827124a214cc1454271800205b462d816102ca50bc615416d82ba31d40b6827085171d5c633416d82da31342a7828b14ca30aa145caa106de057463a8c7700922e0c59c41c583be27cc0e242718e9a31ea0b6c23f18f205b413e8c7b154214d43798987131631dc36784e304e24f9c2b493eb10b21e5c06c87090e1a0f74119800105d6581213ec15d0e9a31d211fc15d0ea631d211bc0410ea22294109416d98ce05743ab8c7482bb05740878c7a82bb05740b688af18ee08dc4668c78846f08dc3aa8c66846f05b44578aa104fa1954145823f057231dc62d8c2b1352060c1be88c5167221d42ac82a082db2a8413e9243103e0a346338c77046e1954374971707da14bc62d816d18560df41508b38851b2a8413e8c770a8a490c40f82a116725c4461582b918f21b3c14642a1840a16fc639428da57a22d442c88b710d218ec32a828d0542319c63b86a503a25be463942a185be565ca17953f18b50a36550827d84fa31da145cc790e82550c9f98c2a84fb313413e8275187909f639a8c670eaa084a11fcc77047e31343aa8c3d18ce09d629a84e3179508fe2a7940a846f56cc63b415d80022a820abc543078e0b9421d830109ad045e0fd8117009d05461a48347009d03ae07f80a7047e4a4a035c3eb1ff60a2c8024015846e14d4a55400b85be1b943909299014a18cc035815709260054212800b07de14042c385730c0901ae1f782df0dca4a4c18a815d047e013c0a8896101d61404263806a8487090c4c64069806204cc093806884e322d446193e483ff09dc06381fe84d700040e5418da88e09ac0c68ff122320a34890426ba0c6416c1468fdc84b309741b2971303bb0974b8181dd04b21b640e8875883bb07741c4426981b61d620eec25d27be09dc0ee836084b3272cb72924c848333e4224809f813e2b4211bcb810a622dd2113c9c31555087e0878abe83d308149928aa28397072c540822703d208dc10f87230a59041e1e38107102508de06d821f83962a0410f822785722a4a10fc21f0d9e0bca10fc1cb1502087c54781e9150e043c54a8331257a2a144579243044e4b4453f8105040a0b0a113c10f11622a520e5c10f152a072c179421f843e1c6c3908a9315022a0c11381e9150e043c54a89fb1069087e11b8a9303da07a45438a8307f61d5c006810f152a08dc54982f30dd214cc10f93f902c2355c750421f821e2a5410f8649027a09649cc82c1258604d4217842d2c260c5c3a242378eae00340878a9503d22a1c29986491506) (ReplayFast.packedGroup 6 0x6ba004c64f2eba53dc372871b007a59c413f827704be0e1c1c1805100125584017811d093205d41cd805507c60602038c5df0da2112403887c12ef6028c32b88170f062234454867d0b720ac4a2b8b7480ef35941888d3c80e318f40384027a9ee01b4bae864f00a61d2c04680172e72009a038c6d10bbe1f04bbd860d10d9009e31e80711aca33440ae8b9702ca093c32b802680e3112431e8071186a319403b8b4280e307cc224863d2dd601c41408d6d058a01de38b83fb02d501c60f996eb0bbe1b4423984490c7a2e045cf871707f6194c4a281a90f822234125855903ca21cc42c827905fa29ca035c001011a1d2c66f864f002e014caca8d7302ca302c0f9806d1b46190403584e31a925ce403b406b80a61d2c00b808d0c9e302c0368da30c821b442c781f319be56546b9816519120b740358111041e3524038929305c6080c03bcc89174a093c44187fb04ae5bac6d74071802e1d2c64486ef011a337c197870d2e72276c451406d8dc6551c171838300365562035c74b011a337c6058c8900d64a44b9e848b09322e941bc907c80d702343a58cdf002e014c32795951ae6322416e81651b46163c368820f1a9201ac32781f30e364f3417182ec80d728f42ec97272e722e92029c74b00a63444325806b29ea01b41c186e32ab20b8c00d406d80a63444325806b2a8e53d2035c72300020b4a029c08d00a61d2c65040538e961d4c029975d1a01014e3aa872305a6059468e80171a1601ac02980ac80d757649db85b880a718e42398c470dde014c27085590dde1c6447c8d192e52003c5b34053894e2014ab9963b115221d42ac81c10632346200bd75d00d6014c15c801701c101ae00b8d1280a71d2c00b8b1500a6005c56640538ea60b1c32a8755032618f422480530a6621841fd884f10560bdc20b850910d2028c35381d90126258a029cae9002f1d4c163875503261c6c14182f300e2005cbae82b900ee02a4224808f0c9e231446381f310d21da4aba85d5286a02440368d61026e35a4029853500d5014e22488692aea1754a1a8d61026e35a42f08a050caa076411887150ada15a40df81bd028e138405094750f0e1bcc02988a70cce080417485d102b20f0ca008030815333f40c18c9c812314cc407408f83264b4439f9238802f024414182f300e22c34047874b01220a0c17987550ea60b1c0388b0d0f26005c932873104e5005e00b8cab06f6314a00bc44f0326112432a8535045202a40dd84e10a52005a048c2b90ea60b1c03886550eaa064c0488533011e18f422483fb101e0bdc97f882910d21a84b5781d912c6028c049c2b1049649ba048c07127ba01b2047c0b9193901de4da81831401002638d830d252602ac108800880e31d2c0468ce300e205840b284371aed01c63a58d2100e232346bb83fb011a338c38c8753058e1d540c980772e722ea412788830ff60b9c3d58da680ef1d2c3a982c70cae5ce45d4407185062724179406d857232da035d4651a51017e143865d06fe1ce46118123101e309a029c0cd01764dcc14480910f5500962ac8007020e043c005826b000207441c381cd039e5dc412c80d3001a091c04f802519321d4c1208cf90c7a014c446888910e6490c17f8b152e962aaa029ccf90cae19d42ea80cf0c961b6c0f692cd0b6207e424583e109ad009636b939b115e1fbc9218abf26022a5a005c10f004a002a025c047185e02c41828a58808f118c0c14025800e0094b89961305210096327838727de53dc372838524de273c13b825f03ee07f414780250236126404283b904c5009652b83a703fd003e337802a801715640078025033a07443ac8385000e0e1c0e681cf00be558408b86bd252603fc38083590dca1984025852d00a60e54153843f0016011a02fc473004a067400781d10eb20e140038387039a073c09c80f1020e14b4023810b01d5011e330835902fa014c529809d087e168402f818e804b0e1400381b9004a4a4c35e82e105c601aa012c00703720e140e681cf004a03c408d804700d703040d8404785c236aa012c1cf039a0e1c00381d10eb21adc1c29561004a003c02386210c5207dc1478b890435011eab086bb0d6e1d64372818f008e135c29688010935011e2649504804b06e430f8633025a04d426b81911429003e930800f051e001c128400f800e11ec0bb871f001e137c1e08080801f0e140b981770d7a558494981f10062079c24c847c800f01b40d08387008e0a94003819b001e043c0a18246801f003c03681a1070e011c15280070336068c0e88001285e01ac3a9874b28161e4c4f5802500e2047c1a8809306fe337c97a82c50bb65c74439888d128a3282012c9eb050e264c97a837b173e2e045d285db02ca28dc4a283fb111a222c012972e80d7043c0e8819b000250bc0d08387008e0a94036800713d60e140078131034601ac04792610a5a264c8c4831d23a101ae000814101be14b2007c06d03420e1c02380070336068c0e8838500d60a940698001285e043c035828701a6003ca058076801f01ac007837b1702059486f831d21dd003e59a8165001e3fa203bc06b0eb2023c338918b201a43dc14f91b280e32f7c86c82951fc5003e86f90e90446003a036c1cd026601b400081a1070e011c152800713aa043c123406d839a0e140bd406191260b12023c10f008e)))) (q (q (ReplayFast.packedGroup 6 0x5314558925904ea003205cc10f020d02be17580b905d616ec06080af019e1b4c9e182010722034c104810a81831b4c31d80c127b65a7a060c2eb01730cd408540af8172044c2ed86e90caa03040578a590396034c19a8d812b0e12dc9e141138172176c36981cb015f1cd4060810714b2524203ac65501f22a8c2ed80af00ea1b3c42c969f065e1cd433882b10712074400540af8c7603e446d88d90226034c2ed888d11865974057971705621114297970a815b4e049de4077844e2c52023cb152c8a2c4400580db0b3e02d458a80a90c7e1b5416c8c108023308c03b810f19421bd40238c970daa004408e8c9500ba324c09082c509a202b408f8886824301dc0878121194104760878ca100ee04741628121808e325c4498c9c823b00443388047023a519497a815707e24f4a08ecaad00c3157c2574011821e328403b8c9d1936011c64b86f5133e268c00880ad00c2324c08e8c9509c614d4556863f0daa4fac0de81bf049a4f9c2f185e5267a15a208ec55f046e2ab2030c011015a043c65080771936011c64b86d51abe0472008cc9d1936011c64b810f194201dc2ac80611926047436a86f50022224c233832280c31344030405d8a661a42023cc9d008e50d402e810f194201dc3678121058a17bc93d8c9a80bb043c650837f0245011e3268bc30dc2017402388c3024901765e1805d00ed04960878ca12602048ebb8828682435cf4a1a851d050d047e03b86d50d1104763ab8c94811f1b84023405d86e22ab202dc7570e9e337c047805b24b232d202dc0db0eae190c1fd805b058e1b3c66d939b195222dc279890b0a8620a416280250b1a30bc22288930826332c1ce86e127a1016e0e8805d0a5e0fec47a865501b6190c3a7855f00b61ba4367939b116e22d443488592d7608e40788dd280b7017429783fb11ea32ac61884f30b1a115c08e8793018a5b5c097821700b60136106804c823b1bd402e852f24f64b4436688c51052014a07ac0a901ea2c52036c5270abe03c40e8806c808318743188278801300240204119801209a208bc00902f1042e0048128820f002464c4105801252b207dc009278903ce004848681e3002410940eb80120692070c00914c5037e0048dc881ab002450840cf80124c8a066c0090b49032e0048d8e8183002455440bb80122af205cc009161102c60048b0e8157002460c40a980122c5a050c0091a8d025e0048c86812700245d14091801236ea047c00919b902360048d70810300246d640778012327a038c0090a5901b6004852d09e6004a035c4590491019e0048dec80bf041c17292f528ca04bc0b1823b042d015627f84fd00a9014e27981630026111403393d080a300240878dec80131d54004404b8b2219644b1404790b21f7c4e1963902b50106a568dba807b036c932402f82ee0202015c5d50bbe50d40ae40278cae4dba00bc63b0195003e087800b8eb200260048001005d002615c800b001e009c00b800901f200bc327975d187214cc0b283292e6a2cc2013c017001203e40178753004e5d74b9c804718bd009e00b8009005e009c07c94f72eba01b4b9c8c5b08025d62013c09107d9003e00b8009001603e401787530e6a31ac154863d001e502c011c5590185003e0048735002e0aa407c802f18b20fec0b2832b2e7200ea005c0090ea65d740058c951982358c614863d08e6002400b85590dd21c5418c82c50bb62964007400b805e00243a98735002e009c0158473004614cc01e81610ab2002c18c86c12ee201b40258a3c807b326c1fd85330dd21cd415993f90cb2017c1028a3c805700243a9802f004e008c00b83ed0122308c23984a7005e002400b802b058a00e62ac831880570fb446288750122195429985db2d2a5c74b1d82870f765cf464b4023802e002437487350e2a007464984490c7a00e4462971725a2008c29782050cde00ac16240398c7a002400b8869047203ea013c0090ea61cd400b803d004e00e400e40278ea6002401e80271936531432e9739050d009e00494d9002e1d4c01e84e3110e0244a368027192d00f600494d9002e328c654835b04b500e613a8c92801f003c143402f8ea600bc565864f2e7200bc0048735002e027c54c825d04c20414a338ac6805f0ae4bae87530eaa00340178009002e00e407c8a9d005e1d5400680090e6a0c6c67c4039802e002455c8a6b156100be15c802f00121cd4168402f802e00243aa800d0dd21cd432a8449005e177cbac8ead2aea0e74446888910b2490cab989a909c21ddc15c89fc805f005c00482b9156a03e455040098dba0234004874b157e005c01787190072014c31e86710e365d743aa8aed001a0fec1888449000a11ccbb880d30cae093c4b88d6f0f722c2a01cc75300123492017c0090e961d4c58880270eaa014c31e80090e96023400b864f157e003458195950e321124576973907f605ac069402780da07b2004c7550e96002436e808d198e1c64013805300021d4ca058d9118e2356c2e583fb0e6601b46c19739171a220c127822b0ff5009e004808d0ab20102004c75300a6157c3a5808d002e1c6c03584490002193ca7b81f32eba01b401380770bbe01c40f2803919fe0024b09802f0bda09e404b818b29765a2c03d82ad19ee452c911901d238a08540de84e705ea467a017d613070e0e0c387830d2b32) (q (ReplayFast.packedGroup 6 0xc58580050e02014c00985d500b649cc04781e5008233fc01f80ab1299004e0018b0b28ca0012001c025015e009c0158009004e005c2dd8b150d9e000c57687131606361c31f95e9004a00a467f80d31556004cb9382dd0a0e0062001d259001a000c07a8ae08007020438f9263005602142ea8025015e50d46c38701279a014c041807f05c601d41e28003010d021658a926300562aac377808115a2506c45a8859116e1e0c3678025015e1c2c197954716065dec0f2805f0bda25d2040d2652de6001202bc01b004b043c0128047804e0012012c0670102151401284f302c6011c02b83888103009c0154073805608440b880ff2525011606d8034804f4fcc000810f00e64fcc0139237008a0b342a494cb03b901ce08793f304ba009c91b82cd00ce532c048406f81fe271a02ec1cf039a00a4057802b0f6e4a4c14786c905c601744e78097010a0f9c037839a80bb00ac94982e3061a02bc01493ef04da0202026c0af014e028c0cc8197027e210c08a80d7287e1e52015c04d0002011c015404d800209ac00b836d017100ae0878001020e000400b802b04d61b5c16d801700e6033cb74402b84d601740008aab00561b5c00b80050166034c0628205144e0134b6b405d80021564002404f80ba50d201bc0ed009d002601b800880d701ac00440b1856e0022031c063001102be167800881570884004408981120022032c065001102a65c18008814f5c0c004407f80fe0022050c96f0011025e064800881274cd4004409193620022047c3b10011023633895b8810f07d400440838be20022040c15f001101de09e800880eb1e64004405f9132002202ec5ef0011016e347800880b3198400440538cbe0022014c649001100763a6800880371d5c00440138e320892001c1530005003e5868058801710240d5400980160024552400b82aa002a004c00b02aa016c588800f0012034c16386cf00121f1c565400f8016016c02292c88017004c005800e8027003c00d8545094e016c2af801d001213cc0e88013058e00a43678cf9000205941b7947b0dca22dc45a88af1172501c4148859261a1eb40888053027606640ca80d10f2e07243d78853021a14ea00dc05b001e157c00d405b8e9e003a014c2c70dd250dc644401d801e49643a7855f003a03c4573401d803a016c9f98308803b016c65a801d00120dbc573401d80b600a44578a3f15ce016c65a800906de0074b628a18803b007402dc03d001d015637280250a9e1c7cb6b81df09760b840934029801251c467d400b80b60042004c05500121cd400540098e9e02441638105001202c43a780910002025ca13837f01250026004854301b6486403a8029019a0152014c52f0e9e024416380290d7a4934082402980120b1c3a78091004a025c082805f01020b0c15d809301564c049ae80288013025c0048055821e0242004c009014201d4046805501960174049837f10c2213c0588001132e50ba02ec009284e017202ac7350abe015203ac009161a017600080b080ab03c40584009821e00241634047821e0116167800b00aa0afc06982cb070e01140028017048e33e408385450c76058ca2f81cb0106085a022c2cf0016015408c82bf0706099c0529263249a4fcc17c84770d6a1af498795a32662136c0438aab154a2a6c54e858b153100ae0128004804f0e1c12c819f246d006e0788005800a009c3ab800d0036043c07a4027821e006c0548b150d9e005c588863b0056011c581973d01a62aac12382dd004e5d1a015c01b021e2c4458a80a9002e072c07d8101116a00ac05a864d011e2aaa015c10f003602a400b81cb020222d442c80768037005cbb880d3003600ac55380bd02c2036c022852115d10116bb880d30cba043ca62809e8057043c08386cf002e03e400d81d12ee2034c1be86f30cba4b3c46083570396230c42c88c510d2036c3ab8cf90c7600ac2a496ba8037006c00b977101a60df4379865d259e2304087810706ae072c1678767006e010e9fa815d01f22bfa01bd435252207f4aac85f30752097c0a7826e8037003429a86f3002e5dc4069837d0cba4b3c4608767118621644628869021e00dc0838cf90c76010c9fa8aff03fa006c08d80a68037006c17d40438de603e4271802b008500de00b81cb0f22037c05780d4802f00dc00680bb15762ab40228abf00ba111422d8ab90caa009c00b82390182001202ec037001a07442a48163008a2afc55680bb15761b3c01b800d09e6496400285f9156101160e38037843e2aec01b80bb0e6a2ab4a0d88af2486011429785330a6a2ac400284d1058a4be41238405262209cc34681c4808b2aec3748739264a197416280d3040a00140088abb09c61ba405d86cf11c2237ca0d88b527ce2164957856b0ad21c341ee80d90f2e08cc98f403795722aec00880bb0d9e01742248430804f043c04f87f501721b3c38980f3015e072c95e88b7116a22bc3e8887510d21f8c42c8a3f0216247c55f8aab05ba033c022977101a6195c127971d004e220c03a81610cce48f457683fb12c605a40b387ab0b2603f401b8b0305320a740fe92910c9a293c15881d51c1e0104174820a821722bc921810f0caa1ba496780cfaee2091a03ac075161502be36980af01720db4162810f019e2ab402ec6e90182374c268890b1562017400640c18caa) (ReplayFast.packedGroup 5 0xc4038806e800f000401580af000a5c4c014805f014e272c0fb8631000e003c1838072801f00140b99713000202bc0158087051e00040078005033a1024035400f833e0012004c0010151001e01587b70c6218cc000825f051e0e1402e9293018e1b246dc4005800a036c002923d00e100160028009000e00d40dc400980120004044803503690026000801a800b018c000c05103a201440108001036a00040228050800301443a7855f01e2014400084f30a8600140cd81632b46052c00486c3042e090ca7c400980a200042798543000a066c0b180db2b461b949e8803d001e0564aea914f052e002494c400f80a2000400295a309e6036c37293d1002200f407f83a9001e19340b8401180a200042798543000a066c0b180db2b461b949e883e9029600f430c86250c521b7c94c82972baa004400981fb006e0e22009c5b3016e09ea008c6e5060e0d1c2d5808c800b0144279805103a2150c0738162800301440e8805101b603dc002805101b600840308011000249640098297138e026c06386df02a213e40b1401180a249640108017000a006404a80108033014406d80f6802701440e98013002f014406d89c68027014406d80e501ee01f403d807901ba03940288095004249640028011852e4ff4019400d8186004c0c9802b01c21b3c0068cc718e20dbc0598b8d00aa064c00980e10d9e0aa49cd88b90f5a22bc51f800d198e0dbc63880b30b960cf429f886708de092c033804c801b005c0c9801106de51ec4578a3f261a012407c802300260aa44bf803b067a003445980af049603140494017832600441b780490186004c01580550075004600881930d9e030c015801718521f1c02a8286802f064c3678011273622dc32189a7018611cc2538013196200e4162814525f6012c02c824b015e49c44f540138aae030a006c0bf0e2603e44c1866f040a007c634400b899a132c005871f0a2e00ba002c051000a157c0878721014a000c00080f105be50bc94c800900021b942af80f109e601b49988d268013000c00086e5034e049c3c440058042000e012801d0006009c0834003808e000c39a8005004e005c02b800d00120dec41a809e801300140138057001a000c004853303d2000c39a853325a6027a004c025000614cc00b802b015e034c15e88c100121d9c0214005804e000c00b80990056005c01280af000600a49f780130032002401f80f9000a2a8a01fc003160e523457f4019804a02a4122401388f61c7c37280530e02357410c81eb05c605dc03b894c800b000c36787352566027a001c025003a009c0158003161600940278b03004a02bc015802927de))) (q (ReplayFast.packedGroup 3 0x3c0c6850f1a2e079c00a8297029a03a2007c001000e001400586df0036584c04480a100e1002e00080af014e0004057802b0c424fbc002809d000202bc003801d0056006c0448389069253e4372800f005a0a5ca988011036e18140098827055e002c1ce848b05aa0ea40eb914f0162078418a80eb011607940848d8a80170014372800b022d004e002809d0c6618c4181849900d100460028007000202bc1c4801110de017a008c00100be00140038001015e006c04e800f052e120401580892a6200b43198631071204ac008848b015a132411640118002001c01580af071206141d3815101c603ba007c0050366) (q (ReplayFast.packedGroup 1 0x9c0038001000a002cb0986df0036022400480a103590026002800b0dbe0004057802900564fbc003801d0012019400d8089001a040cb0980950dca) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37834 : (runProg 6 (evenMask 217) (s37834,get4 s37834 0) p37834).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4495 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6547 := (m.poolC false [29, 39] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h64 h78 h79 h86 h91 h94 h95 h96 h102 h103 h106 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37834 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3598,Z6976,(R u1 Z4 1)⟩,⟨Z917,(R Z4637 u124 124),(R Z7756 u94 94),Z917⟩,⟨(R u53 Z1891 53),Z5399,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2718 u124 124),(R Z6088 u46 46),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u68 Z172 68),Z3805,(R Z7142 u95 95),(R u68 Z172 68)⟩,⟨(R (R u86 Z1128 86) u94 94),(R Z4785 u78 78),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨(R u121 Z2126 121),(R Z5501 u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2891,Z6306,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z421 65),(R Z4029 u78 78),(R Z7373 u46 46),(R u65 Z421 65)⟩,⟨Z1316,(R Z4892 u78 78),Z1316,Z1316⟩,⟨(R Z2293 u124 124),(R Z5686 u102 102),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 Z3039 121),(R Z6547 u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z654,(R Z4342 u91 91),Z7586,Z654⟩,⟨(R u96 Z1649 96),Z5291,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2495,Z5841,Z2495,Z2495⟩,⟨Z3380,Z6764,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3649,(R Z7031 u46 46),(R u65 Z25 65)⟩,⟨(R u4 Z973 4),(R Z4663 u124 124),(R Z7833 u46 46),(R u4 Z973 4)⟩,⟨(R u103 Z2008 103),Z5417,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2741 117),(R Z6136 u95 95),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z225,Z3858,(R Z7217 u94 94),Z225⟩,⟨Z1161,(R (R Z4807 u78 78) u91 91),Z1161,Z1161⟩,⟨(R u106 Z2186 106),(R Z5531 u102 102),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2920 57),Z6370,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z493,(R Z4048 u78 78),(R Z7430 u46 46),Z493⟩,⟨Z1349,Z5200,Z1349,Z1349⟩,⟨Z2345,(R (R Z5706 u102 102) u124 124),Z2345,Z2345⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6594 u95 95),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4374 u102 102),(R Z7633 u94 94),(R u79 Z736 79)⟩,⟨(R Z1734 u42 42),(R Z5307 u124 124),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2572,Z5858,Z2572,Z2572⟩,⟨Z3427,Z6803,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3729,(R Z7073 u95 95),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4697 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2028 103),(R (R Z5450 u91 91) u102 102),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2759 53),(R Z6200 u95 95),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z3882,(R (R Z7261 u46 46) u95 95),(R u103 (R u79 Z322 79) 103)⟩,⟨(R u86 Z1212 86),(R (R Z4840 u78 78) u102 102),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2216,Z5568,Z2216,Z2216⟩,⟨(R u121 Z2940 121),Z6442,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4242 u124 124),Z7462,(R u4 Z560 4)⟩,⟨Z1418,(R Z5220 u91 91),Z1418,Z1418⟩,⟨(R u79 Z2431 79),Z5809,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3237,Z6664,Z3237,Z3237⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4482 u102 102),(R Z7658 u95 95),(R (R Z779 u15 15) u32 32)⟩,⟨(R u103 Z1802 103),(R Z5326 u91 91),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2635,Z5958,Z2635,Z2635⟩,⟨Z3495,(R Z6845 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3762,Z7112,(R u4 Z155 4)⟩,⟨(R u117 Z1062 117),(R Z4728 u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2073,(R (R Z5485 u91 91) u124 124),Z2073,Z2073⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6252,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z3995 u78 78),(R Z7333 u94 94),(R u68 Z366 68)⟩,⟨(R u121 Z1270 121),(R Z4875 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,(R Z5584 u124 124),Z2242,Z2242⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6502,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z599,Z4298,Z7520,Z599⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5254 u102 102),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2459,(R Z5825 u124 124),Z2459,Z2459⟩,⟨Z3323,Z6733,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z851 65),Z4590,(R Z7719 u46 46),(R u65 Z851 65)⟩,⟨(R u68 Z1848 68),(R (R Z5360 u102 102) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2678,Z6018,Z2678,Z2678⟩,⟨Z3574,Z6919,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3603,(R (R Z6992 u94 94) u95 95),(R u1 Z10 1)⟩,⟨Z935,Z4643,(R Z7761 u94 94),Z935⟩,⟨(R u117 Z1914 117),Z5403,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2725 53),Z6106,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3826,(R Z7184 u46 46),(R u1 Z176 1)⟩,⟨Z1132,(R Z4792 u78 78),Z1132,Z1132⟩,⟨(R u106 Z2167 106),(R Z5505 u91 91),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2897,Z6322,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z428 65),(R Z4034 u78 78),(R Z7392 u46 46),(R u65 Z428 65)⟩,⟨Z1329,(R Z4896 u78 78),Z1329,Z1329⟩,⟨(R Z2316 u46 46),(R (R Z5690 u102 102) u124 124),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3073 u64 64),(R (R Z6554 u46 46) u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z660,(R Z4346 u91 91),(R (R Z7593 u46 46) u94 94),Z660⟩,⟨(R u96 (R (R Z1653 u94 94) u95 95) 96),(R Z5295 u124 124),(R u96 (R (R Z1653 u94 94) u95 95) 96),(R u96 (R (R Z1653 u94 94) u95 95) 96)⟩,⟨(R u128 Z2499 128),Z5845,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3386,Z6779,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3675,Z7048,(R u65 Z30 65)⟩,⟨(R u4 Z982 4),Z4676,(R Z7843 u46 46),(R u4 Z982 4)⟩,⟨(R u103 Z2013 103),(R Z5424 u91 91),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2745 117),Z6150,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z250,Z3862,Z7224,Z250⟩,⟨Z1178,(R (R Z4811 u78 78) u91 91),Z1178,Z1178⟩,⟨Z2190,Z5555,Z2190,Z2190⟩,⟨(R u57 Z2927 57),Z6402,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z518 u15 15),Z4199,(R Z7440 u46 46),(R Z518 u15 15)⟩,⟨Z1364,(R Z5205 u124 124),Z1364,Z1364⟩,⟨(R u106 Z2380 106),(R Z5793 u124 124),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6614 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z744 79),Z4398,(R Z7644 u94 94),(R u79 Z744 79)⟩,⟨(R u106 Z1746 106),(R Z5311 u124 124),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2585,Z5862,Z2585,Z2585⟩,⟨Z3443,(R Z6820 u95 95),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3735,(R Z7078 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1018,Z4705,Z1018,Z1018⟩,⟨Z2044,(R Z5473 u91 91),Z2044,Z2044⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6212,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3886,(R Z7279 u46 46),(R u4 Z335 4)⟩,⟨(R u96 Z1217 96),(R (R Z4844 u78 78) u102 102),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2223,Z5572,Z2223,Z2223⟩,⟨(R u121 Z2944 121),Z6462,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4247,(R Z7475 u46 46),(R u4 Z566 4)⟩,⟨(R u96 Z1432 96),Z5227,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u103 (R u79 Z2436 79) 103),Z5813,(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩,⟨(R u128 Z3293 128),Z6680,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4490 u102 102),(R Z7682 u46 46),(R (R Z783 u15 15) u32 32)⟩,⟨Z1815,Z5333,Z1815,Z1815⟩,⟨Z2649,Z5974,Z2649,Z2649⟩,⟨Z3505,(R Z6854 u95 95),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3778,Z7122,(R u68 Z160 68)⟩,⟨(R u117 Z1069 117),(R Z4770 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2095 57),(R Z5489 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2845 117),(R Z6260 u95 95),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4003 u78 78) u102 102),Z7340,(R u68 Z373 68)⟩,⟨(R Z1282 u91 91),(R (R Z4880 u78 78) u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2261,(R Z5673 u102 102),Z2261,Z2261⟩,⟨(R u57 Z3000 57),Z6512,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z619,Z4309,Z7555,Z619⟩,⟨(R Z1499 u95 95),Z5277,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5829 u124 124),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3337,(R Z6738 u94 94),Z3337,Z3337⟩⟩,⟨⟨(R Z885 u22 22),Z4604,(R (R Z7733 u94 94) u95 95),(R Z885 u22 22)⟩,⟨(R u68 Z1857 68),Z5385,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2684,Z6038,Z2684,Z2684⟩,⟨Z3581,Z6929,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3633,(R Z7002 u95 95),(R u1 Z14 1)⟩,⟨Z944,Z4653,(R (R Z7783 u46 46) u95 95),Z944⟩,⟨Z1937,(R Z5409 u124 124),Z1937,Z1937⟩,⟨(R u53 Z2731 53),Z6114,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z188 1),Z3830,Z7194,(R u1 Z188 1)⟩,⟨Z1140,(R (R Z4796 u78 78) u124 124),Z1140,Z1140⟩,⟨(R u106 Z2176 106),(R Z5523 u102 102),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u128 Z2903 128),(R Z6334 u46 46),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z440,(R (R Z4039 u78 78) u124 124),Z7409,Z440⟩,⟨(R Z1337 u94 94),(R Z4900 u78 78),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2321,(R Z5697 u102 102),Z2321,Z2321⟩,⟨(R Z3078 u64 64),(R Z6570 u95 95),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z669,(R Z4351 u91 91),(R Z7599 u95 95),Z669⟩,⟨(R u1 Z1674 1),Z5299,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5849,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3413,(R Z6784 u95 95),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3692,Z7062,(R u65 Z34 65)⟩,⟨(R u4 Z989 4),(R Z4682 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2020 103),(R (R Z5428 u91 91) u124 124),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2750 117),Z6172,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z3874,Z7242,(R (R Z276 u78 78) u102 102)⟩,⟨Z1182,(R Z4818 u78 78),Z1182,Z1182⟩,⟨Z2196,Z5559,Z2196,Z2196⟩,⟨(R u121 Z2932 121),(R Z6416 u95 95),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 Z532 79),Z4218,(R Z7447 u94 94),(R u79 Z532 79)⟩,⟨Z1396,(R (R Z5210 u91 91) u102 102),Z1396,Z1396⟩,⟨Z2402,Z5798,Z2402,Z2402⟩,⟨(R u128 Z3198 128),Z6634,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u79 Z753 79),Z4404,(R (R Z7648 u46 46) u94 94),(R u79 Z753 79)⟩,⟨(R Z1787 u39 39),(R Z5318 u91 91),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2607,(R Z5866 u124 124),Z2607,Z2607⟩,⟨Z3470,(R Z6830 u95 95),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3741,(R Z7086 u95 95),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1039 53),Z4714,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z2052 u39 39),(R Z5477 u91 91),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2806,Z6222,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z345 4),(R Z3985 u78 78),(R Z7297 u94 94),(R u4 Z345 4)⟩,⟨(R u86 Z1224 86),(R (R Z4848 u78 78) u102 102),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2233,Z5576,Z2233,Z2233⟩,⟨(R u57 Z2948 57),(R Z6478 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4258,(R Z7483 u46 46),(R u68 Z581 68)⟩,⟨Z1450,Z5231,Z1450,Z1450⟩,⟨(R u103 Z2441 103),Z5817,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R u128 Z3304 128),(R Z6694 u46 46),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4498 u102 102),(R (R Z7693 u46 46) u94 94),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u4 Z1827 4),Z5338,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2662,(R Z5989 u94 94),Z2662,Z2662⟩,⟨Z3540,Z6872,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3786,(R Z7131 u94 94),(R u68 Z164 68)⟩,⟨(R u86 Z1115 86),(R Z4777 u78 78),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R Z2105 u42 42),(R Z5493 u91 91),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2859,Z6274,Z2859,Z2859⟩⟩,⟨⟨Z387,(R Z4020 u78 78),(R (R Z7353 u94 94) u95 95),Z387⟩,⟨Z1300,(R Z4884 u78 78),Z1300,Z1300⟩,⟨(R Z2268 u42 42),(R Z5678 u102 102),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z3010 57),Z6524,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4313 u91 91),(R Z7569 u95 95),(R u79 Z637 79)⟩,⟨Z1519,(R Z5282 u124 124),Z1519,Z1519⟩,⟨(R u128 Z2483 128),Z5833,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3352,(R Z6744 u46 46),Z3352,Z3352⟩⟩,⟨⟨Z892,(R Z4612 u124 124),(R (R Z7738 u94 94) u95 95),Z892⟩,⟨(R u68 Z1863 68),Z5389,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2698,Z6054,Z2698,Z2698⟩,⟨Z3586,(R Z6942 u46 46),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R Z7007 u95 95),(R u1 Z18 1)⟩,⟨(R Z967 u91 91),Z4658,(R (R Z7791 u46 46) u95 95),(R Z967 u91 91)⟩,⟨(R Z1949 u46 46),Z5413,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2737 117),Z6126,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3839,Z7200,(R u65 Z208 65)⟩,⟨Z1153,(R (R (R Z4801 u78 78) u91 91) u102 102),Z1153,Z1153⟩,⟨(R u106 Z2180 106),(R Z5527 u102 102),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2914 57),Z6350,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4044 u78 78),(R Z7419 u46 46),(R Z466 u42 42)⟩,⟨Z1343,(R Z5193 u91 91),Z1343,Z1343⟩,⟨Z2330,(R Z5701 u102 102),Z2330,Z2330⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6584 u95 95),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4362 u91 91),(R Z7603 u95 95),(R Z677 u46 46)⟩,⟨(R u65 Z1700 65),Z5303,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5854 u124 124),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3420,(R Z6789 u46 46),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3722,Z7069,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1004 68),Z4692,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z2024 103),(R (R Z5446 u91 91) u102 102),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2754 53),Z6190,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z304 u39 39),Z3878,(R Z7251 u94 94),(R Z304 u39 39)⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z4822 u78 78),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2207,Z5564,Z2207,Z2207⟩,⟨(R u121 Z2936 121),Z6428,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4230,(R Z7451 u94 94),(R u4 Z551 4)⟩,⟨Z1404,(R Z5216 u91 91),Z1404,Z1404⟩,⟨(R (R Z2423 u15 15) u39 39),Z5802,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨(R Z3232 u64 64),Z6654,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4414,(R Z7653 u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1793,(R Z5322 u91 91),Z1793,Z1793⟩,⟨Z2611,(R Z5870 u124 124),Z2611,Z2611⟩,⟨Z3488,(R (R Z6839 u94 94) u95 95),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3756,(R Z7098 u95 95),(R u4 Z146 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4722 u124 124),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u103 Z2062 103),(R Z5481 u91 91),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2817 53),Z6238,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z3989 u78 78) u91 91),Z7320,(R u4 Z352 4)⟩,⟨(R u57 Z1239 57),(R Z4871 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2238,Z5580,Z2238,Z2238⟩,⟨(R u57 Z2955 57),Z6486,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4287,(R Z7502 u94 94),(R u68 Z589 68)⟩,⟨Z1470,(R Z5249 u102 102),Z1470,Z1470⟩,⟨(R u103 (R u79 Z2445 79) 103),Z5821,(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,⟨(R u128 (R Z3311 u124 124) 128),(R Z6722 u95 95),(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4506 u102 102),(R Z7700 u95 95),(R u65 Z840 65)⟩,⟨(R u4 Z1834 4),(R Z5356 u102 102),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2668,Z6002,Z2668,Z2668⟩,⟨Z3547,Z6888,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3793,(R Z7135 u94 94),(R u68 Z168 68)⟩,⟨(R (R u86 Z1124 86) u94 94),(R (R Z4781 u78 78) u124 124),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5497 u91 91),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z2883 u64 64),Z6286,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4025 u78 78),(R Z7360 u94 94),(R u1 Z402 1)⟩,⟨Z1310,(R Z4888 u78 78),Z1310,Z1310⟩,⟨Z2273,(R Z5682 u102 102),Z2273,Z2273⟩,⟨(R u57 Z3014 57),(R Z6537 u94 94),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4334 u91 91),(R Z7578 u94 94),(R u79 Z641 79)⟩,⟨Z1564,Z5287,Z1564,Z1564⟩,⟨Z2491,Z5837,Z2491,Z2491⟩,⟨Z3359,Z6751,Z3359,Z3359⟩⟩,⟨⟨(R u86 Z903 86),Z4626,(R (R Z7744 u46 46) u94 94),(R u86 Z903 86)⟩,⟨(R u53 Z1877 53),(R Z5394 u124 124),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R Z2714 u124 124),Z6074,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3593,(R Z6967 u46 46),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3599,(R Z6978 u46 46),(R u1 Z5 1)⟩,⟨Z924,(R Z4638 u124 124),(R Z7757 u94 94),Z924⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5400 u124 124),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2721 53),Z6090,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3806,(R Z7143 u95 95),(R u68 Z173 68)⟩,⟨Z1129,(R (R Z4787 u78 78) u102 102),Z1129,Z1129⟩,⟨(R u121 Z2128 121),(R Z5502 u91 91),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 Z2893 128),(R Z6310 u94 94),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4031 u78 78),(R Z7379 u46 46),(R u65 Z422 65)⟩,⟨Z1317,(R Z4893 u78 78),Z1317,Z1317⟩,⟨Z2295,(R Z5687 u102 102),Z2295,Z2295⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z6548 u94 94),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z655,(R Z4343 u91 91),(R (R Z7588 u94 94) u95 95),Z655⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5292,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u128 Z2496 128),Z5842,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3382,(R Z6769 u94 94),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3651,Z7038,(R u65 Z27 65)⟩,⟨(R u4 Z976 4),(R Z4664 u124 124),Z7835,(R u4 Z976 4)⟩,⟨(R u103 Z2009 103),(R (R Z5419 u91 91) u102 102),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2742 117),Z6138,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z228,Z3859,Z7219,Z228⟩,⟨Z1167,(R (R Z4808 u78 78) u91 91),Z1167,Z1167⟩,⟨(R u106 Z2187 106),Z5551,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z2921 57),Z6378,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4190,(R Z7434 u94 94),(R Z514 u15 15)⟩,⟨Z1352,Z5201,Z1352,Z1352⟩,⟨Z2346,(R Z5707 u102 102),Z2346,Z2346⟩,⟨Z3158,Z6602,Z3158,Z3158⟩⟩,⟨⟨(R u79 Z738 79),(R Z4375 u102 102),(R Z7634 u95 95),(R u79 Z738 79)⟩,⟨(R Z1736 u42 42),Z5308,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2576,Z5859,Z2576,Z2576⟩,⟨Z3428,Z6807,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3730,Z7074,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4698 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2029 103),(R (R (R Z5451 u91 91) u102 102) u124 124),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2761 53),Z6202,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u103 Z323 103),Z3883,(R Z7263 u95 95),(R u103 Z323 103)⟩,⟨(R u96 Z1213 96),(R (R Z4841 u78 78) u102 102),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2217,(R Z5569 u124 124),Z2217,Z2217⟩,⟨(R u121 Z2941 121),Z6450,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4244 u124 124),Z7466,(R u4 Z561 4)⟩,⟨(R Z1419 u32 32),(R Z5221 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u103 Z2432 103),Z5810,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R u128 Z3242 128),Z6666,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R Z780 u15 15),(R Z4483 u102 102),(R Z7674 u46 46),(R Z780 u15 15)⟩,⟨(R u103 Z1803 103),(R Z5328 u102 102),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2639,Z5962,Z2639,Z2639⟩,⟨Z3496,(R Z6846 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3763,(R Z7114 u46 46),(R u4 Z156 4)⟩,⟨(R u117 Z1064 117),Z4730,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2076,(R Z5486 u91 91),Z2076,Z2076⟩,⟨(R u117 Z2836 117),(R Z6254 u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z3996 u78 78),(R Z7334 u95 95),(R u68 Z367 68)⟩,⟨(R u121 Z1271 121),(R Z4876 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2248,(R Z5585 u124 124),Z2248,Z2248⟩,⟨(R u121 Z2981 121),Z6506,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z605,(R Z4301 u124 124),(R (R Z7522 u94 94) u95 95),Z605⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z5255 u102 102) u124 124),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨Z2461,Z5826,Z2461,Z2461⟩,⟨Z3325,Z6735,Z3325,Z3325⟩⟩,⟨⟨Z859,Z4596,Z7721,Z859⟩,⟨(R u68 Z1851 68),(R Z5362 u102 102),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2680,Z6022,Z2680,Z2680⟩,⟨Z3575,Z6920,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3613,(R (R Z6997 u46 46) u94 94),(R u1 Z11 1)⟩,⟨Z938,Z4645,(R (R Z7763 u46 46) u94 94),Z938⟩,⟨(R u117 Z1917 117),Z5404,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2726 53),Z6109,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3827,Z7189,(R u1 Z180 1)⟩,⟨Z1134,(R Z4793 u78 78),Z1134,Z1134⟩,⟨(R u106 Z2173 106),(R (R Z5506 u91 91) u124 124),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u128 Z2899 128),Z6326,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4035 u78 78),Z7400,(R u65 Z430 65)⟩,⟨Z1334,(R Z4897 u78 78),Z1334,Z1334⟩,⟨(R Z2318 u46 46),(R Z5692 u102 102),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3074 u64 64),(R (R Z6556 u46 46) u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z663,(R Z4347 u91 91),(R Z7594 u94 94),Z663⟩,⟨Z1659,Z5296,Z1659,Z1659⟩,⟨(R u128 Z2500 128),Z5846,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3388,Z6781,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3677,(R Z7049 u46 46),(R u65 Z31 65)⟩,⟨(R u4 Z984 4),Z4678,Z7846,(R u4 Z984 4)⟩,⟨(R u103 Z2014 103),(R Z5425 u91 91),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2747 117),Z6158,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z251 u22 22),Z3866,(R Z7228 u94 94),(R Z251 u22 22)⟩,⟨(R Z1179 u95 95),(R (R Z4812 u78 78) u91 91),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2191,(R Z5556 u124 124),Z2191,Z2191⟩,⟨(R u57 Z2928 57),Z6406,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z519 u15 15),Z4200,Z7442,(R Z519 u15 15)⟩,⟨Z1365,Z5206,Z1365,Z1365⟩,⟨(R u106 Z2386 106),Z5794,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6618,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z746 79),Z4401,(R Z7645 u94 94),(R u79 Z746 79)⟩,⟨(R u106 Z1752 106),Z5312,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2600,(R Z5863 u124 124),Z2600,Z2600⟩,⟨Z3452,Z6823,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3737,Z7079,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1023,Z4708,Z1023,Z1023⟩,⟨Z2046,(R Z5474 u91 91),Z2046,Z2046⟩,⟨(R u117 Z2784 117),Z6214,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3943,Z7280,(R u4 Z339 4)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R (R Z4845 u78 78) u102 102),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2224,Z5573,Z2224,Z2224⟩,⟨(R u121 Z2945 121),Z6466,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4248,Z7477,(R u68 Z574 68)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5228,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u79 Z2437 79),(R Z5814 u124 124),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R u128 (R u96 Z3294 96) 128),Z6682,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4493 u102 102),(R (R Z7688 u94 94) u95 95),(R Z784 u32 32)⟩,⟨Z1818,Z5335,Z1818,Z1818⟩,⟨Z2659,Z5978,Z2659,Z2659⟩,⟨Z3524,Z6858,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3780,(R Z7124 u46 46),(R u68 Z161 68)⟩,⟨(R u86 Z1103 86),(R (R Z4772 u78 78) u102 102),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u57 Z2099 57),(R Z5490 u91 91),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6262,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4004 u78 78) u102 102),(R Z7344 u95 95),(R u68 Z378 68)⟩,⟨Z1288,(R Z4881 u78 78),Z1288,Z1288⟩,⟨(R Z2264 u42 42),(R Z5675 u102 102),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3001 57),Z6514,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z621 u15 15),Z4310,(R Z7561 u46 46),(R Z621 u15 15)⟩,⟨Z1506,Z5278,Z1506,Z1506⟩,⟨(R (R Z2477 u46 46) u64 64),Z5830,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3339,(R Z6739 u95 95),Z3339,Z3339⟩⟩,⟨⟨(R Z887 u22 22),Z4606,(R (R Z7735 u94 94) u95 95),(R Z887 u22 22)⟩,⟨(R u68 Z1859 68),Z5386,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2689,Z6042,Z2689,Z2689⟩,⟨Z3582,Z6933,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,(R Z7004 u95 95),(R u1 Z15 1)⟩,⟨Z956,Z4655,(R (R Z7787 u46 46) u95 95),Z956⟩,⟨(R Z1945 u46 46),Z5410,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2732 53),Z6118,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3833,Z7196,(R u65 Z202 65)⟩,⟨Z1141,(R Z4797 u78 78),Z1141,Z1141⟩,⟨(R u106 Z2177 106),(R Z5524 u102 102),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2904,(R Z6336 u46 46),Z2904,Z2904⟩⟩,⟨⟨Z461,(R (R Z4040 u78 78) u124 124),Z7412,Z461⟩,⟨Z1338,(R (R Z4901 u78 78) u124 124),Z1338,Z1338⟩,⟨Z2322,(R Z5698 u102 102),Z2322,Z2322⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6578 u95 95),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z674 u46 46),(R Z4354 u91 91),(R Z7600 u95 95),(R Z674 u46 46)⟩,⟨(R u65 Z1689 65),(R Z5300 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5850 u124 124),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3415,Z6785,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z35,Z3696,(R Z7064 u46 46),Z35⟩,⟨(R u4 Z990 4),(R Z4683 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z2021 103),(R Z5429 u91 91),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2751 117),Z6174,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z281,Z3875,(R Z7244 u46 46),Z281⟩,⟨Z1189,(R Z4819 u78 78),Z1189,Z1189⟩,⟨Z2198,Z5561,Z2198,Z2198⟩,⟨(R u121 Z2933 121),Z6418,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4219,(R Z7448 u94 94),(R Z543 u91 91)⟩,⟨Z1397,(R Z5213 u91 91),Z1397,Z1397⟩,⟨Z2404,(R Z5799 u124 124),Z2404,Z2404⟩,⟨(R Z3209 u94 94),(R Z6638 u46 46),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z4406,(R Z7649 u94 94),(R (R u79 Z754 79) u95 95)⟩,⟨(R Z1788 u39 39),(R Z5319 u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2608,(R Z5867 u124 124),Z2608,Z2608⟩,⟨Z3471,Z6831,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3750,Z7089,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1041 53),Z4718,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2053 u39 39),(R (R Z5478 u91 91) u124 124),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u53 Z2807 53),Z6224,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z3986 u78 78),Z7301,(R u4 Z346 4)⟩,⟨(R u96 Z1226 96),(R Z4868 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2235,Z5577,Z2235,Z2235⟩,⟨(R u57 Z2950 57),(R Z6480 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4266 u102 102),(R Z7484 u46 46),(R u68 Z583 68)⟩,⟨Z1453,(R Z5232 u124 124),Z1453,Z1453⟩,⟨(R u103 (R u79 Z2442 79) 103),Z5818,(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,⟨(R u128 (R u96 Z3305 96) 128),Z6702,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4499 u102 102),(R Z7694 u94 94),(R u96 Z804 96)⟩,⟨(R u4 Z1828 4),Z5339,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2665,(R Z5990 u94 94),Z2665,Z2665⟩,⟨Z3543,(R Z6874 u46 46),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3787,(R Z7132 u94 94),(R u68 Z165 68)⟩,⟨(R u86 Z1118 86),(R Z4778 u78 78),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5494 u91 91),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2878,(R Z6278 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z389 1),(R Z4021 u78 78),(R Z7356 u94 94),(R u1 Z389 1)⟩,⟨Z1301,(R Z4885 u78 78),Z1301,Z1301⟩,⟨(R u106 Z2269 106),(R Z5679 u102 102),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 Z3011 57),Z6526,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4321 u91 91) u102 102),(R Z7574 u46 46),(R u79 Z638 79)⟩,⟨(R (R Z1522 u22 22) u32 32),Z5283,(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,⟨Z2485,Z5834,Z2485,Z2485⟩,⟨Z3353,Z6745,Z3353,Z3353⟩⟩,⟨⟨(R u86 Z895 86),Z4616,(R (R Z7739 u94 94) u95 95),(R u86 Z895 86)⟩,⟨(R u68 Z1864 68),Z5390,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2704,Z6058,Z2704,Z2704⟩,⟨Z3587,(R Z6961 u94 94),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R Z7023 u46 46),(R u65 Z20 65)⟩,⟨(R Z968 u91 91),Z4659,(R Z7794 u95 95),(R Z968 u91 91)⟩,⟨(R Z1950 u46 46),Z5414,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2738 117),(R Z6129 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3840,Z7204,(R u65 Z212 65)⟩,⟨Z1154,(R (R Z4804 u78 78) u91 91),Z1154,Z1154⟩,⟨(R u106 Z2183 106),(R Z5528 u102 102),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2916 57),Z6358,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4045 u78 78),Z7421,(R u106 Z476 106)⟩,⟨Z1344,Z5194,Z1344,Z1344⟩,⟨Z2334,(R (R Z5702 u102 102) u124 124),Z2334,Z2334⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6586 u46 46) u95 95),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4366 u91 91),(R Z7619 u46 46),(R u79 Z732 79)⟩,⟨Z1706,(R Z5304 u124 124),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5855,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3422,Z6790,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3725,Z7070,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1006 68),Z4693,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2025 103),(R (R Z5447 u91 91) u102 102),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2755 53),(R Z6194 u94 94),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3879,(R (R Z7253 u46 46) u94 94),(R (R Z306 u15 15) u39 39)⟩,⟨(R Z1207 u32 32),(R (R Z4823 u78 78) u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2210,Z5565,Z2210,Z2210⟩,⟨(R u121 Z2937 121),Z6430,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4233,(R Z7455 u95 95),(R u4 Z554 4)⟩,⟨Z1409,(R Z5217 u91 91),Z1409,Z1409⟩,⟨(R (R Z2426 u15 15) u39 39),Z5803,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨(R Z3233 u64 64),(R Z6658 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z758,Z4417,(R Z7655 u95 95),Z758⟩,⟨Z1794,(R Z5323 u91 91),Z1794,Z1794⟩,⟨Z2613,Z5871,Z2613,Z2613⟩,⟨Z3489,(R Z6842 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3758,(R Z7103 u46 46),(R u4 Z152 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4725 u124 124),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u103 Z2064 103),(R Z5482 u91 91),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u53 Z2819 53),Z6242,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z3991 u78 78) u91 91),(R Z7323 u95 95),(R u4 Z353 4)⟩,⟨(R u57 Z1242 57),(R Z4872 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2239,(R Z5581 u124 124),Z2239,Z2239⟩,⟨(R u121 Z2977 121),(R Z6494 u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4288,Z7510,(R u68 Z590 68)⟩,⟨Z1471,(R Z5250 u102 102),Z1471,Z1471⟩,⟨(R u79 Z2446 79),Z5822,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3317,Z6725,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z843 65),(R Z4508 u102 102),(R (R Z7701 u46 46) u95 95),(R u65 Z843 65)⟩,⟨(R u4 Z1836 4),(R Z5357 u102 102),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2671,Z6006,Z2671,Z2671⟩,⟨Z3548,(R Z6892 u95 95),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3799,(R Z7139 u95 95),(R u68 Z169 68)⟩,⟨(R u86 Z1125 86),(R Z4782 u78 78),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u121 Z2121 121),(R Z5498 u91 91),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2884 u64 64),Z6294,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4026 u78 78),(R Z7364 u95 95),(R u1 Z405 1)⟩,⟨Z1311,(R Z4889 u78 78),Z1311,Z1311⟩,⟨Z2275,(R Z5683 u102 102),Z2275,Z2275⟩,⟨(R u57 Z3015 57),(R Z6538 u94 94),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z645,(R Z4337 u91 91),(R Z7579 u95 95),Z645⟩,⟨Z1566,Z5288,Z1566,Z1566⟩,⟨(R u128 Z2492 128),Z5838,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3373,Z6753,Z3373,Z3373⟩⟩,⟨⟨Z905,Z4629,(R (R Z7750 u46 46) u94 94),Z905⟩,⟨(R u53 Z1879 53),Z5395,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2715,Z6078,Z2715,Z2715⟩,⟨Z3594,Z6968,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3601,Z6979,(R u1 Z8 1)⟩,⟨Z926,(R Z4639 u124 124),(R (R Z7759 u46 46) u94 94),Z926⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5401,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2722 53),Z6094,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3809,Z7161,(R u68 Z174 68)⟩,⟨Z1130,(R Z4790 u78 78),Z1130,Z1130⟩,⟨(R u106 Z2163 106),(R (R Z5503 u91 91) u124 124),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2895,(R Z6314 u95 95),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z424 65),(R Z4032 u78 78),(R Z7384 u46 46),(R u65 Z424 65)⟩,⟨Z1322,(R Z4894 u78 78),Z1322,Z1322⟩,⟨Z2308,(R Z5688 u102 102),Z2308,Z2308⟩,⟨Z3067,(R Z6550 u94 94),Z3067,Z3067⟩⟩,⟨⟨Z657,(R Z4344 u91 91),(R Z7591 u94 94),Z657⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5293,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u128 Z2497 128),Z5843,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3384,Z6773,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3671,Z7042,(R u65 Z28 65)⟩,⟨(R u4 Z978 4),Z4673,(R Z7837 u46 46),(R u4 Z978 4)⟩,⟨(R u103 Z2010 103),(R Z5422 u91 91),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2743 117),Z6142,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z243,Z3860,Z7221,Z243⟩,⟨(R Z1176 u95 95),(R (R Z4809 u78 78) u91 91),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u106 Z2188 106),Z5552,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z2922 57),(R Z6386 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4197,(R Z7435 u95 95),(R Z515 u15 15)⟩,⟨Z1358,Z5203,Z1358,Z1358⟩,⟨Z2347,Z5790,Z2347,Z2347⟩,⟨(R (R Z3179 u46 46) u64 64),Z6606,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z740 79),Z4386,Z7641,(R u79 Z740 79)⟩,⟨(R Z1738 u42 42),Z5309,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2581,(R Z5860 u124 124),Z2581,Z2581⟩,⟨Z3430,(R Z6809 u95 95),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z88,Z3732,Z7076,Z88⟩,⟨(R u68 Z1015 68),(R Z4699 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2030,(R (R Z5452 u91 91) u102 102),Z2030,Z2030⟩,⟨(R u117 Z2780 117),Z6206,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z3884,Z7269,(R u103 (R u79 Z327 79) 103)⟩,⟨Z1215,(R (R Z4842 u78 78) u102 102),Z1215,Z1215⟩,⟨Z2220,Z5570,Z2220,Z2220⟩,⟨(R u121 Z2942 121),(R Z6454 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4245,Z7472,(R u4 Z563 4)⟩,⟨(R Z1420 u32 32),(R Z5223 u102 102),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u79 Z2434 79),(R Z5811 u124 124),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R u128 Z3245 128),(R Z6674 u46 46),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4484 u102 102),Z7676,(R (R Z781 u15 15) u32 32)⟩,⟨Z1805,Z5331,Z1805,Z1805⟩,⟨Z2647,Z5966,Z2647,Z2647⟩,⟨Z3498,(R Z6850 u95 95),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3775,(R Z7118 u94 94),(R u4 Z157 4)⟩,⟨(R u117 Z1065 117),(R Z4768 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2082 u102 102),(R Z5487 u91 91),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u117 Z2843 117),(R Z6256 u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4001 u78 78) u102 102),Z7337,(R u68 Z371 68)⟩,⟨(R u121 Z1279 121),(R Z4878 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2252,Z5586,Z2252,Z2252⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6509,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z609,(R Z4302 u124 124),(R Z7525 u94 94),Z609⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5256 u102 102),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2463,Z5827,Z2463,Z2463⟩,⟨Z3327,Z6736,Z3327,Z3327⟩⟩,⟨⟨Z864,Z4600,(R Z7723 u46 46),Z864⟩,⟨(R u68 Z1853 68),Z5382,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2681,Z6030,Z2681,Z2681⟩,⟨Z3577,(R Z6923 u95 95),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R Z6998 u94 94),(R u1 Z12 1)⟩,⟨Z940,Z4646,(R (R Z7764 u46 46) u94 94),Z940⟩,⟨Z1925,(R Z5405 u124 124),Z1925,Z1925⟩,⟨(R u53 Z2728 53),Z6110,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3828,Z7191,(R u1 Z181 1)⟩,⟨Z1135,(R Z4794 u78 78),Z1135,Z1135⟩,⟨(R u106 Z2174 106),(R (R Z5507 u91 91) u124 124),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2901,Z6329,Z2901,Z2901⟩⟩,⟨⟨(R u65 Z431 65),(R Z4036 u78 78),(R Z7401 u94 94),(R u65 Z431 65)⟩,⟨(R Z1335 u94 94),(R (R Z4898 u78 78) u124 124),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2319 u46 46),(R Z5693 u102 102),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3075 u64 64),(R Z6560 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z664,(R Z4349 u91 91),(R Z7597 u95 95),Z664⟩,⟨(R u1 Z1663 1),Z5297,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2502,(R Z5847 u124 124),Z2502,Z2502⟩,⟨Z3390,Z6782,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,Z7053,(R u65 Z32 65)⟩,⟨(R u4 Z986 4),Z4679,(R Z7849 u46 46),(R u4 Z986 4)⟩,⟨(R u103 Z2016 103),(R Z5426 u91 91),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2748 117),Z6162,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z254 u22 22),Z3868,Z7235,(R Z254 u22 22)⟩,⟨(R Z1180 u95 95),(R (R Z4814 u78 78) u102 102),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2193,Z5557,Z2193,Z2193⟩,⟨(R u57 Z2929 57),(R Z6410 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z520 79),(R Z4206 u102 102),(R (R Z7444 u94 94) u95 95),(R u79 Z520 79)⟩,⟨Z1367,Z5207,Z1367,Z1367⟩,⟨(R (R Z2398 u78 78) u102 102),Z5795,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R Z3183 u46 46),Z6622,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u79 Z749 79),Z4402,(R Z7646 u94 94),(R u79 Z749 79)⟩,⟨(R Z1761 u102 102),(R Z5313 u91 91),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2601,Z5864,Z2601,Z2601⟩,⟨Z3456,(R Z6825 u46 46),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3738,Z7080,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1036 53),(R Z4710 u124 124),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2047,(R Z5475 u91 91),Z2047,Z2047⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z6218 u46 46),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z3982 u78 78),(R Z7287 u46 46),(R u4 Z340 4)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R (R (R Z4846 u78 78) u102 102) u124 124),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2225,(R Z5574 u124 124),Z2225,Z2225⟩,⟨Z2946,Z6470,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z577 68),Z4250,(R Z7479 u46 46),(R u68 Z577 68)⟩,⟨Z1447,Z5229,Z1447,Z1447⟩,⟨(R u103 Z2438 103),(R Z5815 u124 124),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z6690 u46 46),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4494 u102 102),(R Z7691 u94 94),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u4 Z1822 4),Z5336,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2660,Z5982,Z2660,Z2660⟩,⟨Z3538,Z6861,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3782,Z7126,(R u68 Z162 68)⟩,⟨(R u86 Z1108 86),(R Z4775 u78 78),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u57 Z2100 57),(R (R Z5491 u91 91) u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2847 117),Z6270,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4016 u78 78),(R Z7349 u46 46),(R u68 Z379 68)⟩,⟨Z1290,(R Z4882 u78 78),Z1290,Z1290⟩,⟨(R Z2266 u42 42),(R Z5676 u102 102),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3002 57),(R Z6518 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z622 u15 15),Z4311,Z7567,(R Z622 u15 15)⟩,⟨Z1507,Z5280,Z1507,Z1507⟩,⟨(R (R Z2478 u46 46) u64 64),Z5831,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3341,Z6740,Z3341,Z3341⟩⟩,⟨⟨Z888,Z4607,(R (R Z7736 u94 94) u95 95),Z888⟩,⟨(R u68 Z1860 68),(R Z5387 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2692,Z6046,Z2692,Z2692⟩,⟨Z3583,Z6934,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3637,(R (R Z7005 u46 46) u95 95),(R u1 Z16 1)⟩,⟨(R Z964 u91 91),Z4656,(R Z7788 u95 95),(R Z964 u91 91)⟩,⟨(R Z1946 u46 46),Z5411,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2735 53),Z6122,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3835,(R Z7198 u46 46),(R u65 Z206 65)⟩,⟨Z1146,(R Z4798 u78 78),Z1146,Z1146⟩,⟨(R u106 Z2178 106),(R Z5525 u102 102),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u128 Z2905 128),Z6338,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4041 u78 78),(R Z7413 u94 94),(R Z462 u42 42)⟩,⟨(R Z1339 u94 94),(R (R Z4902 u78 78) u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2325,(R (R Z5699 u102 102) u124 124),Z2325,Z2325⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6580 u95 95),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4355 u91 91),(R (R Z7601 u46 46) u95 95),(R Z675 u46 46)⟩,⟨(R u65 Z1692 65),Z5301,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5851 u124 124),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3417,Z6787,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3697,Z7066,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z999 68),Z4686,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2022 103),(R Z5430 u91 91),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2752 117),Z6182,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3876,Z7245,(R Z302 u15 15)⟩,⟨Z1192,(R Z4820 u78 78),Z1192,Z1192⟩,⟨Z2200,Z5562,Z2200,Z2200⟩,⟨(R u121 Z2934 121),Z6422,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z546,Z4222,(R (R Z7449 u46 46) u94 94),Z546⟩,⟨Z1398,(R Z5214 u91 91),Z1398,Z1398⟩,⟨Z2407,Z5800,Z2407,Z2407⟩,⟨Z3211,Z6642,Z3211,Z3211⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),(R Z4409 u124 124),(R Z7650 u94 94),(R (R u79 Z755 79) u95 95)⟩,⟨Z1789,(R Z5320 u91 91),Z1789,Z1789⟩,⟨Z2609,Z5868,Z2609,Z2609⟩,⟨Z3472,Z6833,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3753,Z7093,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1043 53),Z4719,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z2055 u39 39),(R Z5479 u91 91),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2808 53),Z6226,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z3987 u78 78),(R Z7303 u46 46),(R u4 Z347 4)⟩,⟨(R u96 Z1228 96),(R Z4869 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2236,(R Z5578 u124 124),Z2236,Z2236⟩,⟨(R u57 Z2951 57),Z6482,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4278,(R Z7492 u95 95),(R u68 Z586 68)⟩,⟨Z1455,Z5233,Z1455,Z1455⟩,⟨(R u79 Z2443 79),Z5819,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨(R u128 (R u96 Z3306 96) 128),Z6716,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4501 u102 102) u124 124),(R Z7695 u94 94),(R u1 Z814 1)⟩,⟨(R u4 Z1831 4),(R Z5354 u102 102),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2666,(R Z5994 u95 95),Z2666,Z2666⟩,⟨Z3545,(R Z6878 u46 46),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3789,(R (R Z7133 u46 46) u94 94),(R u68 Z166 68)⟩,⟨(R u86 Z1121 86),(R Z4779 u78 78),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5495 u91 91),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R Z2880 u64 64),(R Z6280 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4023 u78 78),(R (R Z7358 u46 46) u94 94),(R u1 Z392 1)⟩,⟨Z1302,(R (R Z4886 u78 78) u124 124),Z1302,Z1302⟩,⟨(R u106 Z2270 106),(R Z5680 u102 102),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z3012 57),(R (R Z6534 u94 94) u95 95),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4323 u91 91) u102 102),Z7575,(R u79 Z639 79)⟩,⟨(R (R Z1524 u22 22) u32 32),Z5284,(R (R Z1524 u22 22) u32 32),(R (R Z1524 u22 22) u32 32)⟩,⟨(R u128 Z2486 128),(R Z5835 u124 124),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3355,Z6746,Z3355,Z3355⟩⟩,⟨⟨(R u86 Z897 86),Z4622,(R Z7742 u94 94),(R u86 Z897 86)⟩,⟨Z1865,Z5392,Z1865,Z1865⟩,⟨Z2705,(R Z6062 u94 94),Z2705,Z2705⟩,⟨Z3589,(R Z6962 u95 95),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,Z7025,(R u65 Z21 65)⟩,⟨(R Z969 u91 91),(R Z4661 u124 124),(R Z7819 u46 46),(R Z969 u91 91)⟩,⟨(R u103 Z2004 103),(R Z5415 u124 124),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2739 117),(R Z6130 u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3841,(R Z7205 u94 94),(R u65 Z218 65)⟩,⟨Z1155,(R (R Z4805 u78 78) u91 91),Z1155,Z1155⟩,⟨(R u106 Z2184 106),(R (R Z5529 u102 102) u124 124),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z2917 57),(R Z6362 u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4046 u78 78),(R Z7424 u94 94),(R u106 Z482 106)⟩,⟨Z1346,(R Z5196 u102 102),Z1346,Z1346⟩,⟨Z2342,(R Z5704 u102 102),Z2342,Z2342⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6588 u46 46) u95 95),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4368 u91 91),Z7620,(R u79 Z733 79)⟩,⟨Z1712,Z5305,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5856,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3424,Z6791,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3726,Z7071,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1008 68),Z4694,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2026 103),(R (R Z5448 u91 91) u102 102),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2756 53),(R Z6196 u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),Z3880,(R Z7254 u94 94),(R (R Z307 u15 15) u39 39)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z4824 u78 78),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2212,Z5566,Z2212,Z2212⟩,⟨(R u121 Z2938 121),(R Z6434 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4238,(R (R Z7457 u46 46) u95 95),(R u4 Z555 4)⟩,⟨Z1410,(R Z5218 u91 91),Z1410,Z1410⟩,⟨Z2428,Z5806,Z2428,Z2428⟩,⟨(R Z3234 u64 64),(R Z6660 u46 46),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z771,Z4418,(R (R Z7656 u46 46) u95 95),Z771⟩,⟨(R u103 Z1796 103),(R (R Z5324 u91 91) u124 124),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2623,(R Z5872 u124 124),Z2623,Z2623⟩,⟨Z3491,(R Z6843 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3759,(R Z7108 u94 94),(R u4 Z153 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4726 u124 124),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u103 Z2065 103),(R Z5483 u91 91),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2821 53),Z6246,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z3992 u78 78) u91 91),(R Z7328 u46 46),(R u68 Z361 68)⟩,⟨(R u57 Z1248 57),(R (R Z4873 u78 78) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2240,Z5582,Z2240,Z2240⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6496 u94 94),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4290,(R Z7513 u95 95),(R u68 Z592 68)⟩,⟨Z1472,(R Z5251 u102 102),Z1472,Z1472⟩,⟨(R u103 (R u79 Z2447 79) 103),Z5823,(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,⟨Z3319,(R Z6727 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z845 65),(R Z4509 u102 102),(R Z7702 u95 95),(R u65 Z845 65)⟩,⟨(R u4 Z1837 4),(R Z5358 u102 102),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2672,Z6010,Z2672,Z2672⟩,⟨Z3550,(R Z6897 u46 46),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3801,(R Z7140 u95 95),(R u68 Z170 68)⟩,⟨(R (R u86 Z1126 86) u94 94),(R Z4783 u78 78),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R u121 Z2123 121),(R Z5499 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2885 u64 64),Z6298,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4027 u78 78),(R (R Z7366 u46 46) u95 95),(R u65 Z415 65)⟩,⟨Z1312,(R Z4890 u78 78),Z1312,Z1312⟩,⟨(R u106 Z2279 106),(R (R Z5684 u102 102) u124 124),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 Z3036 121),(R Z6545 u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4338 u91 91),Z7582,(R Z650 u78 78)⟩,⟨Z1568,(R Z5289 u124 124),Z1568,Z1568⟩,⟨Z2493,Z5839,Z2493,Z2493⟩,⟨Z3375,(R Z6760 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R u86 Z908 86),Z4634,(R Z7754 u94 94),(R u86 Z908 86)⟩,⟨(R u53 Z1881 53),Z5396,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R Z2716 u124 124),Z6082,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3595,(R Z6972 u94 94),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3602,(R Z6983 u95 95),(R u1 Z9 1)⟩,⟨Z928,Z4641,(R Z7760 u94 94),Z928⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5402,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2724 53),Z6102,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z175,Z3823,(R Z7167 u46 46),Z175⟩,⟨Z1131,(R Z4791 u78 78),Z1131,Z1131⟩,⟨(R u106 Z2166 106),(R Z5504 u91 91),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u128 Z2896 128),Z6318,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4033 u78 78),(R Z7388 u46 46),(R u65 Z427 65)⟩,⟨Z1328,(R (R Z4895 u78 78) u124 124),Z1328,Z1328⟩,⟨Z2313,(R Z5689 u102 102),Z2313,Z2313⟩,⟨Z3072,(R Z6552 u94 94),Z3072,Z3072⟩⟩,⟨⟨Z658,(R Z4345 u91 91),(R Z7592 u94 94),Z658⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5294,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2498,(R Z5844 u124 124),Z2498,Z2498⟩,⟨Z3385,(R Z6775 u46 46),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3672,Z7047,(R u65 Z29 65)⟩,⟨(R u4 Z980 4),Z4674,(R Z7838 u46 46),(R u4 Z980 4)⟩,⟨(R u103 Z2012 103),(R Z5423 u91 91),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2744 117),Z6146,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z249 u22 22),Z3861,(R Z7223 u46 46),(R Z249 u22 22)⟩,⟨(R Z1177 u95 95),(R (R (R Z4810 u78 78) u91 91) u124 124),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2189,Z5554,Z2189,Z2189⟩,⟨(R u57 Z2926 57),Z6394,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z517,Z4198,Z7438,Z517⟩,⟨Z1363,Z5204,Z1363,Z1363⟩,⟨(R u106 Z2375 106),Z5792,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R Z3180 u64 64),Z6610,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u79 Z742 79),Z4393,(R (R Z7643 u94 94) u95 95),(R u79 Z742 79)⟩,⟨(R u106 Z1740 106),(R Z5310 u124 124),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2582,(R Z5861 u124 124),Z2582,Z2582⟩,⟨Z3441,(R Z6819 u94 94),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3733,Z7077,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1016 68),Z4701,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2042,(R (R Z5453 u91 91) u102 102),Z2042,Z2042⟩,⟨(R u117 Z2781 117),Z6210,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z334,Z3885,Z7275,Z334⟩,⟨(R u96 Z1216 96),(R (R Z4843 u78 78) u102 102),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2221,Z5571,Z2221,Z2221⟩,⟨(R u121 Z2943 121),(R Z6456 u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4246,Z7474,(R u4 Z564 4)⟩,⟨(R u96 Z1431 96),Z5226,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u103 Z2435 103),Z5812,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R Z3263 u95 95),Z6678,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4488 u102 102),(R Z7678 u46 46),(R (R Z782 u15 15) u32 32)⟩,⟨(R u103 Z1808 103),Z5332,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2648,Z5970,Z2648,Z2648⟩,⟨Z3501,(R (R Z6852 u46 46) u95 95),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3776,(R Z7119 u95 95),(R u4 Z158 4)⟩,⟨(R u117 Z1067 117),(R (R Z4769 u78 78) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2083,(R Z5488 u91 91),Z2083,Z2083⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6258 u95 95),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4002 u78 78) u102 102),(R Z7339 u46 46),(R u68 Z372 68)⟩,⟨(R u121 Z1280 121),(R Z4879 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2259,(R Z5672 u102 102),Z2259,Z2259⟩,⟨Z2999,Z6510,Z2999,Z2999⟩⟩,⟨⟨Z618,Z4306,(R Z7536 u95 95),Z618⟩,⟨(R Z1498 u94 94),(R Z5257 u102 102),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2472,Z5828,Z2472,Z2472⟩,⟨Z3331,Z6737,Z3331,Z3331⟩⟩,⟨⟨Z879,Z4602,(R Z7727 u46 46),Z879⟩,⟨(R u68 Z1854 68),Z5383,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2683,Z6034,Z2683,Z2683⟩,⟨Z3579,(R Z6928 u46 46),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3632,(R Z7001 u95 95),(R u1 Z13 1)⟩,⟨Z941,Z4651,(R (R Z7778 u46 46) u95 95),Z941⟩,⟨Z1931,Z5407,Z1931,Z1931⟩,⟨(R u53 Z2729 53),Z6113,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3829,(R Z7192 u94 94),(R u1 Z186 1)⟩,⟨Z1137,(R Z4795 u78 78),Z1137,Z1137⟩,⟨(R u106 Z2175 106),(R Z5508 u91 91),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u128 Z2902 128),Z6330,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z436,(R (R Z4038 u78 78) u124 124),Z7403,Z436⟩,⟨(R Z1336 u94 94),(R Z4899 u78 78),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2320 u46 46),(R (R Z5695 u102 102) u124 124),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3077 u64 64),(R Z6562 u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z666,(R Z4350 u91 91),(R Z7598 u95 95),Z666⟩,⟨(R u1 Z1668 1),Z5298,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5848,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3412,(R Z6783 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3691,(R Z7058 u94 94),(R u65 Z33 65)⟩,⟨(R u4 Z987 4),(R Z4681 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z2018 103),(R Z5427 u91 91),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2749 117),Z6170,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u86 Z257 86),Z3873,(R Z7238 u94 94),(R u86 Z257 86)⟩,⟨(R Z1181 u95 95),(R Z4817 u78 78),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2194,Z5558,Z2194,Z2194⟩,⟨(R u121 Z2930 121),(R Z6414 u95 95),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z526 79),Z4217,(R Z7445 u94 94),(R u79 Z526 79)⟩,⟨Z1394,(R Z5208 u91 91),Z1394,Z1394⟩,⟨Z2401,Z5796,Z2401,Z2401⟩,⟨(R u128 Z3196 128),Z6630,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4403,(R Z7647 u94 94),(R (R u79 Z752 79) u95 95)⟩,⟨Z1765,(R (R Z5315 u91 91) u102 102),Z1765,Z1765⟩,⟨Z2602,Z5865,Z2602,Z2602⟩,⟨Z3469,(R Z6829 u94 94),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3739,Z7084,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4712 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2050,(R Z5476 u91 91),Z2050,Z2050⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6220 u46 46),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z3984 u78 78),Z7290,(R u4 Z341 4)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R (R Z4847 u78 78) u102 102),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2230,Z5575,Z2230,Z2230⟩,⟨(R u57 Z2947 57),Z6474,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4252,Z7481,(R u68 Z580 68)⟩,⟨Z1449,Z5230,Z1449,Z1449⟩,⟨(R u79 Z2440 79),Z5816,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z6692 u46 46),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4495 u102 102),(R Z7692 u94 94),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u4 Z1825 4),(R Z5337 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2661,Z5986,Z2661,Z2661⟩,⟨Z3539,(R Z6870 u46 46),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3784,(R (R Z7128 u94 94) u95 95),(R u68 Z163 68)⟩,⟨(R u86 Z1114 86),(R Z4776 u78 78),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u57 Z2102 57),(R Z5492 u91 91),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6272,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z384,(R Z4017 u78 78),Z7350,Z384⟩,⟨Z1299,(R Z4883 u78 78),Z1299,Z1299⟩,⟨Z2267,(R (R Z5677 u102 102) u124 124),Z2267,Z2267⟩,⟨(R u57 Z3003 57),(R Z6520 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z623 u15 15),Z4312,(R Z7568 u94 94),(R Z623 u15 15)⟩,⟨Z1510,Z5281,Z1510,Z1510⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5832 u124 124),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3351,Z6742,Z3351,Z3351⟩⟩,⟨⟨(R Z890 u22 22),(R Z4610 u124 124),(R (R (R Z7737 u46 46) u94 94) u95 95),(R Z890 u22 22)⟩,⟨(R u68 Z1862 68),Z5388,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2693,Z6050,Z2693,Z2693⟩,⟨Z3585,Z6940,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3641,(R Z7006 u95 95),(R u1 Z17 1)⟩,⟨Z966,Z4657,(R Z7789 u95 95),Z966⟩,⟨(R Z1948 u46 46),(R Z5412 u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2736 53),Z6125,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3837,Z7199,(R u65 Z207 65)⟩,⟨Z1151,(R (R Z4799 u78 78) u91 91),Z1151,Z1151⟩,⟨(R u106 Z2179 106),(R Z5526 u102 102),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2908,Z6342,Z2908,Z2908⟩⟩,⟨⟨(R Z464 u42 42),(R Z4043 u78 78),Z7417,(R Z464 u42 42)⟩,⟨(R Z1340 u94 94),(R Z4903 u78 78),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2328,(R Z5700 u102 102),Z2328,Z2328⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6582 u95 95),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4358 u91 91) u124 124),(R Z7602 u95 95),(R Z676 u46 46)⟩,⟨(R u65 Z1698 65),Z5302,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5852,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3418,Z6788,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3719,Z7068,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1002 68),Z4690,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2023 103),(R (R Z5445 u91 91) u102 102),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2753,Z6186,Z2753,Z2753⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3877,(R (R Z7248 u94 94) u95 95),(R (R Z303 u15 15) u39 39)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4821 u78 78),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2204,(R Z5563 u124 124),Z2204,Z2204⟩,⟨(R u121 Z2935 121),Z6426,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4224,(R Z7450 u94 94),(R u4 Z548 4)⟩,⟨Z1403,(R Z5215 u91 91),Z1403,Z1403⟩,⟨Z2413,Z5801,Z2413,Z2413⟩,⟨Z3231,Z6646,Z3231,Z3231⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),(R Z4410 u124 124),(R Z7652 u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨(R Z1790 u39 39),(R Z5321 u91 91),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2610,(R Z5869 u124 124),Z2610,Z2610⟩,⟨Z3475,(R Z6835 u46 46),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3754,(R Z7097 u94 94),(R u4 Z144 4)⟩,⟨(R Z1044 u22 22),(R Z4721 u124 124),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u103 Z2061 103),(R Z5480 u91 91),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2810 53),Z6234,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z3988 u78 78),Z7305,(R u4 Z351 4)⟩,⟨Z1235,(R Z4870 u78 78),Z1235,Z1235⟩,⟨Z2237,Z5579,Z2237,Z2237⟩,⟨(R u57 Z2953 57),Z6484,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4285,Z7501,(R u68 Z587 68)⟩,⟨Z1469,Z5234,Z1469,Z1469⟩,⟨(R u103 Z2444 103),(R Z5820 u124 124),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R u128 (R u96 Z3310 96) 128),Z6718,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4502 u102 102) u124 124),(R Z7699 u95 95),(R u1 Z823 1)⟩,⟨(R u4 Z1833 4),(R Z5355 u102 102),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2667,Z5998,Z2667,Z2667⟩,⟨Z3546,(R Z6879 u46 46),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3792,(R Z7134 u94 94),(R u68 Z167 68)⟩,⟨(R (R u86 Z1123 86) u94 94),(R Z4780 u78 78),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5496 u91 91) u124 124),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z2881 u64 64),Z6284,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4024 u78 78),(R Z7359 u94 94),(R u1 Z398 1)⟩,⟨Z1305,(R Z4887 u78 78),Z1305,Z1305⟩,⟨(R u106 Z2272 106),(R Z5681 u102 102),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 Z3013 57),(R (R Z6536 u94 94) u95 95),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4333 u91 91),Z7576,(R u79 Z640 79)⟩,⟨(R (R Z1526 u22 22) u32 32),Z5285,(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨Z2487,(R Z5836 u124 124),Z2487,Z2487⟩,⟨Z3357,Z6749,Z3357,Z3357⟩⟩,⟨⟨(R u86 Z901 86),Z4624,(R Z7743 u94 94),(R u86 Z901 86)⟩,⟨Z1871,Z5393,Z1871,Z1871⟩,⟨(R Z2713 u124 124),Z6070,(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3591,Z6964,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,(R Z7027 u46 46),(R u65 Z24 65)⟩,⟨Z970,(R Z4662 u124 124),(R Z7827 u46 46),Z970⟩,⟨(R u103 Z2007 103),(R Z5416 u124 124),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2740 117),(R Z6134 u95 95),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3854,Z7212,(R u65 Z219 65)⟩,⟨Z1156,(R (R Z4806 u78 78) u91 91),Z1156,Z1156⟩,⟨(R u106 Z2185 106),(R Z5530 u102 102),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z2918 57),(R Z6366 u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4047 u78 78),Z7428,(R Z487 u78 78)⟩,⟨Z1347,Z5199,Z1347,Z1347⟩,⟨Z2344,(R (R Z5705 u102 102) u124 124),Z2344,Z2344⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6592 u95 95),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z735 79),(R Z4373 u102 102),Z7621,(R u79 Z735 79)⟩,⟨Z1718,Z5306,Z1718,Z1718⟩,⟨Z2560,(R Z5857 u124 124),Z2560,Z2560⟩,⟨Z3425,Z6798,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3727,(R Z7072 u94 94),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1010 68),Z4696,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2027 103),(R (R Z5449 u91 91) u102 102),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2758 53),(R Z6198 u95 95),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z3881,(R Z7259 u95 95),(R u103 (R u79 Z316 79) 103)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z4825 u78 78),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2214,Z5567,Z2214,Z2214⟩,⟨(R u121 Z2939 121),(R Z6436 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4239,(R Z7459 u95 95),(R u4 Z557 4)⟩,⟨(R Z1415 u32 32),(R (R Z5219 u91 91) u124 124),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u103 Z2429 103),Z5807,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R Z3235 u64 64),Z6662,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z773,(R Z4478 u102 102),(R Z7657 u95 95),Z773⟩,⟨Z1799,(R Z5325 u91 91),Z1799,Z1799⟩,⟨Z2634,Z5954,Z2634,Z2634⟩,⟨Z3493,(R (R Z6844 u46 46) u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3760,(R Z7109 u95 95),(R u4 Z154 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4727 u124 124),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u103 Z2066 103),(R Z5484 u91 91),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2833 117),Z6250,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z3993 u78 78),Z7329,(R u68 Z365 68)⟩,⟨(R u121 Z1268 121),(R Z4874 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2241,Z5583,Z2241,Z2241⟩,⟨(R u121 Z2979 121),(R Z6498 u95 95),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z595,Z4293,Z7516,Z595⟩,⟨Z1473,(R Z5253 u102 102),Z1473,Z1473⟩,⟨Z2454,Z5824,Z2454,Z2454⟩,⟨Z3321,Z6732,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z849 65),(R Z4511 u102 102),Z7706,(R u65 Z849 65)⟩,⟨(R u4 Z1838 4),(R Z5359 u102 102),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2677,(R Z6014 u46 46),Z2677,Z2677⟩,⟨Z3566,Z6914,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3803,(R (R Z7141 u46 46) u95 95),(R u68 Z171 68)⟩,⟨(R (R u86 Z1127 86) u94 94),(R (R Z4784 u78 78) u91 91),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u121 Z2125 121),(R (R Z5500 u91 91) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u128 Z2890 128),Z6302,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4028 u78 78),(R Z7368 u95 95),(R u65 Z418 65)⟩,⟨Z1313,(R (R Z4891 u78 78) u124 124),Z1313,Z1313⟩,⟨(R u106 Z2281 106),(R Z5685 u102 102),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u121 Z3037 121),(R Z6546 u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z653,(R Z4341 u91 91),(R Z7584 u46 46),Z653⟩,⟨Z1571,Z5290,Z1571,Z1571⟩,⟨(R u128 Z2494 128),(R Z5840 u124 124),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3376,Z6761,Z3376,Z3376⟩⟩,⟨⟨Z914,Z4636,(R (R Z7755 u46 46) u94 94),Z914⟩,⟨(R u53 Z1888 53),Z5398,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2717 u124 124),(R Z6086 u46 46),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3596,(R Z6973 u95 95),Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37834 ok37834)
