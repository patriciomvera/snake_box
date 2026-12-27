import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s36353 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277089) (lf 120958627545120) (lf 90117)) (node (lf 125905692598437) (lf 131950321729620) (lf 125905692598437) (lf 125905692598437)) (node (lf 112713432342723) (lf 9150611993433217990732) (lf 112713432342723) (lf 112713432342723)) (node (lf 1013431976714764496) (lf 1022439173821022268) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1253521) (lf 3490133) (lf 990910676418101286) (lf 1253521)) (node (lf 90673421238057828838834188) (lf 8264952087519248678956) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12249124497688531337228) (lf 1022401787203895308) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 136905372803301) (lf 7305649320498383061004) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1204243) (lf 126452897726469) (lf 7969930296323065118788) (lf 1204243)) (node (lf 1466419) (lf 8043699246124900122670) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 846759199962005526) (lf 5839167571) (lf 5839167571)) (node (lf 1958119) (lf 7969669061156398088212) (lf 1958119) (lf 1958119))) (node (node (lf 14698373275) (lf 1035926877187244039) (lf 14698373275) (lf 14698373275)) (node (lf 11584834534455804051498) (lf 8855464075059188760628) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 103972048137830297449857048) (lf 1022420480512458788) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 136904835801273) (lf 6936804516513626652694) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1138823) (lf 3440943) (lf 1044942872669356064) (lf 1138823)) (node (lf 1035920284480454790) (lf 1080981567373705302) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15503794375) (lf 1035951066443415636) (lf 15503794375) (lf 15503794375)) (node (lf 130307766132901) (lf 1022435875822960708) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 13624254603) (lf 3490145) (lf 990910677089189936) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 8412634126500250615852) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8117504253868195217548) (lf 1022439170599796748) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909387) (lf 7969849200743446724620) (lf 909387) (lf 909387))) (node (node (lf 7748434236364146507923) (lf 1026915281966759980) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363464596172608782356) (lf 8265123225404600696878) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1531272257522516036) (lf 137999044313114) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16175145169) (lf 8191102047635353419796) (lf 16175145169) (lf 16175145169))) (node (node (lf 103364428988556) (lf 981886982274367546) (lf 103364428988556) (lf 103364428988556)) (node (lf 4094124077) (lf 1026922976333430842) (lf 4094124077) (lf 4094124077)) (node (lf 1558297154224209946) (lf 1022424878693253158) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 2040033) (lf 7305793441184017317910) (lf 2040033) (lf 2040033)))) (node (node (node (lf 1351813) (lf 3391803) (lf 8560081973902582349860) (lf 1351813)) (node (lf 12416524455) (lf 1026943869403299936) (lf 12416524455) (lf 12416524455)) (node (lf 7047094345) (lf 8855446079352376918102) (lf 7047094345) (lf 7047094345)) (node (lf 135805324288199) (lf 124809335406672) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11611021453) (lf 3285391) (lf 8191291218610912624696) (lf 11611021453)) (node (lf 97318524477583) (lf 8855419034664868462636) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966939791) (lf 124809334865934) (lf 14966939791) (lf 14966939791)) (node (lf 1859755) (lf 7674521152677973508110) (lf 1859755) (lf 1859755))) (node (node (lf 1253401) (lf 95666572001326) (lf 1253401) (lf 1253401)) (node (lf 9002857884217955877012) (lf 7896044232040197341236) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748167) (lf 1044959918455324698) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023635) (lf 990896381558767636) (lf 2023635) (lf 2023635))) (node (node (lf 104463940632718) (lf 112159112200268) (lf 104463940632718) (lf 104463940632718)) (node (lf 516143) (lf 8486511182484352008250) (lf 516143) (lf 516143)) (node (lf 53332690034775) (lf 124809335144496) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260681) (lf 999883785980084250) (lf 3260681) (lf 3260681)))) (node (node (node (lf 204817) (lf 3211591) (lf 999920074561929252) (lf 204817)) (node (lf 11611234443) (lf 1080990361923141637) (lf 11611234443) (lf 11611234443)) (node (lf 6107521035) (lf 9150621008329054142554) (lf 6107521035) (lf 6107521035)) (node (lf 62129454227497) (lf 1044959923018727518) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 2214731791) (lf 3187075) (lf 1044956072446328892) (lf 2214731791)) (node (lf 91882494582086001678942224) (lf 8043591159733843034158) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12396716473473078722576) (lf 1130517865612050452) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175177933) (lf 990895281644470286) (lf 16175177933) (lf 16175177933))) (node (node (lf 14564139161) (lf 1116988374160179246) (lf 14564139161) (lf 14564139161)) (node (lf 3825639465) (lf 1116991671688134708) (lf 3825639465) (lf 3825639465)) (node (lf 9076770979996205891734) (lf 124807857881120) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66527500640313) (lf 1044917583901622294) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013838499) (lf 117656670355540) (lf 12013838499) (lf 12013838499)) (node (lf 5570650179) (lf 8043744298613848326220) (lf 5570650179) (lf 5570650179)) (node (lf 53332690018337) (lf 1130525564609478712) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195157) (lf 120957285204000) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 286727) (lf 3195173) (lf 936852081955274784) (lf 286727)) (node (lf 8412526037914533249156) (lf 136348502523988) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412634141899923931268) (lf 981902372551442516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 811075) (lf 1022424880303865918) (lf 811075) (lf 811075))) (node (node (lf 1646745) (lf 3211609) (lf 8560118009296671146032) (lf 1646745)) (node (lf 95119232770189) (lf 7527109346167288709164) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793849485) (lf 1022408384273760268) (lf 121509793849485) (lf 121509793849485)) (node (lf 136904835899561) (lf 7305658327697637818380) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5570207763) (lf 810742494416699399) (lf 8560262135479863541828) (lf 5570207763)) (node (lf 12550840499) (lf 9150503890549486485550) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 1022424877619511318) (lf 6107619411) (lf 6107619411)) (node (lf 62129454063665) (lf 738671705165398036) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14698111115) (lf 1116991672560844852) (lf 14698111115) (lf 14698111115)) (node (lf 103916399648923) (lf 9150666023434607001652) (lf 103916399648923) (lf 103916399648923)) (node (lf 136903762043033) (lf 1022431475628900388) (lf 136903762043033) (lf 136903762043033)) (node (lf 3113068) (lf 8191183113528157863958) (lf 3113068) (lf 3113068)))) (node (node (node (lf 1335435) (lf 3244337) (lf 120960238354464) (lf 1335435)) (node (lf 2751782949) (lf 1008926172224684122) (lf 2751782949) (lf 2751782949)) (node (lf 127008023044291) (lf 1080989262411497556) (lf 127008023044291) (lf 127008023044291)) (node (lf 130307497435301) (lf 1130525565414785092) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 13624369291) (lf 3457381) (lf 7674692312553558081592) (lf 13624369291)) (node (lf 34637904994343) (lf 1026915279752036396) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854109071898083468) (lf 1022399588314824718) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 614443) (lf 990900779068473356) (lf 614443) (lf 614443))) (node (node (lf 83418980840614172431630340) (lf 1035922479140667399) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103915996995749) (lf 9150566940944269787182) (lf 103915996995749) (lf 103915996995749)) (node (lf 1531272257522401300) (lf 1022413882771505178) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8892402629997261095088) (lf 7010591491709087449108) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 990895282450497676) (lf 1008908580172857402) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12685107373) (lf 8043744288718243676218) (lf 12685107373) (lf 12685107373)) (node (lf 122610379350171) (lf 1130522264866586662) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195139) (lf 8191246163922941165590) (lf 3195139) (lf 3195139)))) (node (node (node (lf 188423) (lf 3522875) (lf 990893084097576996) (lf 188423)) (node (lf 15637749925) (lf 1035951068658057312) (lf 15637749925) (lf 15637749925)) (node (lf 14564270279) (lf 9150611998930776129622) (lf 14564270279) (lf 14564270279)) (node (lf 9076870068535266394278) (lf 1044959922079203408) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1171471) (lf 3457393) (lf 1044956072177893432) (lf 1171471)) (node (lf 96218744414351) (lf 8855446056262632734764) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040845455) (lf 137998641659924) (lf 16040845455) (lf 16040845455)) (node (lf 9224444023323630321834) (lf 792711602964267022) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5972893719) (lf 981880382318559239) (lf 5972893719) (lf 5972893719)) (node (lf 3825623063) (lf 9150422829054728552500) (lf 3825623063) (lf 3825623063)) (node (lf 122610110881943) (lf 137999849668640) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056371) (lf 999920073488187412) (lf 2056371) (lf 2056371))) (node (node (lf 122058542596238) (lf 981896877879017548) (lf 122058542596238) (lf 122058542596238)) (node (lf 12819325103) (lf 8855464078357723643962) (lf 12819325103) (lf 12819325103)) (node (lf 123710025195735) (lf 846777891659677752) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195149) (lf 990895282449776666) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598041) (lf 3342663) (lf 8560081975002093977638) (lf 598041)) (node (lf 12550758563) (lf 1117024657909678192) (lf 12550758563) (lf 12550758563)) (node (lf 13758980235) (lf 9150612004428334268512) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642281) (lf 7674485122781442850828) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3288473613) (lf 3416479) (lf 990900782423916606) (lf 3288473613)) (node (lf 11879702701) (lf 9150395804158429397038) (lf 11879702701) (lf 11879702701)) (node (lf 16174948557) (lf 1022439171136667668) (lf 16174948557) (lf 16174948557)) (node (lf 15906480301) (lf 990899679691046926) (lf 15906480301) (lf 15906480301))) (node (node (lf 1270046982567772170) (lf 98964972666932) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 11511308765289616048152) (lf 8855401024664405458996) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332287348821) (lf 138003205521440) (lf 53332287348821) (lf 53332287348821)) (node (lf 1693419987324829752) (lf 8191093041535610290198) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 8338730055520019054755) (lf 123151745449989) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 9150548943038434689100) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457315872) (lf 1022424880169648188) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326229) (lf 120957419438112) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 548875) (lf 3162407) (lf 1044938474622779424) (lf 548875)) (node (lf 3154436131) (lf 1008923973201428566) (lf 3154436131) (lf 3154436131)) (node (lf 1630279) (lf 1080981565829988436) (lf 1630279) (lf 1630279)) (node (lf 1859779) (lf 1130517868430622782) (lf 1859779) (lf 1859779))) (node (node (lf 1006739467) (lf 3359067) (lf 990896383437815856) (lf 1006739467)) (node (lf 103915728511117) (lf 8264979109117012951084) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306960662733) (lf 1022420478901846028) (lf 130306960662733) (lf 130306960662733)) (node (lf 9150634525732254580904) (lf 7674638245168773726220) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10403094675) (lf 918828887084204039) (lf 990910679236673616) (lf 10403094675)) (node (lf 12550824083) (lf 1026916379263664174) (lf 12550824083) (lf 12550824083)) (node (lf 14430134419) (lf 1022435872735952918) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074449) (lf 936830091722489876) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14832328853) (lf 918836587625283642) (lf 14832328853) (lf 14832328853)) (node (lf 9224227824150620029098) (lf 8265060181606887161914) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1117012018962432152) (lf 1044959919126413348) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 25502253116) (lf 7674692293861860409366) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 1597603) (lf 3424565) (lf 127558113624096) (lf 1597603)) (node (lf 3288670245) (lf 1035947767908483077) (lf 3288670245) (lf 3288670245)) (node (lf 4899528773) (lf 1117024657037197396) (lf 4899528773) (lf 4899528773)) (node (lf 9003056068993060733092) (lf 1130522267014070342) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 9887652990688889487364) (lf 3457383) (lf 8560136028093227171896) (lf 9887652990688889487364)) (node (lf 91277957943850287122169894) (lf 8043744281021662281772) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14966988999) (lf 1022413881966198798) (lf 14966988999) (lf 14966988999)) (node (lf 2056429) (lf 990910674673270796) (lf 2056429) (lf 2056429))) (node (node (lf 12147957909) (lf 810743599364210734) (lf 12147957909) (lf 12147957909)) (node (lf 101716973625493) (lf 9150593962542034059310) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 1022424877887946778) (lf 48934106488855) (lf 48934106488855)) (node (lf 203416228479026) (lf 8191183112428646236180) (lf 203416228479026) (lf 203416228479026))) (node (node (lf 14966546583) (lf 1035930175722176517) (lf 14966546583) (lf 14966546583)) (node (lf 12685058221) (lf 8855401027962940342330) (lf 12685058221) (lf 12685058221)) (node (lf 9224362949183415074970) (lf 1044959919260631078) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3416479) (lf 8560226081394077073430) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1237127) (lf 3547567) (lf 7674692301558441803812) (lf 1237127)) (node (lf 8560118009301034123428) (lf 1117015861950873696) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638012101) (lf 8412724223781565628506) (lf 15638012101) (lf 15638012101)) (node (lf 1908841) (lf 999917871176597592) (lf 1908841) (lf 1908841))) (node (node (lf 11745239183) (lf 3424627) (lf 990899682778054716) (lf 11745239183)) (node (lf 8781442908838841073806) (lf 9150611975841031946284) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071978771065159822) (lf 1130500273425743892) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7584194637) (lf 990882087504740366) (lf 7584194637) (lf 7584194637))) (node (node (lf 3825475609) (lf 1026916381478387758) (lf 3825475609) (lf 3825475609)) (node (lf 4228276263) (lf 8265060178308352278580) (lf 4228276263) (lf 4228276263)) (node (lf 122609976631447) (lf 138001057775648) (lf 122609976631447) (lf 122609976631447)) (node (lf 9224480056518695862450) (lf 8191048005539336503318) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 158336117121048) (lf 1008918475777507404) (lf 158336117121048) (lf 158336117121048)) (node (lf 1564849) (lf 9150666026733141884986) (lf 1564849) (lf 1564849)) (node (lf 15101321431) (lf 1022424879901212728) (lf 15101321431) (lf 15101321431)) (node (lf 3326221) (lf 8560226083593100328986) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1187975) (lf 3211601) (lf 7010609516003201613862) (lf 1187975)) (node (lf 24741897609229) (lf 783720898799976492) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698504387) (lf 8855473108646722584676) (lf 14698504387) (lf 14698504387)) (node (lf 108807751488355205353373736) (lf 6936651388628737638412) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5436219409) (lf 3539325) (lf 8560226103384309628990) (lf 5436219409)) (node (lf 11879702673) (lf 8043618181331607306286) (lf 11879702673) (lf 11879702673)) (node (lf 16175079633) (lf 1022401787874983958) (lf 16175079633) (lf 16175079633)) (node (lf 925807) (lf 990906276760911886) (lf 925807) (lf 925807))) (node (node (lf 1269907) (lf 1008905281503756340) (lf 1269907) (lf 1269907)) (node (lf 136901614280873) (lf 8486484157588052852788) (lf 136901614280873) (lf 136901614280873)) (node (lf 53332287332377) (lf 124809468690464) (lf 53332287332377) (lf 53332287332377)) (node (lf 136905775456473) (lf 990883187553255446) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 55528894341157) (lf 125351037140997) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734412161093) (lf 8855419052257054507084) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321437) (lf 1022431477239513148) (lf 15101321437) (lf 15101321437)) (node (lf 3277079) (lf 936845484885409824) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 999903577189629984) (lf 1138821)) (node (lf 127004935774371) (lf 1035945568885194757) (lf 127004935774371) (lf 127004935774371)) (node (lf 12027736550504451858438) (lf 1035947767908483156) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 13134568226422340206660) (lf 1044959920871243838) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 5033385995) (lf 3490139) (lf 7969930285327948841008) (lf 5033385995)) (node (lf 130303739076749) (lf 918828887621337132) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 1022431474018287628) (lf 121509793800333) (lf 121509793800333)) (node (lf 893027) (lf 990893082486964236) (lf 893027) (lf 893027))) (node (node (lf 12013723795) (lf 981879285827190828) (lf 999920078051590232) (lf 12013723795)) (node (lf 33538930286613) (lf 8043744282121173909550) (lf 33538930286613) (lf 33538930286613)) (node (lf 48933972369477) (lf 1130525562327777302) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507057856689) (lf 7231862348601457147924) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12684796045) (lf 963872583764852794) (lf 12684796045) (lf 12684796045)) (node (lf 9224227823600260169882) (lf 9150503897146556252218) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232909905947) (lf 846767996055027750) (lf 52232909905947) (lf 52232909905947)) (node (lf 25636356158) (lf 8560136009401529499670) (lf 25636356158) (lf 25636356158)))) (node (node (node (lf 303109) (lf 3227961) (lf 6789194542823244169252) (lf 303109)) (node (lf 7046832169) (lf 1080983766396960858) (lf 7046832169) (lf 7046832169)) (node (lf 5436416069) (lf 8855419057754612645974) (lf 5436416069) (lf 5436416069)) (node (lf 13208364209916567371846) (lf 1044959921408114758) (lf 13208364209916567371846) (lf 13208364209916567371846))) (node (node (lf 9887797121270329483268) (lf 3342697) (lf 990899682509619256) (lf 9887797121270329483268)) (node (lf 91277957943849737030778894) (lf 9150548925446248644652) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14966988943) (lf 1022424877082640398) (lf 14966988943) (lf 14966988943)) (node (lf 2056431) (lf 675618011578810382) (lf 2056431) (lf 2056431))) (node (node (lf 10256777027746147745798) (lf 837765192095219719) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 6936804533563976614036) (lf 8855473078959908634670) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12617996333166656897046) (lf 1022435873004388378) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 2007251) (lf 7674692292762348781588) (lf 2007251) (lf 2007251))) (node (node (lf 12819030159) (lf 1080966174076698682) (lf 12819030159) (lf 12819030159)) (node (lf 1564735) (lf 8486484160886587736122) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 1130507971886301232) (lf 14832853197) (lf 14832853197)) (node (lf 3383707) (lf 8560289131788860375062) (lf 3383707) (lf 3383707)))) (node (node (node (lf 139271) (lf 3260741) (lf 990896382632509476) (lf 139271)) (node (lf 3959808043) (lf 1035953267681312868) (lf 3959808043) (lf 3959808043)) (node (lf 8560262142083443769540) (lf 8486529214475047567450) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129454243881) (lf 124809469722718) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11745222795) (lf 3408249) (lf 8191291220809935880252) (lf 11745222795)) (node (lf 1450033) (lf 6862999539014284247086) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 1022421578950361108) (lf 62128917192781) (lf 62128917192781)) (node (lf 7315693613) (lf 7305739393590442262542) (lf 7315693613) (lf 7315693613))) (node (node (lf 12416393367) (lf 1080959577006932014) (lf 12416393367) (lf 12416393367)) (node (lf 1396149973103820822) (lf 1008905279020630068) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 135804116066455) (lf 124807320944672) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130791) (lf 936831191234117654) (lf 16712130791) (lf 16712130791))) (node (node (lf 2617548835) (lf 1080976069681348684) (lf 2617548835) (lf 2617548835)) (node (lf 1515697) (lf 1026932871938080844) (lf 1515697) (lf 1515697)) (node (lf 1827035) (lf 1022435875017654328) (lf 1827035) (lf 1827035)) (node (lf 3260687) (lf 1044956070164627482) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1187973) (lf 3342673) (lf 7969849215037097885734) (lf 1187973)) (node (lf 33538124849165) (lf 6862999537914772619308) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249124497688531386436) (lf 138001326563388) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 128108608659625) (lf 8191029985643268849676) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 11879456909) (lf 3441023) (lf 999920076306759742) (lf 11879456909)) (node (lf 16174686381) (lf 8855274920576303972398) (lf 16174686381) (lf 16174686381)) (node (lf 132505178579145) (lf 1022408384944848918) (lf 132505178579145) (lf 132505178579145)) (node (lf 909359) (lf 675621310113693716) (lf 909359) (lf 909359))) (node (node (lf 12550627475) (lf 1026919677798285319) (lf 12550627475) (lf 12550627475)) (node (lf 1116994424494424216) (lf 8486511179185817124916) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 103971162662587912732344344) (lf 1022408385884373028) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136905641238745) (lf 7010555464011580047382) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 125905424130211) (lf 126450682986501) (lf 125905424130211) (lf 125905424130211)) (node (lf 97926090784102505085681668) (lf 8855446073854818779212) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709890961617) (lf 1130522266342981692) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244315) (lf 1044931877552914464) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 155653) (lf 3293473) (lf 999900278654697504) (lf 155653)) (node (lf 125906229502117) (lf 131948912214023) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840311491) (lf 8855473095452583051340) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859683) (lf 1130525564877914172) (lf 1859683) (lf 1859683))) (node (node (lf 1384593) (lf 3359063) (lf 999920074696146982) (lf 1384593)) (node (lf 97318390292645) (lf 8412526040109193527340) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082885) (lf 124803965255692) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789388489) (lf 7674584201973245181964) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1543675923) (lf 783720902088310828) (lf 990906280384790596) (lf 1543675923)) (node (lf 434227) (lf 8265060175009817395246) (lf 434227) (lf 434227)) (node (lf 6107603027) (lf 1022420479572934678) (lf 6107603027) (lf 6107603027)) (node (lf 16040911023) (lf 990874391325884436) (lf 16040911023) (lf 16040911023))) (node (node (lf 12550627475) (lf 1035926879402246196) (lf 12550627475) (lf 12550627475)) (node (lf 11584834534455803985946) (lf 9150611980239078457396) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 136904298930391) (lf 1022421580024102948) (lf 136904298930391) (lf 136904298930391)) (node (lf 9187586568371679461560) (lf 7674674279463350894614) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1204359) (lf 3457327) (lf 120959567183904) (lf 1204359)) (node (lf 1035923583082487942) (lf 1117010363385823237) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127008023060679) (lf 1080987063388209236) (lf 127008023060679) (lf 127008023060679)) (node (lf 134705812644037) (lf 124809335308356) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 10403045515) (lf 3514795) (lf 8191327243009885143088) (lf 10403045515)) (node (lf 8707709974640019669132) (lf 963864884029325356) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707800064226900869260) (lf 1130525561656688652) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909355) (lf 990896381021896716) (lf 909355) (lf 909355))) (node (node (lf 1220629) (lf 1026915279751708679) (lf 1220629) (lf 1220629)) (node (lf 11363464594523139899412) (lf 8412697177994545545262) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1531272257522515988) (lf 1022407285701640218) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16175145137) (lf 8560036929110215540756) (lf 16175145137) (lf 16175145137))) (node (node (lf 120956615032972) (lf 981886979388424199) (lf 120956615032972) (lf 120956615032972)) (node (lf 4094074925) (lf 1035930175722389562) (lf 4094074925) (lf 4094074925)) (node (lf 1558295504352788506) (lf 1022425978204897318) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1974497) (lf 8191237156723686408214) (lf 1974497) (lf 1974497)))) (node (node (node (lf 1613957) (lf 3440955) (lf 6936804524210208047140) (lf 1613957)) (node (lf 15637749927) (lf 1035951066443415557) (lf 15637749927) (lf 15637749927)) (node (lf 7047159881) (lf 9150593984532266614870) (lf 7047159881) (lf 7047159881)) (node (lf 135805324288167) (lf 138003474939984) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 13758505101) (lf 3375473) (lf 990910677626060856) (lf 13758505101)) (node (lf 131403519221927) (lf 9150566939844758159404) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040845511) (lf 1022439170734014478) (lf 16040845511) (lf 16040845511)) (node (lf 2056395) (lf 990874390923231246) (lf 2056395) (lf 2056395))) (node (node (lf 1677910037) (lf 963865986695086126) (lf 1677910037) (lf 1677910037)) (node (lf 9002857885867424645268) (lf 8043618184630142189620) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748119) (lf 124805575901216) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023603) (lf 8560145015501272629268) (lf 2023603) (lf 2023603))) (node (node (lf 122056126677134) (lf 112155823800327) (lf 122056126677134) (lf 122056126677134)) (node (lf 12819325103) (lf 8855446063959214129210) (lf 12819325103) (lf 12819325103)) (node (lf 6510338139) (lf 138003474677808) (lf 6510338139) (lf 6510338139)) (node (lf 3293449) (lf 990893083426488346) (lf 3293449) (lf 3293449)))) (node (node (node (lf 335889) (lf 3227975) (lf 1044956070835716132) (lf 335889)) (node (lf 11745452195) (lf 1080990363332509798) (lf 11745452195) (lf 11745452195)) (node (lf 1679563) (lf 9150666044325327929434) (lf 1679563) (lf 1679563)) (node (lf 66527500738633) (lf 1130531064717836382) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288473615) (lf 3219847) (lf 7674728344649111994430) (lf 3288473615)) (node (lf 11216124826914795126800) (lf 8264952088618760306734) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553901350691461164236816) (lf 1022435872601735188) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175177901) (lf 7674701296663068655630) (lf 16175177901) (lf 16175177901))) (node (node (lf 972878684850667668) (lf 837768490630152197) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8120639541) (lf 8043744285419708792884) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061472918) (lf 124808529051680) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 206716307046488) (lf 6936714444521079078934) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 11476983971) (lf 117656804573268) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 8265105227498765598796) (lf 13356277955) (lf 13356277955)) (node (lf 53332689952801) (lf 1044959920468590648) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227925) (lf 999889283538255904) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 548871) (lf 3227941) (lf 972880879511109664) (lf 548871)) (node (lf 8412526040113556504708) (lf 981902375437156438) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026930679425286276) (lf 1008923970718318676) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 811043) (lf 1130512370872401982) (lf 811043) (lf 811043))) (node (node (lf 1646761) (lf 3227993) (lf 990895283926171696) (lf 1646761)) (node (lf 103915728511141) (lf 837764094328520748) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301381) (lf 1022413881831981068) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150666052579048063176) (lf 990883186882166796) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1812127763) (lf 837764092583575557) (lf 999920076709412932) (lf 1812127763)) (node (lf 12148170915) (lf 963865983540953134) (lf 12148170915) (lf 12148170915)) (node (lf 6107586579) (lf 1022425977131155478) (lf 6107586579) (lf 6107586579)) (node (lf 13577312605488510992464) (lf 792714901499150356) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14698373275) (lf 1116991671687872519) (lf 14698373275) (lf 14698373275)) (node (lf 105015911276699) (lf 918836584202731578) (lf 105015911276699) (lf 105015911276699)) (node (lf 1117015867454570696) (lf 1022435873675477028) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 25502253116) (lf 8560117995003019984918) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 1597579) (lf 3260721) (lf 120960775290912) (lf 1597579)) (node (lf 3288670247) (lf 1008926172358901850) (lf 3288670247) (lf 3288670247)) (node (lf 15503909063) (lf 1117018059967332436) (lf 15503909063) (lf 15503909063)) (node (lf 9003074085041039229124) (lf 1044959921273897028) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7453250302387237781643) (lf 3359079) (lf 7969840217733447778360) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 1035922479140995116) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027415751) (lf 124804099473422) (lf 14027415751) (lf 14027415751)) (node (lf 13355938164704931299370) (lf 7969930265536739541004) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 10182981059645284720644) (lf 1080958477495304236) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 99517816152213) (lf 8412724199592309817390) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 846761398985261082) (lf 1761367) (lf 1761367)) (node (lf 811091) (lf 7231952420594004721684) (lf 811091) (lf 811091))) (node (node (lf 120958896734348) (lf 1026922976333217797) (lf 120958896734348) (lf 120958896734348)) (node (lf 1548475) (lf 8265105217603160948794) (lf 1548475) (lf 1548475)) (node (lf 9224371956933029675210) (lf 124809335062566) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227907) (lf 8560181045397803286550) (lf 3227907) (lf 3227907)))) (node (node (node (lf 319495) (lf 3195197) (lf 8191183121224739258404) (lf 319495)) (node (lf 12416589993) (lf 1080987064797626464) (lf 12416589993) (lf 12416589993)) (node (lf 15638012103) (lf 8855473100950141190230) (lf 15638012103) (lf 15638012103)) (node (lf 8781695141208057757862) (lf 1130531063778312272) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1215980696489771014) (lf 3482023) (lf 7674701321951836094524) (lf 1215980696489771014)) (node (lf 105015105872015) (lf 9150593961442522431532) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071978771065159878) (lf 1022407285298987028) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1941613) (lf 936826793187606542) (lf 1941613) (lf 1941613))) (node (node (lf 2214797333) (lf 981880385338818606) (lf 2214797333) (lf 2214797333)) (node (lf 4228325415) (lf 918833285667848244) (lf 4228325415) (lf 4228325415)) (node (lf 135804250415303) (lf 124806381305888) (lf 135804250415303) (lf 135804250415303)) (node (lf 1859795) (lf 6936669408524805292054) (lf 1859795) (lf 1859795))) (node (node (lf 999903581216882830) (lf 981896878013235276) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 1564861) (lf 9150611983537613340730) (lf 1564861) (lf 1564861)) (node (lf 15101321435) (lf 1022420481854636088) (lf 15101321435) (lf 15101321435)) (node (lf 3244301) (lf 990896381961420826) (lf 3244301) (lf 3244301)))) (node (node (node (lf 598057) (lf 3440973) (lf 7674674288259443916838) (lf 598057)) (node (lf 12550758539) (lf 1117024658043895920) (lf 12550758539) (lf 12550758539)) (node (lf 1663171) (lf 8855473106447699329120) (lf 1663171) (lf 1663171)) (node (lf 108807456308923179341512744) (lf 990869992742436876) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5435957261) (lf 3441021) (lf 7969930293024530235454) (lf 5435957261)) (node (lf 132503030849709) (lf 7527109347266800336942) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027432081) (lf 1130525562193559572) (lf 14027432081) (lf 14027432081)) (node (lf 1080994217999302828) (lf 7969885230639977381902) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1270064574753816586) (lf 98961684070407) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 12416622761) (lf 9150548929844295155764) (lf 12416622761) (lf 12416622761)) (node (lf 66526426882133) (lf 14764761120) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130793) (lf 6936723451720333836310) (lf 16712130793) (lf 16712130793))) (node (node (lf 1351717) (lf 123154228576340) (lf 1351717) (lf 1351717)) (node (lf 8338874188302428700867) (lf 8265123241897275113548) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457250336) (lf 891816086956720188) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162391) (lf 1044926379994693664) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 286739) (lf 3227943) (lf 936853181466918944) (lf 286739)) (node (lf 6912598055) (lf 1008923973335646294) (lf 6912598055) (lf 6912598055)) (node (lf 12027664485213765386246) (lf 1117010363385823316) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1859747) (lf 972881979761164350) (lf 1859747) (lf 1859747))) (node (node (lf 1812045835) (lf 3391835) (lf 990899681972748336) (lf 1812045835)) (node (lf 130304812916909) (lf 8412553061706957799468) (lf 130304812916909) (lf 130304812916909)) (node (lf 121510062301325) (lf 1022421578413490188) (lf 121510062301325) (lf 121510062301325)) (node (lf 9150666052579047833768) (lf 7969786150348663422988) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 12013707411) (lf 94566926155820) (lf 8560262142076933308496) (lf 12013707411)) (node (lf 837768498751226002) (lf 1035923578652622894) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14698569923) (lf 124809334931478) (lf 14698569923) (lf 14698569923)) (node (lf 16175194321) (lf 120956211429396) (lf 16175194321) (lf 16175194321))) (node (node (lf 12684845197) (lf 102260219002885) (lf 12684845197) (lf 12684845197)) (node (lf 9224227824150620029082) (lf 8412634134196832010298) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9150593986187843141784) (lf 1022413883576811558) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 7449862207) (lf 7969840199041750106134) (lf 7449862207) (lf 7449862207)))) (node (node (node (lf 7158066364012550996100) (lf 3522869) (lf 7969741127546529169444) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 1035947767908483079) (lf 3825541157) (lf 3825541157)) (node (lf 5436416071) (lf 8265123247394833252438) (lf 5436416071) (lf 5436416071)) (node (lf 9003074083391570215076) (lf 124809335324742) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9887797105876965343236) (lf 3228009) (lf 7674701319752812838968) (lf 9887797105876965343236)) (node (lf 91277957880799342247591950) (lf 8265105209906579554348) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16040730823) (lf 1022418280012775438) (lf 16040730823) (lf 16040730823)) (node (lf 1941707) (lf 999920072951316492) (lf 1941707) (lf 1941707))) (node (node (lf 810731505810817156) (lf 810743599498428462) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025317) (lf 8486529190285791756334) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232641470535) (lf 1022425977399590938) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023669) (lf 8560117993903508357140) (lf 2023669) (lf 2023669))) (node (node (lf 12819062927) (lf 1035930177802911802) (lf 12819062927) (lf 12819062927)) (node (lf 1548469) (lf 9150548933142830039098) (lf 1548469) (lf 1548469)) (node (lf 9224371956382669815962) (lf 1022418282294476848) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3449251) (lf 990910675344359446) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1368199) (lf 3178821) (lf 7969840206738331500580) (lf 1368199)) (node (lf 1400875) (lf 1035953265466703877) (lf 1400875) (lf 1400875)) (node (lf 14564335817) (lf 8486511200076538052698) (lf 14564335817) (lf 14564335817)) (node (lf 62129454243941) (lf 1022439175700070488) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1187983) (lf 3473779) (lf 990900782289698876) (lf 1187983)) (node (lf 8781505959783715651726) (lf 8855473077860397006892) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071978771065127054) (lf 1022418280415428628) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7584194605) (lf 990883187016384526) (lf 7584194605) (lf 7584194605))) (node (node (lf 5972959257) (lf 1026916381612605486) (lf 5972959257) (lf 5972959257)) (node (lf 4228276247) (lf 9150503893848021368884) (lf 4228276247) (lf 4228276247)) (node (lf 118211661586583) (lf 103360737280032) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114405) (lf 792716001010778134) (lf 16712114405) (lf 16712114405))) (node (node (lf 158336117121040) (lf 1026932871938015239) (lf 158336117121040) (lf 158336117121040)) (node (lf 12685090993) (lf 963882476215369804) (lf 12685090993) (lf 12685090993)) (node (lf 1843423) (lf 1022425979412856888) (lf 1843423) (lf 1843423)) (node (lf 3162383) (lf 990910675612794906) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1253511) (lf 3244369) (lf 7969840207837843128358) (lf 1253511)) (node (lf 33538393350181) (lf 8043564137036567134252) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698504331) (lf 9150621013826612281444) (lf 14698504331) (lf 14698504331)) (node (lf 132506789404901) (lf 7305586270103599759372) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 9731956877) (lf 3359103) (lf 990910678028714046) (lf 9731956877)) (node (lf 16174686383) (lf 8264979110216524578862) (lf 16174686383) (lf 16174686383)) (node (lf 15101206673) (lf 124804636344342) (lf 15101206673) (lf 15101206673)) (node (lf 7584210991) (lf 990910674807488526) (lf 7584210991) (lf 7584210991))) (node (node (lf 1269899) (lf 1008905279020367879) (lf 1269899) (lf 1269899)) (node (lf 136901614280857) (lf 8855419039062914973748) (lf 136901614280857) (lf 136901614280857)) (node (lf 66526426865737) (lf 138003608223776) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712114409) (lf 8191102048734865047574) (lf 16712114409) (lf 16712114409))) (node (node (lf 88253503491431971867082756) (lf 125353251864660) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55530505183301) (lf 9150566957436944203852) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025179345) (lf 1130517868296405052) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326231) (lf 972874282441244704) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1204357) (lf 3522861) (lf 1044939574134423584) (lf 1204357)) (node (lf 127005338427555) (lf 1035945570965700694) (lf 127005338427555) (lf 127005338427555)) (node (lf 12027736550504384708614) (lf 1080983764853276756) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13134568226422340206628) (lf 1130531062570352702) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 9597722763) (lf 3318163) (lf 990906279042613296) (lf 9597722763)) (node (lf 6936768500368374268044) (lf 7896125292435443646508) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886822541) (lf 1130517865075179532) (lf 130305886822541) (lf 130305886822541)) (node (lf 893003) (lf 7674692288364302270476) (lf 893003) (lf 893003))) (node (node (lf 14161207443) (lf 1008900883457245228) (lf 1044956074325377112) (lf 14161207443)) (node (lf 31339638464533) (lf 8265105211006091182126) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972369429) (lf 1044959918186889238) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175177937) (lf 7674584206371291693076) (lf 16175177937) (lf 16175177937))) (node (node (lf 14832279693) (lf 963872580610506759) (lf 14832279693) (lf 14832279693)) (node (lf 1548349) (lf 963872580610719802) (lf 1548349) (lf 1548349)) (node (lf 50033349713947) (lf 1022420480646676518) (lf 50033349713947) (lf 50033349713947)) (node (lf 210014103650366) (lf 7674701301061115166742) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 565253) (lf 3277113) (lf 7969786163542802956324) (lf 565253)) (node (lf 7046897705) (lf 1117012563281772634) (lf 7046897705) (lf 7046897705)) (node (lf 5973286981) (lf 9150566962934502342742) (lf 5973286981) (lf 5973286981)) (node (lf 13208364209916567371814) (lf 1130531063107223622) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 11610988683) (lf 3359083) (lf 8191237175415384080440) (lf 11610988683)) (node (lf 97318524510375) (lf 8265123224305089069100) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040730767) (lf 1022425976594284558) (lf 16040730767) (lf 16040730767)) (node (lf 1958091) (lf 6124994650483552600078) (lf 1958091) (lf 1958091))) (node (node (lf 14429659287) (lf 918829990421299246) (lf 14429659287) (lf 14429659287)) (node (lf 9002857885867424759972) (lf 9150666020136072118318) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12617969311018801217558) (lf 124809334964250) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2007219) (lf 7969840197942238478356) (lf 2007219) (lf 2007219))) (node (node (lf 14966513807) (lf 1080966172666970119) (lf 14966513807) (lf 14966513807)) (node (lf 4228341807) (lf 8855419042361449857082) (lf 4228341807) (lf 4228341807)) (node (lf 15101305037) (lf 1022424879364341808) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 792718200034033690) (lf 3178761) (lf 3178761)))) (node (node (node (lf 204807) (lf 3293509) (lf 990906278237306916) (lf 204807)) (node (lf 11745468587) (lf 1080989263820882020) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 8855464095949909688410) (lf 1663051) (lf 1663051)) (node (lf 66527500755017) (lf 138003609256030) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1433743) (lf 3424633) (lf 990910677894496316) (lf 1433743)) (node (lf 62125695688749) (lf 7527082325669036064814) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843418129) (lf 1022424877485293588) (lf 62127843418129) (lf 62127843418129)) (node (lf 893005) (lf 7674674275065304383502) (lf 893005) (lf 893005))) (node (node (lf 14563877015) (lf 1080959575597105159) (lf 14563877015) (lf 14563877015)) (node (lf 1396146674166186006) (lf 1026919677798547508) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 9076798002144061571270) (lf 138001460477984) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130775) (lf 972859988789952534) (lf 16712130775) (lf 16712130775))) (node (node (lf 87650737709102135901454371) (lf 1080976068271767559) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 104466222612656) (lf 1035940071327039564) (lf 104466222612656) (lf 104466222612656)) (node (lf 1827031) (lf 124809335210040) (lf 1827031) (lf 1827031)) (node (lf 3293455) (lf 828752495148040224) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1253509) (lf 3375445) (lf 990896382766727206) (lf 1253509)) (node (lf 90673421238059478307651620) (lf 7527082324569524437036) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12248998395249496195084) (lf 1022395190134030348) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 136905372803303) (lf 792710503452639244) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14026940557) (lf 3473791) (lf 1044956072580546622) (lf 14026940557)) (node (lf 16174686377) (lf 9150422825756193669166) (lf 16174686377) (lf 16174686377)) (node (lf 132505178579089) (lf 1022413882503069718) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194343) (lf 6789077440436839301140) (lf 16175194343) (lf 16175194343))) (node (node (lf 14698111123) (lf 1026919680147488820) (lf 14698111123) (lf 14698111123)) (node (lf 1531963) (lf 8855446060660679245876) (lf 1531963) (lf 1531963)) (node (lf 103972048137830297584173080) (lf 1022413883442593828) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 16712016089) (lf 7674638250666331865110) (lf 16712016089) (lf 16712016089))) (node (node (lf 99517413499043) (lf 126452763508820) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681079912863791333380) (lf 9150593979034708475980) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305049) (lf 120958896332860) (lf 15101305049) (lf 15101305049)) (node (lf 3178785) (lf 846777889042399264) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 90119) (lf 3326241) (lf 1044936275599491104) (lf 90119)) (node (lf 6641602578041397330052) (lf 131950455947348) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125907840344261) (lf 9150621000632472748108) (lf 125907840344261) (lf 125907840344261)) (node (lf 827491) (lf 1044938474623098940) (lf 827491) (lf 827491))) (node (node (lf 1646737) (lf 3424599) (lf 7674674293757002055728) (lf 1646737)) (node (lf 103915728511147) (lf 8486313016404165951532) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724082829) (lf 137998104789004) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789388457) (lf 7969732107153134878732) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1812111379) (lf 810742494416699397) (lf 8560226106682844512324) (lf 1812111379)) (node (lf 3959857203) (lf 8412634127599762243630) (lf 3959857203) (lf 3959857203)) (node (lf 5704933443) (lf 1130506870629826582) (lf 5704933443) (lf 5704933443)) (node (lf 1958063) (lf 8191029990041315360788) (lf 1958063) (lf 1958063))) (node (node (lf 14698111123) (lf 1080962875541815348) (lf 14698111123) (lf 14698111123)) (node (lf 11584825526706189451290) (lf 8855473082258443518004) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123709622509721) (lf 1022424878559035428) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056411) (lf 7969822184643240591382) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1335431) (lf 3178801) (lf 999907975236206624) (lf 1335431)) (node (lf 1035923583015338118) (lf 1117010363385823239) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430036163) (lf 1117015860944044116) (lf 14430036163) (lf 14430036163)) (node (lf 134705812644005) (lf 138003474841668) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 11476787339) (lf 3375461) (lf 999920075367235632) (lf 11476787339)) (node (lf 8707709976289488437388) (lf 981879282807242796) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132620) (lf 1044959917515800588) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811083) (lf 7674728317161321299980) (lf 811083) (lf 811083))) (node (node (lf 10182836929063844724740) (lf 1026915282100977708) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973740197) (lf 8486484154289517969454) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544182333624451366932) (lf 1022408385213284378) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 132506789224625) (lf 6789194534027151147028) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 120958896783508) (lf 981886982408585274) (lf 120958896783508) (lf 120958896783508)) (node (lf 1423171021246464044) (lf 1080966172667183162) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 12765570287405265141786) (lf 1022431475763118118) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 16644964576) (lf 7674737329858134196246) (lf 16644964576) (lf 16644964576)))) (node (node (node (lf 1105927) (lf 3473723) (lf 7010591500505180471332) (lf 1105927)) (node (lf 11879653541) (lf 1035951068523839584) (lf 11879653541) (lf 11879653541)) (node (lf 13490512069) (lf 8486529212276024311894) (lf 13490512069) (lf 13490512069)) (node (lf 128108608413863) (lf 1022439175163199568) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13758734477) (lf 3408241) (lf 8191327247407931654200) (lf 13758734477)) (node (lf 105015240155279) (lf 8412724198492798189612) (lf 105015240155279) (lf 105015240155279)) (node (lf 14966907023) (lf 1044959917650018318) (lf 14966907023) (lf 14966907023)) (node (lf 2056363) (lf 8191029986742780477454) (lf 2056363) (lf 2056363))) (node (node (lf 2214797335) (lf 963865986829303854) (lf 2214797335) (lf 2214797335)) (node (lf 4228325427) (lf 8264979113515059462196) (lf 4228325427) (lf 4228325427)) (node (lf 122610110881991) (lf 137999715434528) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056419) (lf 990900779605344276) (lf 2056419) (lf 2056419))) (node (node (lf 122058542629014) (lf 963882479369502796) (lf 122058542629014) (lf 122058542629014)) (node (lf 1564859) (lf 9150593969139103825978) (lf 1564859) (lf 1564859)) (node (lf 6510338135) (lf 1022439173015715888) (lf 6510338135) (lf 6510338135)) (node (lf 3326217) (lf 7674692296060883664922) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598033) (lf 3260743) (lf 6789194543922755797030) (lf 598033)) (node (lf 12550791339) (lf 1080990363466727526) (lf 12550791339) (lf 12550791339)) (node (lf 13758980291) (lf 8486529217773582450784) (lf 13758980291) (lf 13758980291)) (node (lf 66527500738601) (lf 639588115048153100) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5435957263) (lf 3375485) (lf 7969876249829001691198) (lf 5435957263)) (node (lf 11216124826914795094032) (lf 8412526041208705155118) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14027432137) (lf 124809334915092) (lf 14027432137) (lf 14027432137)) (node (lf 15906676941) (lf 990896381156114446) (lf 15906676941) (lf 15906676941))) (node (node (lf 1269787) (lf 837768495663366196) (lf 1269787) (lf 1269787)) (node (lf 8120639513) (lf 8265105214304626065460) (lf 8120639513) (lf 8120639513)) (node (lf 9076798001593970114710) (lf 138002668584992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 206716307046456) (lf 7674584207470803320854) (lf 206716307046456) (lf 206716307046456))) (node (node (lf 12013854883) (lf 119855693643860) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 8412679180088710447180) (lf 13624713411) (lf 13624713411)) (node (lf 53332287299617) (lf 855787289937690684) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277077) (lf 828753594659684384) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 155659) (lf 3260709) (lf 120958896013344) (lf 155659)) (node (lf 8412526040113757855876) (lf 981902372551442439) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1026932878448541828) (lf 1026938369496236116) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876195) (lf 936853182742134846) (lf 1876195) (lf 1876195))) (node (node (lf 7379454317793767374980) (lf 3277145) (lf 7305766433879904206896) (lf 7379454317793767374980)) (node (lf 97318390243469) (lf 7896044227642150830124) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323589) (lf 1022418279878557708) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052579048063144) (lf 8191102043237306908684) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5570256915) (lf 837764097616855084) (lf 8560289157077627813956) (lf 5570256915)) (node (lf 12148170899) (lf 981880382318870574) (lf 12148170899) (lf 12148170899)) (node (lf 14698602707) (lf 1022431474689376278) (lf 14698602707) (lf 14698602707)) (node (lf 13577312605488510992432) (lf 828743699054985236) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10403094669) (lf 1116991672695062580) (lf 10403094669) (lf 10403094669)) (node (lf 105015911211163) (lf 7896125300132025040954) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008925627905540248) (lf 124809335046180) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3113020) (lf 7231970436092025864214) (lf 3113020) (lf 3113020)))) (node (node (node (lf 1335443) (lf 3309873) (lf 999917870841004064) (lf 1335443)) (node (lf 3825541159) (lf 1026940570734198874) (lf 3825541159) (lf 3825541159)) (node (lf 8486466154191170060422) (lf 1080990361923141716) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041039229092) (lf 1022431477910601798) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1155085) (lf 3408231) (lf 990895284463042616) (lf 1155085)) (node (lf 34637904994319) (lf 1080958476085788716) (lf 34637904994319) (lf 34637904994319)) (node (lf 14966989003) (lf 1022407284896333838) (lf 14966989003) (lf 14966989003)) (node (lf 1958125) (lf 990906276626694156) (lf 1958125) (lf 1958125))) (node (node (lf 10268876947) (lf 1080958476085460999) (lf 10268876947) (lf 10268876947)) (node (lf 103916265447589) (lf 8486511175887282241582) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232775721031) (lf 1022420479841370138) (lf 52232775721031) (lf 52232775721031)) (node (lf 811059) (lf 7674674278363839266836) (lf 811059) (lf 811059))) (node (node (lf 10403111055) (lf 1026922978548154426) (lf 10403111055) (lf 10403111055)) (node (lf 12685107381) (lf 8412679170193105797178) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029675162) (lf 138003474595878) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260675) (lf 990906277297782806) (lf 3260675) (lf 3260675)))) (node (node (node (lf 581639) (lf 3309885) (lf 8560118002699601379364) (lf 581639)) (node (lf 15637815465) (lf 1080987063388209159) (lf 15637815465) (lf 15637815465)) (node (lf 14027399365) (lf 9150621006130030886998) (lf 14027399365) (lf 14027399365)) (node (lf 9076843046387410583718) (lf 124809335472216) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9961448974183116652550) (lf 3359091) (lf 7969849227131725791292) (lf 9961448974183116652550)) (node (lf 7010555477762724118670) (lf 8486529189186280128556) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 999913480043151502) (lf 1022408384810631188) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7584194661) (lf 120955808776206) (lf 7584194661) (lf 7584194661))) (node (node (lf 3825410069) (lf 1008901982968873006) (lf 3825410069) (lf 3825410069)) (node (lf 4228325399) (lf 7896125296833490157620) (lf 4228325399) (lf 4228325399)) (node (lf 119311441649815) (lf 138000520839200) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859763) (lf 7674539171474529533974) (lf 1859763) (lf 1859763))) (node (node (lf 158331889188880) (lf 1008918475643289676) (lf 158331889188880) (lf 158331889188880)) (node (lf 12819308721) (lf 8855473085556978401338) (lf 12819308721) (lf 12819308721)) (node (lf 15101321435) (lf 1022421581366280248) (lf 15101321435) (lf 15101321435)) (node (lf 3260685) (lf 990900780007997466) (lf 3260685) (lf 3260685)))) (node (node (node (lf 79791760605869320014184452) (lf 3457357) (lf 990893084231794726) (lf 79791760605869320014184452)) (node (lf 6862972516324592599178) (lf 6641611587432091074604) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1794251) (lf 9150621011627589025888) (lf 1794251) (lf 1794251)) (node (lf 108807751456828358694338600) (lf 6051198665889813790732) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3288604689) (lf 3473789) (lf 990906279982137406) (lf 3288604689)) (node (lf 11879702697) (lf 837765193840148526) (lf 11879702697) (lf 11879702697)) (node (lf 15101206729) (lf 1044959918052671508) (lf 15101206729) (lf 15101206729)) (node (lf 1957999) (lf 990900779202691086) (lf 1957999) (lf 1957999))) (node (node (lf 1270064576834265106) (lf 963869285229969460) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 12416622745) (lf 8265123228703135580212) (lf 12416622745) (lf 12416622745)) (node (lf 66526963769431) (lf 15235514400) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130777) (lf 7305658333195195957270) (lf 16712130777) (lf 16712130777))) (node (node (lf 55528357404707) (lf 123151745449991) (lf 55528357404707) (lf 55528357404707)) (node (lf 1613893) (lf 8412697194487219961932) (lf 1613893) (lf 1613893)) (node (lf 1585320401054597152) (lf 1022425979681292348) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211543) (lf 828759092217905184) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 548883) (lf 3260711) (lf 972881979022753824) (lf 548883)) (node (lf 88859811084653856798556166) (lf 1026938369496236039) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736542807803314182) (lf 1008926169741606996) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1876069) (lf 1022435875420307518) (lf 1876069) (lf 1876069))) (node (node (lf 1812062219) (lf 3440987) (lf 7674737344151785357360) (lf 1812062219)) (node (lf 130304007577741) (lf 8855274919476792344620) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 1022424876948422668) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150666052578913616040) (lf 990888684440387596) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14161191059) (lf 94567060373548) (lf 999920077514719312) (lf 14161191059)) (node (lf 1482805) (lf 1080959575597416494) (lf 1482805) (lf 1482805)) (node (lf 14698569875) (lf 138003474464790) (lf 14698569875) (lf 14698569875)) (node (lf 16175194289) (lf 1044916484389994516) (lf 16175194289) (lf 16175194289))) (node (node (lf 14832328845) (lf 102263507550266) (lf 14832328845) (lf 14832328845)) (node (lf 9224227824150619963546) (lf 8486421110491804434490) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1117015867454455960) (lf 1022418281623388198) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 25636487262) (lf 990895282181341206) (lf 25636487262) (lf 25636487262)))) (node (node (node (lf 106501) (lf 3408183) (lf 990883188492779556) (lf 106501)) (node (lf 7046766629) (lf 1035947770123173978) (lf 7046766629) (lf 7046766629)) (node (lf 5973286983) (lf 8412697199984778100822) (lf 5973286983) (lf 5973286983)) (node (lf 1892455) (lf 138003474858054) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017446539126980612) (lf 3260777) (lf 7969849224932702535736) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169870) (lf 8412679162496524402732) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027382927) (lf 846754801915494414) (lf 14027382927) (lf 14027382927)) (node (lf 1941675) (lf 1044956069225103372) (lf 1941675) (lf 1941675))) (node (node (lf 1237015) (lf 837765192095219717) (lf 1237015) (lf 1237015)) (node (lf 134702591025301) (lf 8855464071760653877294) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232641372183) (lf 1022431474957811738) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056437) (lf 7010609506107596963860) (lf 2056437) (lf 2056437))) (node (node (lf 14966546575) (lf 1035930175722176519) (lf 14966546575) (lf 14966546575)) (node (lf 1548461) (lf 8265123232001670463546) (lf 1548461) (lf 1548461)) (node (lf 123709890977997) (lf 846773493613166640) (lf 123709890977997) (lf 123709890977997)) (node (lf 3482023) (lf 999920073622405142) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1630343) (lf 3195205) (lf 990895283120865316) (lf 1630343)) (node (lf 3154485291) (lf 1035953267547095140) (lf 3154485291) (lf 3154485291)) (node (lf 15638077641) (lf 8855446081551400173658) (lf 15638077641) (lf 15638077641)) (node (lf 66527500755045) (lf 1130525566756962392) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11745222795) (lf 3252619) (lf 7969930291925018607676) (lf 11745222795)) (node (lf 8781505959783715618958) (lf 9150620983040286703660) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978770662473870) (lf 846758100450377748) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 893029) (lf 7674638246268285353998) (lf 893029) (lf 893029))) (node (node (lf 5973155865) (lf 1035923578652311557) (lf 5973155865) (lf 5973155865)) (node (lf 4228177943) (lf 963869282075836468) (lf 4228177943) (lf 4228177943)) (node (lf 122609976533143) (lf 124807186710560) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114357) (lf 828744798566613014) (lf 16712114357) (lf 16712114357))) (node (node (lf 1297089471455625232) (lf 1035940071326973957) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1548473) (lf 981896874993287244) (lf 1548473) (lf 1548473)) (node (lf 14967070935) (lf 1022431476971077688) (lf 14967070935) (lf 14967070935)) (node (lf 3211535) (lf 8191327230915257237530) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1384583) (lf 3260753) (lf 8191201136722760400934) (lf 1384583)) (node (lf 26941055082509) (lf 8264925065921484406828) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 9150666049822886068324) (lf 1679437) (lf 1679437)) (node (lf 136904835916005) (lf 7674521151578461880332) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11879456911) (lf 3383707) (lf 8191327250706466537534) (lf 11879456911)) (node (lf 11879686313) (lf 8412553062806469427246) (lf 11879686313) (lf 11879686313)) (node (lf 16174948497) (lf 137998775877654) (lf 16174948497) (lf 16174948497)) (node (lf 909415) (lf 999920073085534222) (lf 909415) (lf 909415))) (node (node (lf 1532059) (lf 1008905281637974068) (lf 1532059) (lf 1532059)) (node (lf 16711622825) (lf 9150566944242804670516) (lf 16711622825) (lf 16711622825)) (node (lf 66526963769417) (lf 127558583386144) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712114393) (lf 6789194535126662774806) (lf 16712114393) (lf 16712114393))) (node (node (lf 88255274378863047984037892) (lf 125351037140999) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042054213) (lf 8412724216084984234060) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321433) (lf 972880880249536572) (lf 15101321433) (lf 15101321433)) (node (lf 3162395) (lf 120958090608672) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1335429) (lf 3359023) (lf 891820483057057824) (lf 1335429)) (node (lf 783718705347707014) (lf 1035945571099918422) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13490512067) (lf 1117012562409111636) (lf 13490512067) (lf 13490512067)) (node (lf 13134568224772871192612) (lf 1022425980218163268) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 10403029131) (lf 3375457) (lf 8191291214212866113584) (lf 10403029131)) (node (lf 8707709976289488486564) (lf 8043699245025388494892) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629901) (lf 1022435872064864268) (lf 130306960629901) (lf 130306960629901)) (node (lf 892971) (lf 990895281510252556) (lf 892971) (lf 892971))) (node (node (lf 12013756563) (lf 1008900880973791239) (lf 1044957174105440350) (lf 12013756563)) (node (lf 33538661720085) (lf 8855401021365870575662) (lf 33538661720085) (lf 33538661720085)) (node (lf 46734814781461) (lf 1130531059885998102) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175177905) (lf 990882087907393556) (lf 16175177905) (lf 16175177905))) (node (node (lf 14832607381) (lf 963872583899070522) (lf 14832607381) (lf 14832607381)) (node (lf 33539064504365) (lf 981886979388637242) (lf 33539064504365) (lf 33539064504365)) (node (lf 1558297154224275530) (lf 855775195309785126) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 210014103650366) (lf 990896381692985366) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 1155205) (lf 3309881) (lf 990888686051000356) (lf 1155205)) (node (lf 11342766245) (lf 1117012563415990362) (lf 11342766245) (lf 11342766245)) (node (lf 7047028805) (lf 8412724221582542372950) (lf 7047028805) (lf 7047028805)) (node (lf 13208364209366475784230) (lf 1022435876628267088) (lf 13208364209366475784230) (lf 13208364209366475784230))) (node (node (lf 13758472331) (lf 3391851) (lf 7969930289725995352120) (lf 13758472331)) (node (lf 97318524510351) (lf 8412697176895033917484) (lf 97318524510351) (lf 97318524510351)) (node (lf 14966939847) (lf 1022431474152505358) (lf 14966939847) (lf 14966939847)) (node (lf 1958059) (lf 6936651389728249266190) (lf 1958059) (lf 1958059))) (node (node (lf 14429642899) (lf 918829990555516974) (lf 14429642899) (lf 14429642899)) (node (lf 9002857885867424759956) (lf 7527109350565335220276) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12617996332616565440534) (lf 1022439171539320858) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2056439) (lf 990895282047123476) (lf 2056439) (lf 2056439))) (node (node (lf 14966841495) (lf 1116994971095728186) (lf 14966841495) (lf 14966841495)) (node (lf 516155) (lf 9150566947541339553850) (lf 516155) (lf 516155)) (node (lf 123160135155916) (lf 1022431476434206768) (lf 123160135155916) (lf 123160135155916)) (node (lf 3211529) (lf 846761396367786010) (lf 3211529) (lf 3211529)))) (node (node (node (lf 335879) (lf 3342661) (lf 8560226089090658467876) (lf 335879)) (node (lf 11611234467) (lf 1080989262411497479) (lf 11611234467) (lf 11611234467)) (node (lf 6107537483) (lf 9150612001129799385178) (lf 6107537483) (lf 6107537483)) (node (lf 66527500754985) (lf 127558584336488) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1187857) (lf 3449251) (lf 8191327249606954909756) (lf 1187857)) (node (lf 62125695688745) (lf 810743596075876398) (lf 62125695688745) (lf 62125695688745)) (node (lf 12396644407632368042000) (lf 1022425976996937748) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 892973) (lf 990893082621181966) (lf 892973) (lf 892973))) (node (node (lf 12416393365) (lf 1080959577141149742) (lf 12416393365) (lf 12416393365)) (node (lf 1396149972701069334) (lf 1035926877187506228) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 8191327264458147414166) (lf 124807723647008) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781975) (lf 120956345647126) (lf 16577781975) (lf 16577781975))) (node (node (lf 11208532131) (lf 1117004866700378188) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 1080976068271833164) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 138003474743352) (lf 1843297) (lf 1843297)) (node (lf 3326223) (lf 846766893925957664) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1384581) (lf 3424597) (lf 8191237165519779430438) (lf 1384581)) (node (lf 90673421184014633310388236) (lf 810742496564248620) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12249124497688531386380) (lf 1022398488668962828) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132506789404873) (lf 936825693675978764) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14027202705) (lf 3506559) (lf 7674737355146901635140) (lf 14027202705)) (node (lf 16174686353) (lf 918829987132964910) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609772716176) (lf 1130500273559961622) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1974511) (lf 6936651393026784149524) (lf 1974511) (lf 1974511))) (node (node (lf 12550627467) (lf 1035926877187244037) (lf 12550627467) (lf 12550627467)) (node (lf 34638710399003) (lf 9150593965840568942644) (lf 34638710399003) (lf 34638710399003)) (node (lf 103972048106303450790821912) (lf 1022418281489170468) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16712016057) (lf 990888685111476246) (lf 16712016057) (lf 16712016057))) (node (node (lf 125906229436579) (lf 126450682986503) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681115941660810297348) (lf 8486529206778466173004) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305041) (lf 124809335242812) (lf 15101305041) (lf 15101305041)) (node (lf 3211553) (lf 936849882931986464) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 155655) (lf 3522851) (lf 855787287454646304) (lf 155655)) (node (lf 8412490009117514285188) (lf 136348368306260) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 918844288368394372) (lf 9150666036628746534988) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 843875) (lf 1044959920737026108) (lf 843875) (lf 843875))) (node (node (lf 1384601) (lf 3178841) (lf 990893084902883376) (lf 1384601)) (node (lf 97318390292621) (lf 9150395803058917769260) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849541) (lf 1022407284762116108) (lf 121509793849541) (lf 121509793849541)) (node (lf 136904835899593) (lf 8191093036038052151308) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3422724115) (lf 810742499852582956) (lf 990910678431367236) (lf 3422724115)) (node (lf 483379) (lf 8855355985369596788782) (lf 483379) (lf 483379)) (node (lf 5704933395) (lf 1022421579084578838) (lf 5704933395) (lf 5704933395)) (node (lf 1974385) (lf 8559964871516177481748) (lf 1974385) (lf 1974385))) (node (node (lf 12550627467) (lf 1116991671687872517) (lf 12550627467) (lf 12550627467)) (node (lf 11584834533905444192282) (lf 9150620987438333214772) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 136903762043081) (lf 1022425978070679588) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056379) (lf 990893083158052886) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1204363) (lf 3211569) (lf 1044943972181000224) (lf 1204363)) (node (lf 1384489) (lf 1117010364392734806) (lf 1384489) (lf 1384489)) (node (lf 15503777987) (lf 1035953265466703956) (lf 15503777987) (lf 15503777987)) (node (lf 128108474179749) (lf 1022439174357893188) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11476885643) (lf 3424613) (lf 7010609525898806263864) (lf 11476885643)) (node (lf 1433647) (lf 1008900880974118956) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 1022398488803180558) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811051) (lf 8560172032700990390284) (lf 811051) (lf 811051))) (node (node (lf 10182981044251920580612) (lf 1035922479140667397) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101716973740181) (lf 8855419035764380090414) (lf 101716973740181) (lf 101716973740181)) (node (lf 1531270608053633044) (lf 1130494776270176282) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16174948529) (lf 990888684977258516) (lf 16174948529) (lf 16174948529))) (node (node (lf 120958896783500) (lf 1008908580038639674) (lf 120958896783500) (lf 120958896783500)) (node (lf 12685107381) (lf 1116994970223018042) (lf 12685107381) (lf 12685107381)) (node (lf 122610379350219) (lf 1022435873809694758) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162371) (lf 990900779739562006) (lf 3162371) (lf 3162371)))) (node (node (node (lf 122887) (lf 3506491) (lf 7674674287159932289060) (lf 122887)) (node (lf 12416524453) (lf 1035951066443415559) (lf 12416524453) (lf 12416524453)) (node (lf 14027399367) (lf 8855464093750886432854) (lf 14027399367) (lf 14027399367)) (node (lf 9076870068535266394310) (lf 1130525566220091472) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7527046280383705464964) (lf 3441009) (lf 999920075904106552) (lf 7527046280383705464964)) (node (lf 131403519221903) (lf 8486511174787770613804) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040648847) (lf 124804502126612) (lf 16040648847) (lf 16040648847)) (node (lf 1663147) (lf 990876589946519566) (lf 1663147) (lf 1663147))) (node (node (lf 3825410071) (lf 981880385204600878) (lf 3825410071) (lf 3825410071)) (node (lf 3825623079) (lf 8412553066105004310580) (lf 3825623079) (lf 3825623079)) (node (lf 135804653084887) (lf 124805710135328) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056403) (lf 990906277163565076) (lf 2056403) (lf 2056403))) (node (node (lf 122058542629006) (lf 963882479503720524) (lf 122058542629006) (lf 122058542629006)) (node (lf 1564847) (lf 8486529196882861523002) (lf 1564847) (lf 1564847)) (node (lf 6376087639) (lf 1044959919931719728) (lf 6376087639) (lf 6376087639)) (node (lf 3178765) (lf 7969840201240773361690) (lf 3178765) (lf 3178765)))) (node (node (node (lf 335897) (lf 3293511) (lf 990888686185218086) (lf 335897)) (node (lf 11745452171) (lf 1117019159478976517) (lf 11745452171) (lf 11745452171)) (node (lf 14698520779) (lf 8855464099248444571744) (lf 14698520779) (lf 14698520779)) (node (lf 66528037642313) (lf 6493893502061884063756) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2214731789) (lf 3391869) (lf 990899682912272446) (lf 2214731789)) (node (lf 11216124826914660876304) (lf 8855247898978539700270) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 15101206733) (lf 138003474448404) (lf 15101206733) (lf 15101206733)) (node (lf 15906676909) (lf 7305793436785970806798) (lf 15906676909) (lf 15906676909))) (node (node (lf 50031738707979) (lf 918833288956182580) (lf 50031738707979) (lf 50031738707979)) (node (lf 66524279119913) (lf 8412679166894570913844) (lf 66524279119913) (lf 66524279119913)) (node (lf 1777753) (lf 124809065988128) (lf 1777753) (lf 1777753)) (node (lf 206716306915384) (lf 990882088041611286) (lf 206716306915384) (lf 206716306915384))) (node (node (lf 12013887651) (lf 119855827861588) (lf 12013887651) (lf 12013887651)) (node (lf 14161584323) (lf 8855401037858544992332) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315920) (lf 882808887701962812) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293461) (lf 891803990382395424) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 286731) (lf 3309861) (lf 999902477677985824) (lf 286731)) (node (lf 1368103) (lf 981902375571374166) (lf 1368103) (lf 1368103)) (node (lf 1026932878649892996) (lf 1035945568885194836) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1892579) (lf 1022431477373730878) (lf 1892579) (lf 1892579))) (node (node (lf 1138699) (lf 3293529) (lf 7674701315354766327856) (lf 1138699)) (node (lf 130304007577765) (lf 8043618180232095678508) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724033677) (lf 846753702403866636) (lf 114912724033677) (lf 114912724033677)) (node (lf 8855486620552901755048) (lf 7231916387398939181068) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10134659219) (lf 837764092583575559) (lf 999920076843630662) (lf 10134659219)) (node (lf 12550824099) (lf 1008901980485746734) (lf 12550824099) (lf 12550824099)) (node (lf 14430134467) (lf 1130517865746268182) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488510795824) (lf 846758097832902676) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12684845205) (lf 918836587491065914) (lf 12684845205) (lf 12684845205)) (node (lf 102816351084699) (lf 8043699252721969889338) (lf 102816351084699) (lf 102816351084699)) (node (lf 1117015867454570648) (lf 1022439172210409508) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 25502253116) (lf 7305757412386998288406) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 1597587) (lf 3326257) (lf 122060555403296) (lf 1597587)) (node (lf 7046766631) (lf 1026940570868416602) (lf 7046766631) (lf 7046766631)) (node (lf 1646665) (lf 1117019159478976596) (lf 1646665) (lf 1646665)) (node (lf 8707908163813707907236) (lf 1022435875957178438) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 42334217674763) (lf 3424615) (lf 8191201146618365050936) (lf 42334217674763)) (node (lf 34637770711055) (lf 1116987273641623596) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027415695) (lf 1022408384407977998) (lf 14027415695) (lf 14027415695)) (node (lf 1941731) (lf 8560226075896518934540) (lf 1941731) (lf 1941731))) (node (node (lf 12147925139) (lf 1116987274514333740) (lf 12147925139) (lf 12147925139)) (node (lf 103916265447573) (lf 8855446057362144362542) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232775720983) (lf 1022421579353014298) (lf 52232775720983) (lf 52232775720983)) (node (lf 679987) (lf 990893083023835156) (lf 679987) (lf 679987))) (node (node (lf 12819062935) (lf 1026922976333217799) (lf 12819062935) (lf 12819062935)) (node (lf 12685107373) (lf 8486466146488078221370) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029609626) (lf 1022439172344627238) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293443) (lf 8191291199919214952470) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1171591) (lf 3350935) (lf 7010609514903689986084) (lf 1171591)) (node (lf 15637881001) (lf 1117015861816655968) (lf 15637881001) (lf 15637881001)) (node (lf 14564270277) (lf 9150666042126304673878) (lf 14564270277) (lf 14564270277)) (node (lf 9076870067985174806694) (lf 138003475005528) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1215997189231337478) (lf 3391859) (lf 990896384243122236) (lf 1215997189231337478)) (node (lf 8781505959783715651750) (lf 8855464070661142249516) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071971074081079438) (lf 1022413882368851988) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 925805) (lf 7305649321597894688782) (lf 925805) (lf 925805))) (node (node (lf 5972893717) (lf 1008901983103090734) (lf 5972893717) (lf 5972893717)) (node (lf 3825524759) (lf 8043699249423435006004) (lf 3825524759) (lf 3825524759)) (node (lf 135804250415255) (lf 124806918242336) (lf 135804250415255) (lf 135804250415255)) (node (lf 1728691) (lf 990876590483390486) (lf 1728691) (lf 1728691))) (node (node (lf 1297089471455625232) (lf 1008918473160097799) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1564857) (lf 9150620990736868098106) (lf 1564857) (lf 1564857)) (node (lf 15101321431) (lf 882806688678707256) (lf 15101321431) (lf 15101321431)) (node (lf 3293453) (lf 990906277566218266) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1106053) (lf 3490125) (lf 8560118003799113007142) (lf 1106053)) (node (lf 1417261) (lf 6862972516317008347180) (lf 1417261) (lf 1417261)) (node (lf 1663115) (lf 9150666047623862812768) (lf 1663115) (lf 1663115)) (node (lf 108807751488355205487591464) (lf 7231790286609372577804) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5436088337) (lf 3506557) (lf 8191291221909447508030) (lf 5436088337)) (node (lf 132503030849705) (lf 7896044228741662457902) (lf 132503030849705) (lf 132503030849705)) (node (lf 16174948553) (lf 1130531059751780372) (lf 16174948553) (lf 16174948553)) (node (lf 7584211047) (lf 8560181040999756775438) (lf 7584211047) (lf 7584211047))) (node (node (lf 1270064576834265098) (lf 981883683739484212) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 16711622837) (lf 8412697181293080428596) (lf 16711622837) (lf 16711622837)) (node (lf 66526963769429) (lf 16846127136) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130745) (lf 7674593214670058078230) (lf 16712130745) (lf 16712130745))) (node (node (lf 55528357437477) (lf 123154362794068) (lf 55528357437477) (lf 55528357437477)) (node (lf 55530505150531) (lf 8486484170782192386124) (lf 55530505150531) (lf 55530505150531)) (node (lf 123710025212121) (lf 936852083230507068) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227927) (lf 855780690384781344) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 120959030247456) (lf 77978150488493595035746308)) (node (lf 96218610196643) (lf 1026938371845161046) (lf 96218610196643) (lf 96218610196643)) (node (lf 98531217821732469624815622) (lf 1026940568519524436) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731139018789) (lf 1130522266477199422) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 2885902347) (lf 3473755) (lf 8560181059691454447664) (lf 2885902347)) (node (lf 103915460010125) (lf 9150422824656682041388) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629957) (lf 1022425976460066828) (lf 130306960629957) (lf 130306960629957)) (node (lf 909421) (lf 8191147079233580695564) (lf 909421) (lf 909421))) (node (node (lf 10403111059) (lf 981879285692973100) (lf 1044956073788506192) (lf 10403111059)) (node (lf 33538930286629) (lf 1116988373153251374) (lf 33538930286629) (lf 33538930286629)) (node (lf 981902380672499858) (lf 1022439171270885398) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 132507057856721) (lf 7010501419716539875348) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14832607387) (lf 102263641767994) (lf 14832607387) (lf 14832607387)) (node (lf 9224218816401005428890) (lf 8855355991966666555450) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1794139) (lf 1130504672680280102) (lf 1794139) (lf 1794139)) (node (lf 25636487230) (lf 8191201127926667378710) (lf 25636487230) (lf 25636487230)))) (node (node (node (lf 172037) (lf 3424567) (lf 8560036937906308562980) (lf 172037)) (node (lf 3825606697) (lf 1080983766262743130) (lf 3825606697) (lf 3825606697)) (node (lf 7047028807) (lf 8486484176279750525014) (lf 7047028807) (lf 7047028807)) (node (lf 57731273252903) (lf 1022439174492110918) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9887797121270128132100) (lf 3309929) (lf 990896383974686776) (lf 9887797121270128132100)) (node (lf 91277957943850287122137102) (lf 8855401020266358947884) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16040845521) (lf 1022420479036063758) (lf 16040845521) (lf 16040845521)) (node (lf 1958115) (lf 990873291411587086) (lf 1958115) (lf 1958115))) (node (node (lf 5838659603) (lf 837765197128482862) (lf 5838659603) (lf 5838659603)) (node (lf 134702322458773) (lf 9150611976940543574062) (lf 134702322458773) (lf 134702322458773)) (node (lf 12617996333166656897094) (lf 1130517866014703642) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 2007267) (lf 7231970434992514236436) (lf 2007267) (lf 2007267))) (node (node (lf 14966841499) (lf 1035930177937129530) (lf 14966841499) (lf 14966841499)) (node (lf 12685058221) (lf 8412697184591615311930) (lf 12685058221) (lf 12685058221)) (node (lf 15101305051) (lf 1022420481317765168) (lf 15101305051) (lf 15101305051)) (node (lf 3514795) (lf 1044956069896192022) (lf 3514795) (lf 3514795)))) (node (node (node (lf 57349) (lf 3227973) (lf 7674701308757696561188) (lf 57349)) (node (lf 3959791659) (lf 1035953265466703879) (lf 3959791659) (lf 3959791659)) (node (lf 15638143177) (lf 9150593986731289870426) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642343) (lf 1044959922616074328) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1171595) (lf 3375481) (lf 990906279847919676) (lf 1171595)) (node (lf 8781505959233624260750) (lf 9150666019036560490540) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 1022420479438716948) (lf 1712209) (lf 1712209)) (node (lf 7315693645) (lf 990888684574605326) (lf 7315693645) (lf 7315693645))) (node (node (lf 10268893333) (lf 1035923580733145134) (lf 10268893333) (lf 10268893333)) (node (lf 1396149973103820838) (lf 981883680853753908) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 135804653068439) (lf 138001326243872) (lf 135804653068439) (lf 135804653068439)) (node (lf 16443547829) (lf 846759197344530454) (lf 16443547829) (lf 16443547829))) (node (node (lf 1297089471455625232) (lf 1035940073407561804) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1548465) (lf 1008918473160163404) (lf 1548465) (lf 1548465)) (node (lf 14967070935) (lf 1130517868027969592) (lf 14967070935) (lf 14967070935)) (node (lf 3244303) (lf 999920073890840602) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1646727) (lf 3293521) (lf 7674701309857208188966) (lf 1646727)) (node (lf 33538393350157) (lf 8412499018511429255212) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535388872717) (lf 9150666050922397696102) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108608659657) (lf 990874390789013516) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14026940559) (lf 3408255) (lf 8560262132181328658494) (lf 14026940559)) (node (lf 11879686289) (lf 8486340039101441851438) (lf 11879686289) (lf 11879686289)) (node (lf 123709085556937) (lf 1022407285433204758) (lf 123709085556937) (lf 123709085556937)) (node (lf 7449927727) (lf 1044956069359321102) (lf 7449927727) (lf 7449927727))) (node (node (lf 1794203) (lf 1026919680013271092) (lf 1794203) (lf 1794203)) (node (lf 16711622809) (lf 8412724202890844700724) (lf 16711622809) (lf 16711622809)) (node (lf 103972048137830297584173128) (lf 138004279394336) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16712114361) (lf 6936768487716607623190) (lf 16712114361) (lf 16712114361))) (node (node (lf 88255274414891845003001860) (lf 125353386082388) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042086981) (lf 8486511192379956658252) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321425) (lf 1022435875286089788) (lf 15101321425) (lf 15101321425)) (node (lf 3195163) (lf 999895880608120864) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1597573) (lf 3408175) (lf 120959432949792) (lf 1597573)) (node (lf 8486285992611741450374) (lf 1080981567239487574) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14430052551) (lf 1026943867054456916) (lf 14430052551) (lf 14430052551)) (node (lf 130307766132933) (lf 1022431477776384068) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 11476770955) (lf 3408225) (lf 8560226095687728234544) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 8265060173910305767468) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132676) (lf 124809334849548) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909411) (lf 7674701295563557027852) (lf 909411) (lf 909411))) (node (node (lf 14161240211) (lf 1008900883591462956) (lf 14161240211) (lf 14161240211)) (node (lf 11363464596172608782372) (lf 9150548926545760272430) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 48933972254741) (lf 124804904779802) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057660081) (lf 990883187419037716) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14832607373) (lf 981886979388424197) (lf 14832607373) (lf 14832607373)) (node (lf 4094124085) (lf 1008908577555513402) (lf 4094124085) (lf 4094124085)) (node (lf 1558297154224275482) (lf 1022421580158320678) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 2040049) (lf 8191210135125922136086) (lf 2040049) (lf 2040049)))) (node (node (node (lf 1220741) (lf 3359035) (lf 8191147092427720228900) (lf 1220741)) (node (lf 11879653543) (lf 1026943867054456839) (lf 11879653543) (lf 11879653543)) (node (lf 5973352521) (lf 8486511197877514797142) (lf 5973352521) (lf 5973352521)) (node (lf 131407277777063) (lf 1130522267685158992) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112711552835723) (lf 3457387) (lf 990906279579484216) (lf 112711552835723)) (node (lf 105015240155303) (lf 8486484153190006341676) (lf 105015240155303) (lf 105015240155303)) (node (lf 13624729743) (lf 1022435872199081998) (lf 13624729743) (lf 13624729743)) (node (lf 1859787) (lf 7305586271203111387150) (lf 1859787) (lf 1859787))) (node (node (lf 963853893275631750) (lf 95666437783598) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002839869819446395028) (lf 837768492375031860) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110882003) (lf 1130525562596212762) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023651) (lf 7674701299961603538964) (lf 2023651) (lf 2023651))) (node (node (lf 14966841487) (lf 112155823800325) (lf 14966841487) (lf 14966841487)) (node (lf 4228341807) (lf 8412724206189379584058) (lf 4228341807) (lf 4228341807)) (node (lf 1826911) (lf 1022435874480783408) (lf 1826911) (lf 1826911)) (node (lf 3227913) (lf 120956614082586) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598023) (lf 3162439) (lf 990910676283883556) (lf 598023)) (node (lf 12550774955) (lf 1117018059967332359) (lf 12550774955) (lf 12550774955)) (node (lf 6107521091) (lf 8855473103149164445786) (lf 6107521091) (lf 6107521091)) (node (lf 66528037642341) (lf 138004280344680) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1140973581) (lf 3473785) (lf 999920076172542012) (lf 1140973581)) (node (lf 11215841098488869093392) (lf 7896017207143898185774) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396716465226405969936) (lf 1022431474555158548) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175177957) (lf 7674692289463813898254) (lf 16175177957) (lf 16175177957))) (node (node (lf 14563877013) (lf 1116988374025961518) (lf 14563877013) (lf 14563877013)) (node (lf 1515577) (lf 1080962874132299828) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 138001863180320) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2039929) (lf 999881586956828694) (lf 2039929) (lf 2039929))) (node (node (lf 11476967587) (lf 1117004866834595916) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 1117004865827668044) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 1022439173552586808) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178773) (lf 936838887815544864) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1646725) (lf 3473749) (lf 990906278371524646) (lf 1646725)) (node (lf 90673421238059478307651596) (lf 8043591158634331406380) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124496039062568972) (lf 1022399588180606988) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 136904835915977) (lf 120955674558476) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 936845489248256140) (lf 3539327) (lf 8560181070686570725444) (lf 936845489248256140)) (node (lf 8855234388183685070992) (lf 7896125293534955274286) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1728595) (lf 1022418280549646358) (lf 1728595) (lf 1728595)) (node (lf 16175194287) (lf 7674521155976508391444) (lf 16175194287) (lf 16175194287))) (node (node (lf 14698111115) (lf 1035926879268028468) (lf 14698111115) (lf 14698111115)) (node (lf 34638576115739) (lf 8486529193584326639668) (lf 34638576115739) (lf 34638576115739)) (node (lf 103972048137830297584074776) (lf 846766896543399972) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16711884985) (lf 8191147084731138834454) (lf 16711884985) (lf 16711884985))) (node (node (lf 99517413531813) (lf 131948912214021) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115943860034904068) (lf 8855464088253328293964) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15101272273) (lf 999902478013808700) (lf 15101272273) (lf 15101272273)) (node (lf 3244321) (lf 972878680487821344) (lf 3244321) (lf 3244321)))))))
set_option maxRecDepth 524288 in
private def p36353 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e245a988bd030e1b4c22e8d9d0d5547fe3c3818b0d1947e63c3818b115d44e636d91f491870b6438742b78f0e0f1415b91388ac7230c387455d8ac61d042ae51af8df20f043cb42b7931a2624187831123f605d43a791f916d60c4418783c50b7e1e1c4c68989072a16cc5ba85c316fa47fc0198425233a071c06d8ae9078217fc26587010dfa2e1c5c48213235e0ada8ffc5bf078a035c0e351fd8dfa1b228fcc5bf0f0e171c8fc85b316e947ee237846b006547e62e391f783162dd28fac78923a247ce37a87968c7b181c31e51ef841e084c8f78b86a3e3183c38091ef88561d7432751ed88c647628f5d1d10f1d47a6121823d0c59479e3078613043d22ee35588e511ea22ea8e7c60d0e7644b48be82430c5922663db8898a36f23a444941879312061c0ee823d040a0ebc8db8187068607744c4823d040a473c12f8787131a11bc23580330622060c1cb51e588e6478e2388032a3c311a42328032a3bf1e548afd15f112546ae8e388f8a11b184430980329ef30f141d58394915f14342eb85b2903b23b4159c8cb10d9061e1e288af170e061c12986c704be0994134826b150e0acc188878703060eac1c942b395d20b6c369860f0de246dc107898d131200cc2138f790c8e194438688c30f72207447982b3019213542df87949ef32ba4107898d0eba2dac10e83c1010e08fc84691ab027e14d47bc41878e0e1e1c8db898d13120eac1c8839523be1d0c3a781e5062208fc0c3860f08d6109c1f586c90c8e114430f8694a3bf1e1c1c88395062207943a1860f236e26348ef86470486475410e51df931a26242138187830e00ca8eec70d118b239c47488c4a3b7449c46151d98dd2465a8e9c6f10f2d22be8ec8635131a22bc896878723a6099489c51d9931a18d445791d3225a1e1c10f81e32271474e1e48222915f18d430386f1236e083c4c6823f23a64754574822503c61e5c47c88fb0f661ed445788230c76470c3298a8717061b9c1d7829ca3af079411251d581b609941e482d2a3a708fc8db83b907822ba406d826505a5473e30686e7232d46de8db870507822ba28dbc6ad236e08f411f86bd239e1b7436d8a8716a6031414f51d1a36623ca8e7c6ed239b1e5c8e5c8f323931ee44728788904320848e3c8dd115d471612c82b0a387095416d82b0a36f470c8db42b78c0e1bb435d879711e623e447d87b90f661ed446188af104618f415882b708221a7406484cd09ae1c3a8e1c2a7131a1c0411151c187562d228d5c79d23560ac28dfc2f9053946f606282a2a3770c1c1c051b984b20c1c1c351b78e0a2ba28dac891236723d447251b19196208a8d7c2db07522a1a8d6c2b90f3a46ae41188cb11f546a610e87030441469e0878132a34b20ec31fc8c10f810b0e029863f0586087a1a1c041047a0774104433986721cec1a151a38296041409281d123431f840b7c8e30ff905b60b7800d02d9045607381cc822704540898750a33f0c241c8519d8e861d3c2ad519b8a7e151c3a85199807e057404651878c8a112c8c3502783ba081a810c23f047a0a7280ed01d204e10c4810501d886e10f480e51978f0e097c364519582c2115c8c751938e02464623186c8a30f014c8c3518f80a60904046518d831a064c787518b88ce1b228c4c8e3104d461e11080310859461639084fca3070154225808ca30311543be87210d2520264718808a2f7014c8bd517d847a45f28bfc00f000207cc36c81f6a2fb014c0ee8220a2f7088400e808ca2f3014c11f8222a2ef0044002800100da104c3dd885f91c2217a1bbc37506ee02328bac455011945ce8b9879111ca1ee441f88cd07021a9c39851738d321a74398838111a223744215171831645be1e2915aa28f1e142e59146a2db02042c6516b8a0215a429b51698e0a13528b3c185031200ca8b2c8f5107d458e183838722c344fc3cb4a6594ca179a8afc7b111ed1a3634685b2a2bb1094019515b8f0e455e12f83a90729450e12d913b81b60b4a891c6050db244ea531ca6311ca1ee489151318f0a16e48ab4a63a262298c3c486db180544ce184834094c70314374878d0f120e6c36a8c710c1a450c8998b8504060a8c15286330c5a097c1268405179a298c349513387360e7c5e6878702ea0f1489951438f121b54638878d07361cec3ab8b85073e2f340ba9142a26344c456951598ad2179a8abc1770bb211b42d751558c1a18aa898d1230f7223948925123912223cc8aa91230b86171462f8c4b0f0a05dc8985123a2aa1e643ca83b90df22ce406d912318be05dc0e351238f2a1a8489151558b7e176462f85db189614248a7515381b6071a8a8c7852261453e3ca86a10b3945361b7833c94cb449c44e4a6394ca298c3c6878907420e7c36586d50db62b4c5c28c71180603141b787550c1a080c151833b068618cc12e82610226452e2018032a2931e1428685d5228f11b42d551458f0a14342ea846d0b65450e3c3839704be449456951418dba0e8c3c5513f91ee21064748840a27b0c141c0513b83e2187289cc3ab072144de44888930f721ec447288f7226b1e2434b8794a267097c1ca513188da14342d9512f860e0e12896c30f044144ae281859ca2530f8c22287530815449e47a88f2a24b1b743c451238b3a140c61651218b621d3c1cb511f8b621a36289851500651a2e345808b0d19) (ReplayFast.packedGroup 6 0x47ae37491ea910b1e1c44251d780a6475a161c23f058546a602991a8a3d318348f451a7807e469a8eac70523a922be3c288aea33f1e1c8cf5027847a409a8c3c243230d46061279180843b014c10e421f80a6087a110c053044108960298224885b0154216422380a6088a103c041040d44b6029912c8b5f1e142d745ad8f0a16b21ccc787073116ce3c285b28b571e142d545b18f0a16c20f4c61303d10fae30883ea8c9f183c327413f80a204fa063c03d018d04ce01f81328c5b183431646318c1a18c2326c60f0c99192e307864a8c93183c32446478c1e191a102c04104090836020820c84130104104420b8082082a204c0430811101e0218406881b010c206440b8086102a207c043081d0e463c3839087271e1c1c943958f0e0e521cbc787072d18be306862e8c671834319402580820092315c6df0c55493e371924ea4331e1490c51e780a6479a894c04322511e9e3d3801687d310b430883e90ea149ee3a8812124ed49e62878511006549de3609276a313053c01d9188a4ef1afc055908ca4eb06ac0d2809d018d49ce37a863aa4e3013c02982d0a4df1b640f8827aa4db01542ae526b8c261b04104829ea4d3407c30b8fe0a4cf1bf423184d0a4cb16242ae402580ea009410452618c0e1bdc9305263877e4972930c2130c75497e17c82a4a4bb1be40f6482190420ac292dc6d50f15496617c825f053d20664658818a27b096489e51b3841e0b64158459f8a12171c2cf41ed8f1646cc0f652058b8e1e5241fd205107d462628f9188a4af0c4c3a8525584b20eec1c0524d807e01049265253807e0104928c309075a0d02927c03d00820bac12d829ea49b0dbc925c3b3067149261148db0a46348c4036524780da48c405c52458df61922315c60d0ea61a0431548a9919622a2921c80103a918e637a8638a4832014270523f90ea230440047bf91aa1efc036480590f2073c4278804a47b13848abd15700d946ee03691bb03e548ee45388dd11d548e60ac808c857f0afc10f52378a8a15340e448e9910e1fae47087ea919f23a446787308f831f040365221839e48843f75189a466049c44487e191c61f823e4c7c923120b9a91ac39f152148ce21d8580a463487c3de522f8ffe075a916c82d11361f6a915c103027148a60e6816f82de1f22913c8f9106f237441b48d191ba2344398488b91aa222a912c7fb0fa723843e95223839e222c910c8d50ffd21c6438921f91c61f2261ac04f00aa133a517c5c3186928b65178a2d011946ee40487bc8f831f0409388c10fc918fe036863f1119455e3df88d510e5202e46a880a931703dc046498782c20232479c2fd05f602321c1c25707420e0a461c6ff05a522fe411912a916348642d886c90a2a144c130889384ba00ca442c17522ad21b60cb901690930c4418791e08f5f0ef43cc46ab91ba22122b8c0fd0119141e42888488a0b232c4584187877a46ea057c6cb0d6a1acc3568187169202bc5ba850517121c6c370871d0dc61b7c5a98a871706117412b8605112623b447288cb11ea22fc47986ab0df22ba406d84d105a616fc1dc87988a0b141447988f511ca224a282d1d3030e0ef45a440af8d661ac444980af150e1b8c5c487a50de2230c5b5850d0b9216dc2d541ed91e61e5a057c89311d6237443e88ed119621b445486cb1316261c5b0921f0d421a7c37886f517121b8436f8b5317060fdc23c86190c3a11fc0758441046a07b4057866f116622dc46a889b10e61f0c3d784e100da15c429085050a0e005a90fc8e511ea23cc0c38b49077a1e5a461c8e511ea23cc47688cb1192061c5a486cb0d6a1acc35687950f2e16fc2e283b9077e2df457480db0f4613441698b8909ae230a90ed16511c947de38682d9059d224e36587888f6314242e0859c856b0eac0c09202830f47dc44987b111ee0ad457481870e0a1ed45c482f323a947de8fb82b515d20eac90151f7830e05948fb521b8dea1e5290cc6bf0e9616c290bc46d0d9147de8fb91979142465a90ac7050d91484e27484cea423118c24f512188a202323dcc21305710ad615a87b90bb22dd288fc787223e0e5c890830f062247923dcc2b50f7214242ed8b6a8f73061c1e086f90f3a23dc3d8889311e61ee447288230b391fd647087f4a41f2004906c63f00d9447e3c386c704d209ac88f483991aa20e241ec89b1079482e3228690a41322fc35551e38f0e1d3c187831123c616ca473c7b111cd481e36d91caa40b1ee4472878aa4071e1c13283c30729480613286c8a3ff0c3c18891e10d9147be06d84d0a3931ba48e451eb84be0ebc8e4c0c5054122468e48890a34b23d444851978b423de63508794917b1bf48cb48a191e623dc3dc87b111ca224c45e47b78f6e22826cec06d234a0da245ec5a110471a6c3c447b58de21e5215ac2b502ea1e1c7bc42b582ea0ad23d9c5690a710ad61328ae9030e1be41d583c10f3a23e447d87b30f6a20dc41183c504ca2ba41e086f904a61e1c1c98301038a071c09a80c906b20ad440fc35f05b20f6a2c7d1eb0f29162e2c580890b1d0ade36e878e830f26344c485bf056e1b1c134826b030e2df42e191ff16e9061e15b826515d21be412f8a8704d609a436386c10d7a094c2df898d13120f148ff8b750b8e2dac0ba81c7038a032409e8033078247bc21282b90996207c27884e70f62)) (q (ReplayFast.packedGroup 6 0x102a9cfc091273d4e9690f87d4a6b304949ac8138a7470244066539f81964e7c3ea47f9821605ac09c87ef0ff14e86311840aa73f487c059539d812602c40b587f50f8d4e6e9cc88b711f61e5a9ccc72d272f1e5c89f8380a72b11b42ec85b2a6cf49e49b3855b22bb04f48ae5393848a08228eed1dd0f114e461238206a613170c984538f828a4dd408587d70fde04e2890c04322414e36313840ea717026c063538988c64e1e2dd92c0a70b226c3b253838b8e4afa9c0c5c31631435686e90d50bc6402a9bfc5c50b8e31429bec6970f2d4dee3e188d6a6f348ec30c537781c603847f85375812a032a9b9c0ef01ca3b229b8c037007600e478c536f887e392243bc84d10ed4db63de884d0ce14dae7fa9369a142179484d5367a4f2157a8b1c44522c54d9644d88f8a6c707640f95361851a081a9afcced063a3642517ca2f18794d7636a86dd15694d6e2808522a6b31f843f65357846a48329aac6d726694d4e3e687e4a6a3117423f534da41a4d329a7cb7b18ce07c4564534d911a15f2438c0eb09c621c405a534b8f361a5c3c453498e021d742158646a68f07c430d5345860623429a1c60511a14d061cf913ca67f1dcc32352d987524b6299ec25b05a54cee12d86c8a673039c05c53378daa1b74567533587ee1872999c20306814c2e1d6930aa663457c2d0532fa3f61b22996c829265720e41b452918eae4a42994c78923a21e62993c4e7264b118c965c70125954c8e37293218eae4552959c75325654c7e352859ca63b026c019531b818a080c15253198eb2193a59cc6f916714c161e19304a62f0c0c98653158ad614e2989d137232d4c46101862ca61f46ac930530d8c0e2342985c30907254c264508798a60f09ac1ca530584ca467a981c89b0ecd4c0606286e904b60ba415052ff8d321e2297ec7c311c94bee16c91eaa5f31cac45b52f781de483e90781cca5eb1efc3eb52f38116021c2ca52f1844a41e23d9c5010f6545363aa914ca5df1b1c15052ed8482088a975c21320e14ba634f8794a53b020427e43af875e4a72973c7e10f754b9610186e70c654b8e0408594a5c349fc8da88e2a5bf060488f52dd88ce4b0296dc18125ad4b6612f8390a5af119c2dc85b0a5ab110411d9157a2ae137a969c8e70f114b4636a8788a59f097c8cf52cd83f60a727bcc5031ef149ce2339272a5671d6495952cb8856132a964c569258f4af42f4519f874e467a962c3e7080d4b0e1e19294a5831ba406284a4a57f44dc2ce869b0d421e248e887949ef322fc89b859d11ee3de295ec89f113a239c8939134a29f449c8a752bb91521862441c3f70dae1404290887f10f622a444186190a6e4ae632884110c8d4ace33a864d8c8e1934356870323d24acc10e52b78ca2159c3b152b583020eac88f4881910223ba959c1dd0c594ac61218694a55f090c10e52ada36e1672955c3f92553213c03652a78ec622ac46b44058dca10148aa52a591ce2362951c1610b294a86127868ea53f19543b2529d84be0e5a94dc56f117e23643b3529985a60b541318220a52f08bc3df529584ca0e42949c7bd105a0b928dec6d72379491e92388e2a523080c19d528fa36a1e4245fd1b711ce22fa946c5692517140429052898f521f52943c4e708c6132a942c2f105da0232941c45d0f6149fe36d878891231b6c448927ea50315bc2f3527f8a1211742ce52738b6a16aa935c5b70b55497e122820ca4b3093434742f785ee0bd404652478a4221f444a522b8dba47d2904c56f0ec5473e22e85a0a3871ef441682e6a37b0fdc30c51b98ada1d8a266c6bb0999458e1f1842ca25722642ce48f58ad61d8a471c45d2255238601a924691631e1445848dd8c1a49aa346c7850d19236e36791ca91ab0ef48b148d38c0e49ca466c049245518e6303863891971b8c92f48c98dc6496215fc053057d230602991ce91731bcc8e148b58dd246f2459c3bb237118663028618824b00dc09241f5807207d20fbc03903ed07ce01c81f287f700ec1fd43f980760fe21fec03b07f902d601a80b4816f00d405b40b1806a02c2059c035016502e601a80b88273012409c4129806e04a2066c0470199032e02380ca819f011c067421580960852095c03702550ffe01d83fe824f00dc0934415809a105220bc04d082d104e02684128837013420d4419809a106231dc6070c751f0e47a87c2915723d4455488391ea220a00bc8c1002d21664608858902b230440a480d918220323e6c8c10f99228e46088b49057230441547d991821f6243ac8c110e9219646088648f5723543d5486391aa22ca42bc8d510ad204e46a88128fdf23543f747e391aa1f8a428c8d510c5076e42881da90672144419481b90a2206a440c8a3110121be451886e916f232c90448a79196232244dc8dd11b520c646e883090fb237443e485d91ba229a427c84f10b921e642788b890d3213c43c4855909e21a2426c89b116d212e44d884c905b226c41648179136205a407c89b101d1ea647187a89023238c42a480791c6212a3fbc8e30fed1e9e47087a68f8b2384408473191a61cc23e1c8cd0e61076e40381da80db1f1403647bd8f8601b23ddc7bd00d91eb63dd806c802f1eb400b47ab8f56005a3d4c7a9002d49f61fb86d708fe02b415181eb0c39186e302861a8c3b181430e52458c1e4912933c4e924cd) (q (ReplayFast.packedGroup 6 0x4232a8ecdd52a3717946ec54f7a9ee35f46e5831d19a554660708cbcaa2f0a8c9c982a0aa2b1c246b15513998e053c6b3551190be1052a87c657184d543623b80eb0171542e0ca8d1ea9e70c640a68124a99b183ca7994cd07ee301c602c653180953ce32f865518060fdc6164b818c1a183c5bf8b830cae2e02a78d4f11c5610e47245249a9e649246c85509863a4d8aa83c7230d1554160a9814b19c5540e360860f0c2640868108220aa03010401e82a2a9ff48343b0883b06d153f607394fb812602c29c9c60d0c264e4aa7cc15f0b294f76306860f189e4f7462454c5a98a2e1aa7bd4f719ae0c5c66554f786320c6c6c054f59be217946fb54f3846a08bc6bc54f1888210f470f51bb83b246eaa77c47711c153b607380ef193153ae3df87bb0f964ece3f093b2a9d3126420654e79896312432b8c46a96352c460954e58d6e1afc26554e38662523aa70ce490bca395aa6fc04b008e32baa4dc70929355376a6e8dc7045636c2a6ec239045e364a523c04b148e36c2a4ec4492939536ea6c8d671ae2177c6b154d9a9b238f42f08e44a9b317942f18e52a9af338c2f28cdea9ab05842248594a5431c9495054d3820a4622a68ce41299f1c246e04c4b8c1a183c6228c4d0cbe312aa66c60d0c1e30c4a65cc2b0ca630baa64cbdf17b619545ec54c7827223a42bc54c58ca62e22a61c655170953063e980cca97f039c04980b1297b05bc0e7548f8c1a184ca4754bb9baa374423b8c8ca973185c6ae54b7828a04e2a5ac04d0092342aa59c0ed238552c6306860f181e195460654af8e7e1d2c2b084b10abd52b606984d0a95735b4a54ce410bca3932a53c6a90b455296306861304920822a51cd5d0a3e359aa50c60d0c22102a46ec079010603ec07e88dca93f21343de549d8c1e18442a2842ca9370aac1705499a43e02c2a4bc48b089a1022a4ac34f19e5522601f9488a9273644676831b1bc50ffe036884f07fd524622680fb091e13f29f3c60d0c1e01dc03a868e949b35f430b8dd0948f18343078a3f148e194c526418981f64f9a0c2c189030a4232a47c247041152366a78d430636331aa45ce371ca614c468b54898222027484653118eae4c42a43c5c70b862eaaa42cba90b8a2ed2905c44b241518fe31f8578a9071ab435a82d2a9032194446547f83ca0c4aa3ec34328d251ee3739154a8f3056c2a6813ea8ef056c2a684490b21482e121920a94bf1d8430b8a5ea8eb0f8c205547388da1342a38c5530ab21d42a37c1d50ffa1f84092546d84820882a35c10f02ae04fa8d3c157234d51a60ee8204a8cf08241a182490c910e46187826907214abe32792af0c8d5196319824922a9518e37284030c654cfe3ac933f0ea1518637084f90802128aa2fc72707b5447e0c085b9223d5176028804f0395515e0c591e328ad516ea2a8396a8b3119c2da85aea8af062ca2a8398a3c71d3c8f154558d8e09a4135868ca8a7118c27492caa823504446b545188ce16aaa27c247041951360168208a897235c3b354498a124afaa23d1b50b4551163c492a50ec522ae45588e4a88723b4453870aa3c716cc23991e2a88310ac3ae855aa87f1efc91751f9a3f2062c3638398a87b197c3b1543b83160e4a8c9c60f232550e6893921aa86f062c9ca54358f2e1a8c1c054339062226c46883210a361d9aa18c75d0c8d50be9b28796a85b0924106542b88a2103aa14c3030f85509e37886d109b21c2aa12c2570701508e32882d90e1950862739210a83f080c373829ca70b4e1447c52bb8cbe186246fd2bb11bd507637885c311b61e52a0dc30d025e0cf2a0cc6e5093e129c8aa80fb0d121a1c046541782620bdaa0ac2a5054207ec1308032a8271d043c15411a24e1e52a07c39f0f15503628692d6a6231b9c9884c6b94c631aa3bcc4fd023703dc26a41198232046c3bc53c5a78a101a3bcc7790ee21d42a05c0e10399502618d81f2a80f04fc99dc11b02321d423eec4630e0a4cea254c8550fb9128635686bb0945127625486b30941122624e84890d912016077880509b950161878269072d500e41e87e6a80318dc10a53ff8dce18b29fec0ef10e613728c8c40b080e1b948c853fb806a03ac3d646418c3e1234204454b8c82152c21653f98d6a1b1c25253f788aa13f438b87110d914fd61988132a7b71e0422b86910c661e049ed86df0d214fce3ab86329f5321543f944d382460c6c28f833f16b5133626684d2905b01340248fa885c31ef441682e0a7e30ef449c53ef87f2213c3e853ed810e164a9f5c0fd09f94fa60408592a7cf124c27e53e58b724b729f1c6ad0d7612929f0d3e10ade15b455153e1955e15a455c533b8dd24cea9efc84f0fd14f763298c4ca73b04149ce53db8f021a4a8eec6cf23b94f6621b87bea7af1acc363829ca7ab121424a86c8a7a708cc01c8049028e48329e8c46309494f3e2ff84fca71703cc9c553cd8c4e102a08ec11d0ea14f2e0818126a793078410453c78bf21632312c62504114f16273858ca78708f410e53c18f0216523e7c06900ca01ac0f9880f0fce1f3c9d9c125001a02c2007c06900ca003c00993b2a77f17fc2ca53bd8a5616329ddc80f0f9d4ee640593b78f9602c29dac42f0ef616529d9c0b126a6049a9d8c48b080d4ebe0828126a75b0f8c20353ab8fc2049a9d4c80f0fcd4e9e1f191630cea) (ReplayFast.packedGroup 6 0x3bf63a9862c9d7b176c2ae4e718dfa1ca435984d09a0b1c1426748578c4e08223eac23b0f9f05543df47118dc61ca2243c03b10ae1efc00583f882df1af436384d4823b05bc08a40a5823a39c40348f57022a1fec3e980a51f1a10c47c784391f22019425a8ebd0122032a007c00f0f9d047e18d812a823b047c08e8f4a87e3487cad2411f814a3e341f8811f1dfa10ec7c9843d1f3210bc3bd94f887e317740328f5700d2073c1f887fa823f02947c6843b1f2610e47c88487023e17e47ca4487820a02947c684391f2201a403280fb01ee3d5c7388ebd2b1255a208fc11f0fbe0fc63e980a51f1a10c47c784391f22019425a8487012a3af208fc0a51f1a10c47c7843d1f3210e47c8842f1a0a340c7ca811f1ec60fc4738818909261c4438b809f09564ebc06343f1814a3e34082806908623e3c21c8f9100ca024c1f887d5090d047e0528f8d08763e4c034811f2a7605847c0411f814a3e3421d8f93087a3e64034842f2a764f047c040a59eae01a408f80a5022a39c2052c0a51f1e10cc7c880fb091e02947c784331f2210d47c984bf014a3e3c21b8f9908661c847c8411f814a3e3c21b8f9908663e44032806b085e2004415939f023e39c42479491080e1c1c392802b1eee152c13782e6823f3dac9cf87fd243e047c7a580a51f1e10dc7cc84331f220194217809329fa02cc23a84fd271a1c947b182751eed3dae3fe921f0ff61f4c08f8f4b014a3e3c2198f9100ca03f407d80f71eee39c475e94fd1ed654a208fc0a51f1e10cc7c884351f2617fc08f53a18d5a1af414e539f814a3e3c2198f91086a17fc7c94803901e200a3b8c2e70c4720ac400411f814a3e3c21b8f9908663e4421a8f93085e047c31382490ee1047e0528f8f086e3e642198f91086a3e4c217811f0c463e528bac75b0ac9188e8c2877b25c5047e0528f8f086e3e642198f91086a3e4c217811f0c46021c3b8c7210ef61a52311c0a51f1e10dc7cc8435276a3e4a08fc0a51f1e10cc7c8848b091e10dc7cc84351f2610bc31187710e9e047c0d5815f026616543c0833a8ee302947c784371f3210cc7c8848b091e10d47c9842f273e1dc48ba8594a73f02947c784331f22122c24784351f2610bc9cf80a51f1e10cc7c8848f1ce211d403284b92b954e7e2b2858d22eb057c0d5454b81f656b224bc48f2af1121e25a80cb1d7902a61269174814f02a405386c8814b02949d88f94823b06547ca40a5aaf210bc1f180a52aae3e52052c47507c610bc7c8843f1f2611047cc93a1008639c4adf8487092e02949d385fb0b15029621f8f93085e11047cc854b00d201946828d030a8215143a88f971eae178c9cf8ebd014a04747a594bd2ae9029602a84c70d92079c0528032ab7f0f8c2178d051a064f8cadf55cd861600caae5d39f1d793dae15382ab1ed609d47b193c383ba4f0a9d8c3e32761572637e84630dc21b22ae3c6db08ba11e2ae2c30b061a47eaae1c17d02f24232462c8c50e1d56feadf8406a7d3038491742d5810a4fa2166c2d50d7a0b32ae0c8ff0f3556fe9fc9190ab7b23b4454861cab771b3ca0755b984b223529e5c143279556de90695b5911a15faad9c4072af20f9426555b1a43e55d2ad7c6df0c5956b624780c6ab57123c203549fa93e19b2ad4d54d0859047608f811cab4b0244ad255a78aca1d6c2ca55a581be02caad1c6e50c590a2614486c8ab430f7cab9559f807610e4906552baa561fc2aced4bd0165566e224808cab3300d4077955b828a556aacbc4752ae95656026943eab272154036559188ea02ca97ad2f526e9563e3ba876d267556360499576ab17024c07592312aed0a9618d836885370a6c35a82a4ab1302441f8c065243e1f8405983f1024d561e7d48416a7571fc4444c865082515f62be93ab111156163138690ab071914110558187be104aabfc451081555f6225842ca8f70814a3d8208aaf705843c084570b2155aeab58124aaf30f8c2228406aaef03ac23b80b2aaeb024c059552d829654b2ab9c433082548860a29221027155c6127808caadf037c9cf556d8122037c065556b8fc255a63fe81ccaacf1ff40eb552d820654b2ab2c53508254f6602693d8aac70784189556180320084046555f886613729d9d21f27655576a01812aaab70124907555987ca1022456c8cf115a18f2aabc499080d55563ad87590859554e02683df2555461622a85fd23090c961928208aaa3093c348433582660c9c19a8750aa9f458caa6c7010c914fde247938ca75f0a249fb40a182964eba04fc09f01421b22aa5c45302b615242c655498c4e10229e6c4512799551e15780cca8d308f4a3455458ffe0732aa1c0830116031c01584068f8300dc3e0554187be18dc20a449189221c6c25f40b5812211dc05a53cf895e12ec36444bf88a64f3a163c4bf098e1b2215ec2bd058e1b22a9fc531027154f607d84850142031a05bc0b727764d8aa9dc10506360492a9cc275016954de0188427043d54d6018802d08160224099516d810a45b2a99c22903b207daa98c24f048e18b2a97c0ed287d54b60e791a1024d45d607e9174aa5700ec21d920ca76311349d85529812a0332a93cc990bca3272a92ce150bca383aa91ce570bc23982a8bc0a321194e3e070938e9b9b34e42f28d349b3f1b04a8b4d079b9a367c1a78d06aa43014408b951f82e6)))) (q (q (ReplayFast.packedGroup 6 0x178c857569b8ca24d22b4cc29b03360ce2b1ac5012c6940463b09010ad2f140498a569591d65a4e43e8520ad2323ac44d9612a70f119c9c3568f838e469cb46d38b03415a2e2b588f191ea59cc29048338f1a20cc478568982ea4c2ab43c6bf0ea10c36185830cad0b05dcb29c5b72ca558862e99620ad0722c43a856818a024c32396c6a70e5a0e02b3fc46d0b5d59f626b8600acf7086ca115679888250faa09c739282559de22087beaceb1c1426856738ca20fb48aa567188821372b10c4e72c4159be3ac8646ac9b0fdcb26566d8e761d0c3c1566b86fe234240ac81510014aee3b18519257559a602980550c9d589637796249007200c0fb566791d61e32b32c303286522e610988b88c771bbc32b863aacc722a4b1f48bd875a22f2b30c9a116864ed45db5225a44a073aacec09301ce5672b2fc105024951be082814b28dd59768d081ceacb700dc01d8526acb3195c3b2565795de59569a48af689ef17dc27b95f50815594e23685cb0b5d495e017803124ad594613382630065593e23691eeac9b149c9a88123015a0682b25c1230a451a0e3ab8682ac93030c07f564781a203fab22c0c527f24722a98c50d0ea14cce1db875725ca4c441019333252254c4228829b01824662b21c03108065802b20c1650709485e3829216ac7f0fdc95d46958112021c34a563d8a4e02b409181a8a8b317340bb9458ac7707140e391a72716068ab02c6072c0958e62dd95faac6f194498855ef861657bab1ac56b0a4558ce0888132ab6f053cadb55ef84ba57bab18c041007a0a6a203d3f3080e18b2b17c3e7080d58b69729311080f114420353338eae4ccab15c29b031a0ce28c5c6e1231558a63ae9244ac4f03e406356258cae1c328a5c7572295588e281845d0b45588623191eeac3f113c205561d8cea586e3ac8648ac3306ac07c9274a2971b948aa914b0c59585e0fe803287cb0f9420356158ea619d4959862d0c6211141f186e5080d584e2b58766a93f1104a4f561182be04cab07c055085200ca10fc241043d58368618f2f0a3e42e2b05c5030b455826028804f03915196a32869322a9581e0ba8392ac0b140c46756038ba6454a8a5c1fd229558063199465040947be38291eeabff09941e48398a55b481428485c7255a23da8d9c6fb0e5246cc92252cd84ba4b32a11c703059e508c32455fd81a61332a2dc18b28b557ee06281a6a3cb1a8c3cb461b8daa186a186c74f061a47942d955f98b9a57de2db95f522ce16b42d7851508e600caafac51308e216aaaf9c467018a1ba425355f188ce4762af7c1fb03d157b60ba95eb86120ebaaf4c47108e6459c019812f0349579e19c93d7053606342d855e58dc6097c14e55d7a70a474a410c2131042575aaf1c65524c1578636a839f060a496ca40c1ed11ca1a8ca40538984b61b8c36452df89ce4e2245ec5b725bd225e371846d1179211637c8259077e22dc4228897070e1cbc2d155df8b9a57760bb85b2abb70e8c12a82db228249bc40dc81b11e15766a07921d2681575e3299260a84b0c141ce9424abab0ba417c8b14aa1f197ca8755d386c61d92456c607115950663a99418a6cf176c9b355d18d9e4732ac4c6cf03d94fde22993f6aaa7052cac4457d829e15f2a81c4312aa502de11480b6866b057419a533f8c1e4cfaa43c6af2a054f1622393c487d301541f453b5876e4ed23eac4430fa948860859220a90b521ca42540b82a2502a9edc24f27b54e6634f9398a48f140c92351a3806e468aac2c3072b093e3621a8f8c823f053408f553b829a54eaae7c0e526e954e60749538ab9b03940655541887a5502a9fc1492a7d02d607280b4aa1308a4a8455cb8296049aa00c22f280150261199408a74f11449d341db8c16076a2bdc15b0af53e461248f9090af092442b464188aa1902312c2490c490c961238324aa9717ccaa5554988a25522ac1c2432b054d8e1149362a8c31194a3048dd8d5e237295dc6cd2575367e3578d9ea7eb05749fa55bf81be4e8a9b0c24526c14dde0729376a6e703c49b953378d9e4cda980c3b5260123360a188cc857f08fc15f54c181c60b94a608824a8eb1114a3a55ad889e5282972c75725c9409e0209026ab471c1406d82d6a2c30ef48b08186ab0b095c1de838091630c34ae64893818a183423388b1094e1b240bd817f0806224aab4c1651161555e28388f10f1952068b283808d071a0c20253b58eae080c45a946304c20974019830d025e0d029cfc4670b7216ba98dd5790c8d47fe9cf86cf18460be436d8bd70daa307c8ff86cb276a2e7c98d8307275e0ee41df8b0f0dfe096c167531b87360e7c98d8b58a76b1b3c61182f90db647ac5eb515fa2be1e729d7c6970d3a4e5a8ffc6cf184647fc9da879f184947fe36589ef13d60f041de8b0f173e4ebc3c382650e9a1b3c36d8c2317ae1bfc8ff53c182ea480a9dac6970f2e083c47d88f90a0a20dc9da8b5906060d8c1ab53b5841e1a5c36786d50dba308c60f8aa726221944339863b18414ebe1dc83bd173e4b649cfc6dd154d4e3622b8594a643498461049878496261a7ccc245040915ee2a7813e8aef101cad1840a80d315dc034857a9f231144ac24f8f8a5a177c7c694810af13e3629684129eef022c042828d26c200a40634f6b809205243df4f63840a4c841034f57845e185c7a5c1d903e9) (ReplayFast.packedGroup 6 0xc1c2d585b10b7e05940bf50e58ebe162c5b28b7916ee43942b58655285643daba6c83706ad384e2818501186530f63af858b0c0a384c2b58c3cae9723e43ce50e58ebe162c5b28b5116ee15ac1fb90e4ae93195c8e3889b0c760d2c3b257458a021ed447c86ab11365afab8ac5db01b65c5245dc15b271905ee0bd83bd11755d0e1d9833ca63f23ac47288d1234a4c7ab5fc56b03a7584c1a6853883a3074403081d2acf705948a9539582ee4e52b1ec6cf0f114d1647688eb0a0a226c9a24c3f885630fa45dc17b117658f4b6148bb82f60f04579967b176a5afc28185bf0f26036cb8a8bc10c0e22ec5e186cf0cae1e24475889b261a5cde1a2876491771c14179926705a62e44129845d0db622ec93f57158e0a4d24215916902de133423182d308aa0bcc9f5567b82f658f61e0971d15e54d16b2c834b0c754bc6b0792d384c659ea61fc75d0bae14342b2855b0c8e208e09d938c868f4b4c46c417b8ebe5c542c5817b175615ac70a8e130a0258f43c287a508da1bf461f8a910dc64e243648af304ba1be43cb88f911365cdc9a2961310460d1c9784c3f8ebe05ecb8a858b175615ac70985010dba5cbc61f882382f61d7cb8a8bab0f4a15acb1e8b45226214045c8927f104623ac36f86730eae21f48aa83ed25155cee1d181ecae2b247cb1e4c3fa3ea2f025fbc6f12ba12fd607191c282f71d7cb1e87a5060e1e14b9c817b0c1e247c2c58bf50dc62fdc93f88eb11ca449cb9b87970df25bc458d4bf78ebe162c5fb85b917c614042b58e132e612fde3af858b21e65a9c2b58be297eb1d7c2c58ab32e762fda48fc177228905ee0bd973f123e2fd461f491fae7205ecb9f8bf72272247a5fbcab317eb1404b98417b82f645242dc8bf724fe239489391650f2e1a8cb8a417bae7214340bd82f9076a45242dc913923e647d447d93af0daa14141cf8bf516a2507c988825b0ca24984581417b958e44e40bd491f923e2f8c8f985012e85247e17c83b52e8a247aba3cac702f65d168f984ff2e874c3447c491fa8a24b5c8e485bf02ca094c0bfc3870a0e23fc3d7417b8f0a247c48d8ac7153e1bd48f992d711ee05940bf817b10822354459908d04a629d437f918aae83096ca0f573f8ebe162c3038e130ad630faa53d4a7070d58f63af87a5134e5ad4b1e573d834e059446a56cbad961ebab5ac5030d335cc434c869f239958f64d38bb52e722aec1da927d16da0d8c1cf95571bca599293ec6e305f20ed4b1e878911da239445482b3224e1e5c35086f916424c0412d8beb283e49f4628563d945228ac36d86d52d6a2faa4d3c30706065afc5da96c3168a16fc1d989a723ea1e245e0945326922e442de86732c7a2efa4d3c9a713521b6c36a86dd17222efc9da8a90ae7715ac70952bb8cbe4aeab9cc25707425bf490e8380ae6f14042b58e1311a15cd63518386ae67062c2eb91e323f15cc646788d111ee23ac9be572fa28250a4472572d8f2a5b2e47c96cb11ed5a2e280968aae570c141915673913621f429496730ec55ca68d381c491e31f0c43d88d711e1441e1fb91068a4b15ac280887d11365ca42925397877e1be412c9396ae5359cc47a572791a222542ce57258cbe181447d88f91152226c95d88d0ae47036c38291ef0d8e0b4ab90c5db03895c7e8b288a4aca31bfc3c286e12ca10e0e1d08383056d5c760bb971b8bb2454ab8cc2f305995c5e1d592c2ae2b5b841c357138b72452200bc1d7002e2002b88c6bd054151462dc9450a6fb4df43c4548197562d94b88839f060a1b6ca40927eae232eac5b28be3073e0c140bb92d709fe45ca2d7c1770b5d5c3e32a88d2ae1b4d2495b9440ae17224c17c97098d7a472231ec6f50c79581e1d59606ae0f0e8436e9262ae0b0efcb6052b991d614de2b585010d56226c29b92b911e95c0e8d381a0ae03195cb2c881f0e195bfe2dc95f2adfb0e8415b513d873e44f2b7dc23f05fd5be699b8788adef1cdc306902706755bd64ba8b5123c61b6cb7343af83020ebab78c25b242d5a4658d927f2de25a42b79d42b081e113439456f1965649fc36d933511d516be23685d90b5d0e0e90e8382addf2a7cb76c6db2651101eb0b8406add70ca43a856e98b56065c2d956e78b7e4ca2b72c18122895b8e020803f06815b860b29144a66b0d7c1fb885d10fa4cd48de81eb0ec20ce40918528adbf18145fa56dd88561d7438092aeadb72db493f96d9acca23aab6bd1a52dab0594b1151dfa3be238ab69c67326914c6e339931b22a95b4606d82ccad9f2c842319200ad9b062caff56cb91a246dc98f56c98dfa13a439456c78b8e3de2b62c7d3019d5b0ea4296bead831be43cb55898de25622b02c0db0391555e42188f928694e668f9960511ed1a9e3539398a27b555c89e52018dfe4802b5fcf7917694e2637f9388ad7b113c2ca56bb8dc2010c01e96acad73060498556b7875a447ab5ad3b518a15ace3398728ad630edcb54565188ce16e496b92190a261454b2886c8ad5f1b8427493d0ac7b23948d288eb10fa23b415985032c460fdc0b2963d26a15ab627496ab88c6128ab54c2eb04b64722b53c4e908c64b02b4ac0ad0535208e5c88bbf10460fdcb4a4823a5a22efa2d1c503236e239c41185a2ad4b583c95756a39d6255bc77956a1889e103ab4fc4d70999585e02180410c65101eb0b8406ad3b)) (q (ReplayFast.packedGroup 6 0x287c3539467877a2fda353c3bd060e1a9ca338b68943f05ec95b9399143d54061ec829c943f0ef40bd8bf7060e0ef43d18a1f28cf140434c4a1f8b6e0c1c1de9739143e288455b94672bea57dcaf781fb04ba083c45a8be72c5a1b6c93f8c4711d64cd4ba65467860e0ef4b9c8ab70b6e16fc2fb87af25ba23dc5f3942991ce49fa993c6f92b7149c635986c72a021aec17493d724e207ecaf452d38b9e4c9a95bd42902f61e8c95b92d328ce1b3c7bc8bf70f12171c1dc83c111ca2bbc8d296212c065b545c654678de22ea436785010ad62fdc1dc83c12e8a2bc42df962101b6580c5c781c924fe04d408b813f11da23ac0ac88a70d560f6c29d82d908225a7c38752d397765b1c5d852b7a85205eca3383c1077214ac3d195e70de21b3c95b878911d62394ba491a525a6207c328965726924bc65ca962302ca580a969c52b103e1944b109656a56f1e8c1dc83c12bce1bc495b8af0903f1b3c3c488eb11361d9440f91dca56f17444d089a50d9e0ee4b1d92f1171e49fc47688eb114e226cba48bb90eba4b4c06a960f24f249f495b855a81ab05cc06a81c6a5e30ee42e8963b13421b3c2dd862d0f1223b447588a711365d24aab8bb90ca21d74978927cac7705c409e81c4abcf2eec57c96212c062e5caf2c1651091519ea14817b0f462fdca33462d817a05cc0d344038dca1d5c8aa84030c5a07f48a59279116204bc0b8813d0241555e3b1870b0ace59f2234c0bd08d2129298dc6e523c24c6c019546797763de42df9467172e117493f88e5234a449cb0591af02ca2be4a40c3c72c05519e23192df09ce2a5496586dd23ea2f320c0c1812ca550c637797008c73195c31c5429ad0a05ea9cfc3f5287d4e662db9148a637100c24f53158dbe101e3ab8406a577226c30292baa5fb4ebc0f6418791ca1a8c8b28186a5774aec468427d84aa0b6c13e527d8e0650c21a4d1d125a105ee1a483c502f5319636e91ca8047008c6325227817a452a709c39f15c523c641f83808693489c1a488f1060e384c0bd83b90d31489e47883492d8546d61019698934f04cc043820891e31d7c3d288f1069205ec1dc89a7078e46d4b5a8b2124fa44f45b651b582f60ee49138bb508c613a49cc85db25962f02478c17b077246d447883072e722fdc56451b582f60ee41a489a7078e4bf4b9c8abb0a064e6444191b52da62b1297ec17b0772489c5da93990bb6514c8da43498ebe0d243d252ebad32579a967c6cf0f12220c47688eb1152226c95d4893ae12224a94ac3b917ed23c65fb8bc2869305ec1e5817b077223c41e381770692149448f94810a02489c1839173073e555c5f18ae2a44f2e4457991eba4fe2f8e8e891ae9607097442b4a9f90620c7a353c39f0d4d23c60bd83c702ee0d243718525123e2a7c0bd83b9235e1e5c5798b0316365a4434f83070a021d5c4784a9f91f223dc44d88e724fe2f8c5c8850111ea0c1c32888d126225b7a292c5b92bf50d260bd83b906922a7c93f88e5224e46bc57990e514e90d260bd83b902ee11d423385b90dc24b5c9cf88af034a1ce427f87410b7e048c3cc88f911ee239c1a483072dfa5d1c55986fb0a6d0d2644d86ab1756584c2929315177e0d249a151b5978243945634a9f97222a7c872c3072e713196039813298a7092c8cc4c5181020bfa619c2f923d5100627c8401093d220e30292fd25a1212693f91b52c4505ee4248c330b2e220c2de817b1ef205d42df915b2c75220e3af87a50dc22124b5d8c51186605ec1d5839111063de4b0381750b7e1cec188915b072a590c135945d0065220e1d583910a06165c7bc85c72c0e0c043a1831102ea0e5435e826b110618143038a2f2d4a3192441d73111a20f04475888298a305ec61ec3ab278130ceb44817a97d710941f54b5180a2013c0e048c1808600f42534883a5a22caa424c75f0f4a05ec3c388491106183436f88c118665a245b683632c26236446b88e7224e49fc8d796cf17d523063af87a50dbe05ec1d596b903020e541c992030d7a1b1c39d87430e9e16cc96d85bf26361cecb0b830102f6456c4608363187a0f048d7973f16a130f658d8b2d0a02181c47848c195c60f04b7a488382f6220c6288c331c261814b448b6d06c650a446b9612910705ec1d596b90302456c1ca839324061af436387430e9e16cc96d85bf110623041b18c3d16562c6c53a86050a025cba460d0e507822b8a441c8c106c6220c61ec3c1235e30f45a8d6ef11f20e8cb32488396562c6c4418b0291832d945bb8b51110715ac441484982f60eac3af87a528ce1b7caf2884917d649fc4729127235e2c8413292c305e61bfc167873b0e864c6c46048498dbe18341d596d318a621245b69305259e2c8455d9201878248aa424cc53145228ac3c3836306064a54424920116420f0410991f3244e0d5a94acc5307224b6494a8abb164208941d183c125d55796b72817aaaaf49fc5a8546782f61d7c3d2960702f60c24b728c5116da519c30283630dc21b8c5f58abb07465b6aa33c17b061231445b6836328ce1b546298347253d519e628860502f60c245b6874307560e4437d94672aae2facb6d83a315760be4af255578e861becb3483110e9e1d343c392db1452212490086c9255e09acb0748f18ad623c2a15c2e92e811a9e1b183bd060e555c3539664a1cf55e4873417f877a) (q (ReplayFast.packedGroup 6 0x4df22d6c307077a0e1c34c9467030e0e7c2cd85dd2cca16f498080c50b5a1be412c91af264e23ec47c88fd236220dc44d87b712662dcc5ab82f9119615bc28091c927861d8c35e865116e21c4410984d705720d749c785ec926746bc47d85050a26519c0c3839f0b365994b4c8b5f05f2472435e89330ca219cc9308b5c9267061c1cf8a1f16bd16b656e969915c10e1e2899467030e0e7c2cd9665077a0c1c49986db0b3249fc89c86992652239427f85bf224e45943cb91af0d460e1c0b285ad242e298c988942b0ce62c92499c51328ce5994580893315ce4b94a15962d07ce11c40bf825304b2507c17c8b0695cf24cc5808187073e0ef41838b4b0d3214048a48b4c92672c042899467030e0e7c2cd85dd2cca1d7c06289330406232c3d2493392664c9c0b28524926757cc02193010f0a1b9c57389332e152c062899467030e0e7c2cd966517de47945ea8b4f0ade4c44a15865116021d8a8f2c6e7018a47943ab82032c2e232c51c93b497df144ca338187073e166cb3283bd2612170cb4c81650f5e23ec28295fb16962f74988942b0ce6194457e926117b52d9e07682e713ef188c0e64513a8ce166cb3283bd060e2d9c28986d50b6227dc93f91390d324ca447284ff0b7e171489391650f2e1a8c1c3816516de46bc53182f90dc64b3499e8b192dba2c925f2c89b266927de1de859b0a261b542d89467060e27dc34c92d1265247d427f88e50b7e171489391650f2e1a8c1c3816517de2dbc5f24befa35e16e49808b2514c6514c58c49f78a261b54a33859b077a0c1c4fb8be517de16fc3c4869911ca13fc89391650b5a4b763cb81652e692fbe1de85130daa4ca25f2c6d50b622f5434c92d123ea15bc28088eb17de2f8444d969b0ec527de36a83bd13ee4b74af9844d08165b9cafa49f7a6020ef436a89f717b3472c8d749f78b625a9c5934513877a0c1c4fb85130db649fc994869911ca16fc27f912722ca1e5c8d786a3070e05945b7933d1645144e4fb94670b361774b3283bd060e144c34c94c70b7a2f64280891f17c9531e2dc9301182e316c591856f05f246bc8e488f90d7a226c3b18651143f13a4388451393ee519cb3283bd060e144c34c8501143e2fb48a48be4943f0c1c1de869909fe031450f93290d3a1a5cb9e4a1f8b7e5144b538c5a93ef2d9ca33859b2cca0ef43af83072612287c2e19699289216c40b28bd9257e30a44fb89f3181a1b2c06284ff05f2232c15081a103fe07ec36286bd0d820984097813106560cdc019875128c21d74046869109f61c42997c6fd265d2d9e0c3839f0b360ef41838b670daa16c434c92d1265213fc938c8e50b7e449c8b28797235e1a8c90b838702ca2dbe23685b296cf061c1cf83bd060e2d6cb4c8b6f0d32140448f8b66a42f4cf457051e5ad4e2dca2d8c5c32651144e2d88bd9182e096423392dd2be605fc226851308152c463c292168daf0524a6346a7809601241ae45b197b24c04588459b877a2fdc1de83070b3616c435391e5140228140c396bb143e0e7c55686d717b9479635385b10b360ef418396bb0f4647fc4f789eb154e061c2cc839f17ae4ed45ac4a1f8db61662353d2710b63166cb3283bd06f61a9c2d8967d182a061cb5d86df073e2a9c5ac82f92bbe4c44ba088fb0ca219cc5878505264116c62d887a3140228145ee81872d760e7c55686d7a76a2d7a2d8d66508ea1e8c60d81872d7616dc1cf8aad16be5b3c988820325ca58b447c865108a24b14238889b0eca16c40bf835f04b25754b15459bacca0ef418396bb143e5b0c36b967d23fe2a9c60f95e10b320be43028b5917ae4724b588253161e1be48d7932711f623e42cd88b68daf0ef418386d70f462ab496f8bdc8daf5b2c36b8599a65249fc34c859911ca449c8b291e4ad971e8c61456c3943e49c61de83072d69287eb5d966506f61a9c9388a1f2cfa30544f789eb154e2f5c17c86e32602119c2dc91c9161e55a635e9569264d287eb32837b0d4e1e8c60d8aad17ba4c042928a1f162949c6b32837b0d4e5aec1de96c324e259f460a8aa70dc6481caefc78523e646bc6108b0f0c1e5bc2938c6d70c0a59941bd86a7077a0c1c3d18c1b155a57842db8b5f2d9e23ec47c88d109fe5b2c58a92712bbd5b3e8d7933d16295b2e12c96b908b605fab61d66506f61a9c61487a3183d166e2cd88d0ad770e840c35417a622080c972865108a21d941af8339282e46d2b5cc6f904b222dab52ca9f1085298e2ee83bd0f5e47cc8d785c514c62c9caf78c38a66b15bc99a8766ad3f176ca205699860e170c28196caad2303b4907567d82f6308a168c70505a14cf606d83c705d21c1499e48478a0e23fc42388990a12171c3ce85a58d421692094d2e7025159961cd818685a3036c1684b7196c658a45b8565782e200cab29c3bd23a61ebc2e18ac0abdf0f1cb8a53af8856159297ec2572bdd061e18383bd275e1e2c0c392fcac7301ec0989618abef096c16855ef8de24582af4c75d0e061922af3c08301020de2adcc283051e1b228f2d1e5070d4ade08896109603236446b88e7224e49fc8d78b00a28704ec098836d02c5108e33e875d0df6108c32346a782f64adc35394670f460c1c1de9739158256e45f8927f11ca449c8d78797164e1bb41e382e9228556e69809639164e287e0b293268d4f4adc0bd87a32732) (ReplayFast.packedGroup 6 0x594e38286c708da036cad182d3041e0bcc4558c5aac9f4c143ab9621244e585e93f88e52dae5202619d621244d2cce3ab873b021a498457a49538eae585c599875713662c8c4a989510e76043457a83a7186616fca2d4c338ade4b1c59a921b11ee239c93f9125160a30cc53b5617ac2e532ab21c7290d66132a953d2a711a5585e2b792c70eae1bd4ab88795257a179c47c88f709ae226c47392090f121944365930524e6581e37f95fb85e61ca2ab8c75713661714982810d176e247c5d654cb821a4e1e98285cca70b04342e652f18a92162a963c6cf0cae5112939c10d179122ae367863b11561e228afd4830e51167e2e3915f0b3d49bea3a84cea44f04345c951b78e722c428aed3850f6939c66148c310caa30b25ecd50f299509c6138847e8b6b15bc96344f78b6a4e1cb7f93b509ed2f3e224842c979b1d6c3c14bc1876a0be48e44bb9874649ba5d7c4552ae12bde2368b00936317143da45cd8b9a2f040e58baf136215a45d149b18b9a2f040e58baf0b8a26c45e689b58d9e472c3da49b18b9a2f040e58baf0b8a26d44d892bd0bce17a426b80ef15ee235c3cf8bcf0ec61d9c2208b95847605449074af78b9a2f040e58baf0b8a469489387950d421be43d88af7244e2ee22e6c1cb175e2e8c2e696c717711736a2c8b9524fe239489385b7039611b42e695f517b246bc57b4bd981b647bc8b484ed08592c462e692728ef311343bc41cb8396247c5dc49b784c62c420e5cba3136e1e8c0e549b7978226ce2e18f788b430c0c46742d18f3622fc47b41cb979a1b3c16883b9179a072cae842d197b22bdc1688ba285df107c26642d18f1223948d282d127322ee2168d62125e1072e0e586f11799072e0e586f915ed072e0e580db0dda0f1c17992988397072c0b280db0bb61bb435089b3136e0bbc73884f11782457416882d3042e0ee4af08bb90b8616848db95f391ee1e62af0c0db0bb611b48b3842522d1457606d85db136626dc133826302de1094b2b4e7185de036c2688e710d8e090c16841cb8dda26cc4db85db01b60bcc1e382d3059a072c0f1826722ba05baaefc0db099d464e38087330e6a19248c982bb847e078c15d821cabab23d49b29204a37708a48dd551188ea55e2a63c44f0086013c07a898691bf4a7c32a88de8253053c0828128a857140c290541f88c613a424f4f8f886a3e3a54fca9f11d548561329214a82f19449d7c61b24764b429bed23129f94d668d0812aa68f040c3e0533788ba22da200c46508014cd63a696f6a5c71b94b21518b8f0a462a96ec5c3289105ae36f816aa4e30ec4a1551478b6e451a930c3c52c0d495637096aca44f1764b2752178db24d1a192c1e1064947968c1808d009e1332269c35f09a544be1b5912ea36b052c3e0515389d2132a897c249067130fe0f182249813109c9574befaa221fea5f2c17725ad2dc643e889b2d152afe55f92d0912758c43c285b911252d7612b83a12dfa48748974b4f8e0230fa55fc655157d17262e4850d08da4524a2085f925952c1e04292e29603036c8b44ae7913e179a56ed21d14e12b6e04a87f8957f4a949044a83818a0a6a538c30724a9298e0bb81c29233040c9ac491584b20e0246ac75d275d1ee660a856d181110261f1840885d70bac39446d18dfa133a341c4d70e5116b61e385ab81b607022cdc3c70bb6454a2ccc4d90da21c3a289c17708070f1cb8d43878de21c2a0d4c5dd0f4905fe23184a6821b0e1cb5d83bd060e05fc34c810d0b72100c34e86970db6235454c81650a02451454d410d82fe166c2ee810d0b7905ae37d96b2821b0ef449983070d320e1c0c3839f2d76166cb3285ad0d3a1b2c34b86d50f2e235447c810d14c62a0c3ab9617035215bcb4c93032ce61d8c48c835f06ca0494328941b0fbe452c3fa808f02d506a62cd96bb070e16b41de8bf715ba1a5c3cb88fb23621a7455285c328922a8c23186fd09d2176c96584d123de2aac06487b914e105fe0d4846d02fd100e2368598835306a41c396bb0b360ef42018bf715ba144c36d8a9d2d322a62289c5b1265247d42e28abf2da62ac2201c1a9070e061c1cf96bb0b3659941de851308061b6c36a8aa0880716c43c48a9d157a2a945f288ea835306a4233817f877a0c1c0bf41a9870e5aec2cd9665077a16ac3728adb0eae585c49985ad0d3a1a5c46a879702ca23e42018919154a15bc98196730ec60d7c09186512836489c0d444038b56166c1c38adb2d7659941de8bf715ba1a0c2d686970d3a23540b286e50eae585c2e1969928922454551862d034a069c201813101861a140464add955a5a6456045ad877a2fdc2d887891582239489385ac95b7061c1cf96bb150729fcb4c8a7c8b570e1cb5d859b0b561b54531cabd2d322aa22d5c3bd0b365aec1c385ab0b62472c2d6c3bd0f5e47cc2df85c5157e514c55845139506144c53f45abad76594c99b91ca8b331a6427f93290f1216fc47285b3224e459496e45138daa16c20bfc69909fe05fc2d5869d2dcd0e1ea338187073e166cb3283bd060e144c1c3869909fe24cc53185ad0db6166493f92712651298e37393110eae1944b0b87630eca505c2b7835f236a0be450245ad877a0e1c18386990a261b9c3068187073e16b42dc8b4b0a022d345318adb2dc24c9a531c7852de1287e95e85e69267236446b88e7224e))))) (q (q (q (ReplayFast.packedGroup 6 0x17321a9c6f90f290cce08682718666061c39c8755057209c4199925b11ca449c1a986f713660eb21a9c3330e760d6427b926106a513de15c925b11ca449c3d7447d8bb613da1acc2b904e20ccc92d88e5224e1b543aa87390b860d6493183ada72a0eb45de4359a72a2ca2199d38508fa0ccc1a9827105721b543c488e5224e1d54b4c91af0f5e2ca42e2891f163d0d4e15c86d50f1223948938755235e2bea199c27108fa4e143aa8739066626cc9ca8bbc86670e8423e839b06a60bcc13882b90daa1e24472912711d620dc3aa8333078e186c1af9699077a0c1c3d78ac306b216fc0bb813503890cce1a982f30e6e1cd49c493d70666186e1e383da88fb4e141cd82b90daa0d4c3aa87370e6a2e9c1d08aaf0dc60be436588ed11ca22a415991272e0a2c5c37f96b12712096c5ef845b27ae0a840f580ad0c361a0c23e466f85f20ec438888cb09ae02b4240463b8ad24d6a1d7c195093d09c63aa8271112a2b2c1d793052d762f121d7c755117a225423c4271912a09c41a98bc10eaa293c5288c2504e222f41a986c704be096c5e28b31077e1be41d78c5723e61e6cb638c6d0b7e18ec6214479a35e2cc2138c755112a168c62b85bd0eae1d5444a835304e20be437182b9184a2fec37e96f308ba0fdc36a8605062a1cec9308bc5267a2cc480f88452d72468c43f85ec84e31d5444a8bfb24fe22543aa8acb184a0ae45fd83f70daa0d4c38386050e7223b445482b326aa46f413881ef08f211749ca8c5688f30acc45b847908fe1bd422080eb0cde21dc2704b05877a2bea138c6a904e12b3605688ca917b23dc47386ca912b1e8c1a943ad875a4f048d78b288d071944341484384ca57222f6c50307ee149a2e4c5d309990d4e2e4875506a62fdc61845c98eaa0d4c1e083bd0dee2c5a1a9c5c906a617b43aa8bf718c517261a985ed0eaa0f041de85c886a70d4c2df873908da57722e4cbbd260a2ca21a9c3530a7b1bc415c83490f290d4e421889511da22a415c875511ca449c45e8c07237a194490d8c7711d61aac2f68c630e6617243808c4f0c8e1404208879911060d4c29e48bd8eaa17b48db8c62912b1d542f68c6314d629a493f8c07117a2f44b7e83af15ad210e3aa87a48bdb1d543d282b90eaa17b44218c310dee2c5c435c3c117ed210e2818755057217b439d884307720f042e9886b08c6139cb10896115f6257c1d3919f18664afc1c886bd04d6060c2e384cb0066109458f486b90d62becb0b8b9890d74c1461995e51611210e15c87550bda1cec5fb926117a117b630286d528ce30c428183bd060e23448b987c3108621ac44a839b074221eca538ad702ca4b7c2f68c0690471bc43cd46f7a60a2e9a365d2d1057119ae0828639829655aa2f6c5032c99168e39c939485731d543ab82b91856168c5e583070bda317428183bd0d3117b63ab82b90eaa168c5e5830718560ef434c8501123e31222d1c2b90eae1d549828b370b46317439c91af11ee239c93f92db1801168e15c87570eaa4c1459b83a718561cec1e2839302ca168c47b91ae85730ae43ab873b021a49845d043af8b720ecc06293e52dfe11340d5833702620bdc14d42b98eae1d5439d82b9075e05ec4d9866b0d9e1e244729127136217b437b96cd169e18e22f6c757075e05ec2f689b3159a2c8a335c5ed075e05ec4d982b90eae1cdc41186fb0cd649fc89286cb16462c1453b95f1021a2bd2365c3af02f619ac3c486970d960ae43ab85ed10461becab8856f0f2a4af42f388f909ae226c90486512bf519ae2f683af02f626cc3ab866b0dee2c8a335c66b159b17b43ab873b021a2bd450ac3a7287519ae1d7817b0ade23ac44d8767241208ec43e852911de1edc15c87570bda208c37d86350eaa1cccab885b50bce14dc0a880ef088219ac43c806d169e2852411cb35260a49ca2f6c3af02f61be41e0879711ee239c3c486cf0d961a743c6912511fa1edc47d91b10ade24cc3b3920913660ae4086823b0ca21d5c18a8733104646cc92284d7041e17b415880ed05ce209c40383a490472b3c5e48c5b031657aa1d7c3af11ca449c8d78823166526ae39c970c875f1ce48a383af05721d5c56689ab176e5bf455e4acd875e49fc3ab92df244d0ebeaf6875724fe0ae44d59125075e2af24d5d27f1ef2171c3c491252df216fc9ae94531541208e98283c70eae208c3d1927290470ae43ab87390d9e1bc43c488e5224e451c37b92050c724b4cb0195e5244d1bde0868bec8c774d2439092ca8c7304345d644f7a6925a7c41188d4875f1cec39c83ae857318e43ab8739270a2fd415c8a5914aa2f1c37c83bf0f2e23dc47e88e70f6e49fcb7e8bfd159a51449f284f70b7e135c940817a857318e49c287570c761e8c0bd87070ade1bdc0868213135626bc95383c1235e24cc32e865b23ea23ec3b3869d0dba46c415c463ba70a18e43ab821324e618ec8d591ae97eb4e1431c8757021a1734935821302f622ac3d18bc885730d9415c8bf5056114a601b803b0a5150ee1e2943aa70b1cec93043af875e4b6c550526b93662eda619c3a70725254e952927e8c73254c0bd8b330c724c141dc8757270a47cc47b88e724fe30ca31ccb330c72532a5f6d305176d18e64a9817b1666174cb1087571666254c0bd964f2ca61ce49358bed24fe47bc58088ed09e21044282863918b5) (ReplayFast.packedGroup 6 0x3acadb486f817a129a240c0fb230911ee240869b08f51a46307860d0d2111e61da820325ca4c4419c912f08a20db404682f708cf030414d433788ce1b7456586d518d21b6c5fd8bed18de0cdc5e2847916fa0ed4b548b310cdf0efc89e447994a2293c9da4467866e2f145d6839f07422df4565846724e22f845f18b3088cf31a46128bed18de2eb419b8bc5060e0e6c1cf8b7d07422b2c17c8bcb08f221bcb5a8c5708ce2fec1fb8365186619440f593a10cdd119e3718337178a294452796b11782119c2dc9569166130ce93f923b26a92eb619b8bc5077a0cdc5e281ed175a43945654bad8df22eb25f6c6f1066e2f141de879711ee210447395bb16fa30c45658bed17c3294452793b517c130c61d0958497eb0ef48e94beda5a231a25f0d27f17f52f2e19b83bd17892f26367878a88f323f423c8bc9267a2b2a5e4c8ef066e5bf45e24bada67a2cc2589c30526820e7cb52433782ea0eac19b8309078a0e4a19bcb7d02ea0eac9018b31066e31b41099405044a2c4c5848acb078a0e8c8384ba3849e0de25b8c249040d0cde1e28175075650149018a51149e0e4c1ca874306221af41358336969f50141c983950e761d0c18886b50d7a09acb0092af07c600ca59ac30f04d20e62592c4750b79169689391a50a12171c2d2920496272c4c5be83b92d112c4e9308b0915960e8c36e83b914a2293c1e08b3104ca568c8ea823f05e644b463795ef0de2163c62185bf0b8e515c62b4b118a124e0a584c3c511092a0e04e803294671b548fa4a0d8f0a54c24d5c3850f21266e0e58041007e0cfa4a4c4eb29590e1690e838491af178c87548778dbe2dc2422c6e726651eae3f187ab00b60492421c46322a5207e0868af08f6308c416f882910161efc3cdc00903e51d5602591ba8cc70fd433186188ddb0edc541438d871a5152341c6fb255d19960ef826c8b47127c0cf84a286cb0d948de453d91d649fa294c6c7093d13de16d91dc88fb0f14b4443498e0210ac46a81ad09a9072e39c939503950cde604803284e323b4475850511365c3c1a5929e839709c408681ca85730fdc93f88812515072e1a48337039609c415c938508fa170c28185c702f6220c96888eb11ca226c89384f70a7a14a42e6453d84e20ae496888ed0a0a1b548fa83512e1d14a63d181cb0b7e09c44d5884488fb4e1419b81cb04e20ae43aa87390a52173429e889b0b462eec3d1847d2909168e96888e5224e197c8e99737259d14f63cd82b88a530ae43cd82b904e21b548e3889b2e1e4a7c1a591f489ef197cb9b91d2875b58fc1b2d23b24fd0cde0e582710e760cdc2e185a3021a49845ce433784e2043419b836504e20ae40e585bf0e7646bc47d88f90a0a226caf19261173a2c242e389ab17350cde13883370e76043429e4365866e09c439d8349142a0434576434985720d248d7433784e20cdc9828332866f09c408681cb066e0ee43c9827105724c143d18ba50cbe0ecc40f4337a60a1e8c5fb8ba4866704345cf41cb86660cdc0e582b90e7649843d1868317490cde13882b925a2239489387950d4213dc0e586d526520f0408687b5066e486c1dc91370eaa1cec39c85a306ca30cc9828165232e2c321b2c5cd173a11f43d88b9a866f1cdc39a8c23161e210c5cf427f866e17ac07680e704fd0cde07880eb04fd072e13882b903961ed4378865f2e4a57441a2915c83971ce427b86ed039609c40868f7905721b5427b84750e7605ec59187890b6a0eb44759329257a179c43e86ab113603bc29492090ece198c3328365069a5a5c8ab8a0d142a266a0e5c271021a3de415c88950daa13dc23a87550e760cdc0bd8b230f1216d41d688eb26524af42f3887d11360ee41e080ef0a5248243b386630cca0d948ab887723f22d3c0e54877946657bc4a4433784e20ae419b835f10ee1d5e32f915c8ddb2c44138810d1ef21d5a19bc73909ee2c44138810d1ef21cec19b88d7224e1ed437643378ba20cdc13882b9075a21de27b82711ef21ce4588810d0eaf1cec376d26110ed0cde13882b90daa1d5c3aa87390e66159c2ad9475066e1d843768619221a2294905912720fa0d2c3cc46ed8daa1464441834526510cde13882b90eca42ec28f86171e620cdc8254537a34a453a27bc4f70f4614da29ed26115d914de13882b90eaa1ce429b853d25a22394893921b0f2a1be4376930508fa2c260868ba28ddb11f4589453d8a6e13dc13882b90daa168c968932911d623941dc889b224e1e5437686f90a7a2c245859305021a2e6a584d2bd25ba15b458685e70ec60bcc06d84d70ca2457a29ecc152892302a29bc27105721d5c3aa87390e661b5444a93290a7a162c9ca817b25a2239489387950dda23ac44d92090ca21aac4d98b230b7a2c2429b864717c251d48834b09936630dc28096be8a7b09c40bd82b925a2239489387950df222544d9853d0b462c943d793868a7b1d5439c847c89ef13dc29e8739272a2c2227bc53d04e22f7493f88e5224e1e5427b9305166704345d24b238ade05ea584c27105721b5439988951ef2317c5f892d107ee23b447588e51152449c30c87950ca21bb429b9349187122f60a980ef248122561a4921a90ef1e8c5dd4845963a4c145d8479b91d64b4237bc42509951b2e2e7855a8d070d243da44f78de21be458a43ad8f6a4d94a1e4359a692)) (q (ReplayFast.packedGroup 6 0x35740a58e1f2c5a59cc7049675055606cc65c56978efe1652b3ace1f2cea58b494956738456012c154967525254e46306861304de09d49c88d84ab773574b398cb92d2e325404882e528923684b2b804b2c5a487c01b814b2b76361411487bf0fae032ab4bc3d30c2618349b08d852892368417288090fc237a418e950904de5a9404e9696ad4b1afc3579627093e0654b4bcd311aba56f608295bcace70b94b2b87e1009e59f46c28d5d029659cc01e809b211a04041488de92d170c7409242918d7e1abc148819f093e4e2ab39d4491b420b9440496572cfa361464a96732d0f0f4c6f45683832e388ab3ec04f04960b9490f860d0c260104a47820726c20c541378c95276653ec0a18d3120fa3422b39c2792a11595e70f964f81de3572b16c42f2c9d0b96a248da105ca34240a1962d006e012c3f6842d0f760d5470483cd2cae36ea216cd090c1e1844217964f07d241c471584371c3a10b4b29c52b119941c6127878120e10fa6217873f0e9a1d1430787371c4210d4a5783e8ac9f1834307964f1c3d0b961728e092ca60f346dd5653acae3684115804b006e59ccb3e96530f7559f6b00877d1c5559ce6d0804b006e183430796530f7610bcb0095511c55593e21f94f11c421e04aa842e59b42593c6d0882707b236ec11596731c3e03c417296758c1a183c38387091c561df434556739b420f646dd822b009600dc30791811c565804b2987bb2caf03b46ae565382963572b27c2a907b236eab16c22b045e36ecb168e2aac9b14ac30786110a5e14d47108bcf1c3958fe025822f0f7558b6306860f0efa541ab00c42f28a210dcafdd2051c3957c63a6873705160cf49c955ed8ebe57ae306860f2a0d579e217937d29e1578e12687230d1d56f60a58124ab774d6c13780b087d30fa470e55b781da27dc16f4cb181c203b465855b38caa194c08d5517aa62545aad3ccfb021e333aacdc0ed039955c6306860f0f421e8c34555698dde4772a92d5251ab154c63078613047e0882a4ad4951a9d545e35b86c1078e44eaa8ac03f0c2618440518111006523c6183825711e153460dc8120a99f183c30982430441532e07094b9819a52b63e987fb0399529e67c8d1b0c6e342aa0bd4170e515256a4a8d46a947528c7165455a8aa35829b7d36f0886110471e536fa6de395aa4bc60d0c22525aa51ce490c6e3692a2acd470c6e35d2a29c6d52b7a4b42a28c43d08863882a25cd852a663682a24c60f0c2651b2a1ece1d0c2e361aa1dc27704f235eaa1cc6171b16147c6655429992a327428f8c7ca84b528c66353878c2e362a9c2d1bb1ae945ce8b98dbea38f1b043a691c6986b1adc35f8c34a5431834307845525414e0e90b971f28494df61268690a6b71834309914ea683362464384771b094cce6a582731aa946fe36086af237d4b6e35b86af0efa1ca2945cc911bd211dc6f851078c1a1844a50840d0b76441a944cc831a9609d46a15281840e0cb415052738556351a935cd431a9e0c5c6aa524588ae1a42920c23f23cd489e6d98d7d04ea323290ec233046e35ea909c73f0e6e1c843c15209846e03b417352058c1e18442a6842ca3f335e430b8da0a38f570c1cb51bba972350a8dbd4f51aa946ce3a687372e8546ae01c8233287d21be35f86af10dd454e309861122a5467e18d8d8aa32f0ec410351859c5a387423b8c96a2e7333c28f8dbaa2bf533c72e515d810a020c3475153a2ce4862145c60d0c260a2c8a7c245040d44dea688e5ca25b35d4a8a8d4aa23f0a84103510d9b1a185c71151078d7e18343578611089a129420650e59aba325469880e702964df285dcd871c72185c70e507d822e545a82ac319063641521abc30306ad41c622a8690a097039c798c14b0399262e229898a8c7b486c8d5863c98ef3f847fa82751cfd31d60bd833698df05d40e04c6d8dce19d477e4c6988a256ca631c5c3164614dca254c5796461d9a573c6db0cae510c93f499795ce26a44cb8055009e17fc2664ae78bba265c039805500a201dc57389a518ae1434ad34c578bba313a573c5c315ce26444cb8055009e159c266846309ae13542f3870118c62272573c99700aa013c266856709ae170ca148ae6932f174c4d48c57134a26cc4cb4c578ba601cc03b8c5698c750e42e64c578baa1632627c07700e61632621c6fd00aa013c2319212942b01cc03b85908cf719ecb3743098612285261bcc370b8a171c62a4c379882170c61c4c2580a201542b24c0786060d8ca194bfba512032a5f6d61d0dce19d49e18efc97c705dc4574be18bbe404a5e8c0552b35230636386b511812e26231848f07c6133a59dd5e707b506a61d5911e823706a408d4ad7a1a23cf428f90da94d70c1c4684383a3a21e3208dcbe117a20ef419b8a6b1676046c56b8be117a252040b2838294d7046c56b86dd17c22f44534c3a124c5046e5f6933d16762f8c5c48be117a25a14631847508ba1b6c2e9811b2d7211e6476927e823729ac53486050c0e31d463b847925ca4c44b1687010cee19e40989579224211ac08d95b297db4b7c6034be397c22f4499e866f16752f8661e8b3b0df20f040ba83c522b65a2456b8b890dba5cea5e5c3a30b1d2f162319674975b47cc8d588d296fb111c2164b31860a23c2565c1cb0f0a1afc23996828b671e14b4385b294a311bc06b84d4949f) (q (ReplayFast.packedGroup 6 0x336c01f811102e606dc8468e0900a60d546d04e1f9aba387c7114e27809e4c7270fc1450026336c0ce819b1bd232542b9c0e70ae648a4a7e4e1d8e4e4faa6e8c2ad298136ee22994f89973043c84648d983761582172c7210d15041e711801319b6041c0cd8c94820f041c713801319b62364229815f0b2a1d7c6ae80e70ef61dfc7158dd1047605440e687fb0ffe1fac41c82e506d20c5409948d991b2389c71085e11ab923660098cdb197238840c8819d033634c46f48d5d192a054c46c4d85809e54525bec60f0c222df265cc1070026336c39f874b08a6057c2c68c251aba004c66d819b192a057c229858d0a5606446988595007e1d3439b80e72442342408791a724ee06744c58de906e2374419d8151048a52fc13b8dba820f041c70f8e270bc63572083cd5d1c3e004c66d80ef020e34c465c81511ba2538c6c2819d033607446f48c950ffa09e490f94fa9973041c698801319b606740cd8de9192a2366a5f857384de09e413b8d8526b636ea172c01319b604040878d092c9a52da084c579164615fa083c0130322336a009c01305ca37440918237046636ecaf88d848027041c1728dd1029a004c68481030ae6325446c81252cae042246cc2e51ba21834309831506360c646c28de9052e082a2b9c0131a12040c0838e1f05ca37440a6860d01d604240928315063636141a1834f1b41042602482e51ba2053401b87e5241a53c41a794cf1b41004e0838e1f05ca37440a6803700a204242b987e52c9e236465c80470f76202470e8d85063654ec0928d310202004c0f98a83192a09e4b418de89507184c308803d150538760838e1f2c9e04241728dd1029a236465c85730fca048c3a687371c3a0c5419e8125020a5a0c6984e1d85ca048caf88dbb008e37440a680370c1a184c1a194a504163684715826f293523660838e1f2c9e15cc3f2810900a20b946e8814d006e183430988d91b7638746c2804120fa34c40828125062a0c641a194a5041637a46d08e2b04de0a5cb1f8c95243e198a70ec5730fca23646dd81071c3e593c084805105ca37440a68037063654ec0928d31000e004c83e87bb007a202464a827503e523661728dd1024657c46c2953b035a34c22b9c1072cae15ca452c23f107b0b048f34573820e387c08482e51ba2053401b873f0d6e1abc39b920d009a012c0238e1d1b4232e42b9808b0892112c8f38e211c561e0c16087611b761ca4384811a8ae700dc0838e1f02120b946e8814d241a011c65c804d1c3a48142628e211c4e177c0258da105ca37440a686030c1a15cc1a18d85023e075c6ae457382461d34307873722fa0cfa084c42f087e10ccafd8e20820f35740838d31020a0b946e88109062a048c3a68737067e053409287e10ffa57c441e4109820e34c408282e51ba205342b981250fc21ff46ae8109107b566c6dd410985ca048caf881071a6204146e8814d0ae604943f3883d0fca2034084860f06d257b4a988e2b28961c9c32f94c28cc7024c07480b08ae7041c69882e51ba204240a68123006e1cfc3a5874d0e8a1834309873706360c646c28de9008257c4a52802504160d0c14b8dbb1c5609bc6d08c9501d2012ca7d87cb0f7e4f64b008e1d096a49ea083cd5d05ca37440a68123020e03b407380e11b76325465c95f1007a064c02784b920fa53dc7138d092c9a2462083c2e51ba2053408381cc821318343078227047608dc7158dbb0e4a1154347410785ca374430187ff100220ac08f8d8502120c54083410985ca374409195f11b7608dc0a680370c1a184ca52820b068638ac1378da127b20b7c70e82ab096a32e2083c2e51ba2048c301811f1b0a57c46dd82370ffe20e43fe87e1029a00dc092812b06d2001c0818109020e1efc68488cf0ae6580446c8762823f1ffc41c87fd10121f840a6803704660c6c08f812506d2001c0098109020e1efc0f981f70f861b644528662885b18343098b7107625292172c60f21ca0b946dd8d5d0296566c3ff842d230238aa216c2e51b7608e46ae80ed029656ec01b87ef0f7e580421643e9812202c2172c3e905ca1f84306861320e2325401e809d26c2064c6c28de9063a35740a581250202040c84680511a1141c6172921f254241c465c8091016209bc9ad93911b0941c6950907105ca59f46c28d5d02964ecc9c8c2792d0d4a860738d5ca0e30c54a478d85063a5a1a1f4cd5d1a620fa464a82e5243e052ca7e9673272258b46f443e99a620414add90e505ca1f846ae814b024a0c54a478d8507d2534411882351b764a8471543e9a1ca01941f490711c56580421b842d1c3a1fc43ec84b526ea32e21f4c0fb007a3884a2883e9086a38ac0ac8e1d049e460aaddc04b2b7559ce08282e50fc2049418a831d291e3612a68cd31020a0b943f08d5d0296049418a948f1b0a0c746f494d12c5b0f4c6dd54d19aba052c698803701da1efc3eb94d1197254a415595bba8923682a68c0371aba052c07687bf0ffe00f487281230e961d343098611009e026c019812102b212e471381cf0bba178471084532d2d439609180370e961d3430986111c3e58b4a248da10096595cadd8dbb045635740a596731c1259d41558cb9009e5a94872803d0136534401950e5ad4a51246d095bb1b7608ac025962d006e32549c890e4ad4b56ec6dd94491b4200dc02596570456) (ReplayFast.packedGroup 6 0x2e0655580c9015a1cfc39b878327ba004c0f7949726de36845c08761220e0cda5c0cc4d1c5d2aae06493dd002607bca4b936f0c1a538455594d71702376462694751c5d313611d80c901ce00d4009804d27b21f2c01a87bb0fc21834309861129421034045847501662384006826f024a081c8cf4b818192004c0f7949729c22aaca6b80e7006a1cfc39b878327ba4dbc021874b0c1e17946ea87610476318465c8e2d009a4f643dd87cb0fc238242b492a1294232f403b808b20fa2e042b094a31899382635b86bf27963434028907d099d32e66d0801298c3032400981ef292e039c6e68c611b4238b2630c093006a183430893d90f96530a555c0c901ce00d49ee801303de525c3068611081a51d423a81911b9a024c05987cb15564f6471785e51c592aae555823b2a3530b6306860f185a1a4262fc239046208dc6c894e31bc530be1279120985b484c3474c27816656940498cbf1b0a34e25c2cc8729c63232555c23b046a3754a718d8893fb014465c41ef80261834308957f03dd27d61148d9283df004c83881ee91bf03b40738c8a907b054c0a28d1083df1adc00981ef263918661ea81a688d301340258da283df07bc06494a90c320cdc2348013107a512c36086af07aa0dbc1ec879f053a237a4f8c1531009237e3068e411b1a457c9a748959c4238ca30cc6190c0207bc3d080130086013c8a9860f18c230bcb6385cf1899186630085bf03de004c027804322a6183490d88fb11ee22a430c87a118ba22fc61546198daa18643d087a32b651d5e704801283df03242348013009e010c8a9835f107a512ca5486bf0c1a184420692c1170a18040f787570dea16fc8a988df112a183455e860d0dba163c1cd83a1238e2eda3abc6010c1a183c3ab8c5911bf140c2df92be8eaf18042df835f0eae1e8c46f47578b7e1d5a46fc60f1ef2317a0f7c35f170a1844009860d081a11d4064860f11be27f44fc8aab184e07bca8787a3185907be9b78e571c9236440a980ef27fa07bc3df48df8c22004c306840d08ea0d7c9b780c90c1e237c4fa89f10f4630a4a878e571c92054c07793fd0f7e3086a24924891bf1b5446f4b858ebe18343078c7523fe308446f8c1e88d311a45c2544b8d7e18343098611040e4b0420653dd82a64d8e0a88dd8a3cf089c8f39248a4df03bca8c4b858c1a1afc00986b724dd11a60648b8508d2397439b873f0f0652a4306860f27ba512c9b194bf9842195460f544ba6c60cda9eec73f0e6e1e0ca548c7526c706ec3004c4b866e05ec5ac4469809e004c02186af1c1211a4846874d0e964d1c0904b858026013c6d0804301921afc30686af0c2210342528199238e2e122d0c5a111ed311e35b86bf037e132a5c2c73f0d7e1cdc3c194a90d6e132c2e98333866e31d41994b818c1e184c110483d81165282405d3dd1896195c32a8c468daf183c5c0944b2b66197c5c2414f82161b5a064c0c9002618343088cab2afe053a196c60d0c1e578a0a7d0711aea0cb46a182350072013c021860f0c26358c220814f2b5a359ca5f8d4b107a03c4a60880b1ed633cc087908d01364a24a368d4726c60c548d354c19b0a347c3e58d6d0c1a1844a74840d190611d40499538a97f358c3068611297e03aca608c82a97f0cb44528d47029e361402780430c261844a5f8c83013600cc0878cf306aa0d3c6ac83cf1a9d52fe6a3804b1a3e35d46b184411a8608d401c860d0c22024ca5f87bb243e530eac8840ca97f56b46b3815507b2353a0a7cd751ac6110466394c3190603aca5f94c5029a053c6a794c71acd53161968d43114a351c0258d75046a00e4021860d0c221eec90f94c51a3e4e94aba54c5914a351c027907d19e60d540d98d58a97f358ca618c8301d6331c6ba8441065a350c11a8039009e010c35b86c10d5e44b43949289053e24b4a5f907d19e6050c3068611274a2382a5fc92d1906331c68f94fb0f961efc0a794bea987184430694c1881a12646b654bfab5a359a41ecd4f1aea1cfc39b85670ec21e0c41e432d9aea0cb46a7823b20e2358c220873f0c1a184c30887372b5a359c3c181550ec220f49b0935b190609bc206947501d611d46b0804d11c120f635b86af225a1ca408d432d9aea41c46b1860d0c261844123948f29c6081c18a832d198e56b46b3814f297e53a401b826f08821b043578c83054203ac9d9963f107a351aa5fc6bf25823822a4dc24f2331522e2a484caa897183ca628b80a74b11d4206491982862462534c6d914d14e4604894c08193004c83880c8a68f05c4a8f40c98026032435b931d8d7e368426752a18c1a18442068e4108ea1264ad28c98a4b3050c9a35181902e1f6a872c6b70d7e133a715c60d0c1e38aa3e7c4350f9d41c622694a09c571c9492c4e238c1a1844abf4e219c9a14c46894e1f8a02149a704c60d0c2210326f4c27326c5368630694749abb396471985351a25342ea458d5d0a5a14bc6854d5d9c5e14d46884d3180a2045c5414cdb8ef61a2a64ad3a50161134635f86b709a115ce22492048027004c71143f18a624882083c3f10ff9004e0838d5d0026054c2fd8e208027004c66d8d5d033632540c88d31033a15cc6f44d098e7e1d2c02880550ac1041e083801319b600fc35f86c11a12014408781b103764234055819b1c4534266848da11c3e34c26d0c1070026)))) (q (q (ReplayFast.packedGroup 6 0x18349b08cad007a1adc35f84d502ce552c01e80970c26237c306936101c232b404c81671a6232ec0098c61198a185c360874d0c1e0afca2483d3195e32dc1cb95410c6e21842e688092a660e747ab42bf81c2025c65f801311be318466286130c1a4d8465686170e9a1cdc65984d3194e066c660416781c232ec00988df18c2331430b873f0e96183430786131952059c03b8453197e15842988c450c6e32bc15f93470381059e0708ca90026237c6308cc50c2e18343078167197e52bc2988c450c6e54c4657416781c232a4009861711be0374306860f2a6232bc31b8a59130e0d3c659409991be038404b873f0e962df422384b1198202642af85f90e4e062204cc0e111be025c0098c61198a184c3069361195a185c22384b11982330c9028cbf0bc232fc00980990a3e066c65340998c1a17f460f4097812e06540278d31007a026c84681011702344a04bcc21009e00f404d908d0202237c4528c610c2618349b0805900c2019403180130076180c25c84b5178e059c71c8d1b1b6235046c883df13fa06e40ec8ced1c321e4c40b81250fbe1f9442f87f50f4e20342098099012e45fc29985c7116e05b41bf8730902f33b4309860d26c2364418e949307a6381a0b3c61311be18349b08c21096a059c45280130d821d343078d251a4633c4699954103b206e431b8867073234bc2e68817077e50020b3c09b009e00f48468c2118b206e40b34c598e961d34090819b1a25059e30988df0c1a4d84630809b009e00f48468101184212e425a8bc70e9a1cdc39f874b0b662294030801307da1b040e2839913fa059c66e8da31b0e50f4646880d0fca0494a9d831d18b13236a99831d063631666f683d31ba5059e027803d0136423408088df114a184c306936100b20184032801307da0f7c0b38ccd23f231643ef885f082614b49bf85ff1b4d316645286130c1a4d846bc804f007a026c8468101024a54ec18e8d9507a6366a0b3c01307be183c31b95410b9a21840b383bd1b05059e009803b0c1a183c0ec86170f52059c62c4bc78e9a1cdc39f874b0b66237c4528059002600ec360860d0c1e36bc6c78d3d1a2e38dc73081d907be185c31b954118b221840dc87a90732059c5e34c6188aa38aa610c09b009e00f4846874b0e9a04d4090810103362e0609a806100ca004c25c84b51aba38cc09c83df2755237e07680ef0e961d3465888df1b7a013c04d803d211a2e0409a8dc1032a2e160cd81209703013c01e809b211a569c67d8d311a522e045c280a10fc21ff40e84b8599f634c43a687370e7e1d2c25c85b3009e00f404d908d2b4e048c00983ed22e6370424985f90b792e0667d84b91a621d3439b873f0e9616cc2ee8dc11557124c2de4757844e08e411d82350eae36ca434c60d0c1e21a2172c60d0c1e0b92434c72119b51f1e07681d689c712d465444dd81ce02849a9957483df10cc906412b886e4832033d65d0255004e00995ad0026388c55584dd00ce395c11794491b4d019e00981ef0c1a1844a7480668193183430994dd26c24922033c4dd0f8e08bc2718aab002607bca4b80c910d236942f2806690d3512455547578d82183435786131af64a04a47406780ce018c113860d0c2633346449249291e081c18a826f0ead1f1e27184dd00ce018c1138aab002607bca4b80c90c1a184ca708ced1842523c103831504de2e046528757a766559a271c4dd1556538c61044dd9556004c0f7949726de0324306861109ba38f472b80ef0eae1f1ca74840d193a064423a8d392aea1f4443484e30e120f646df47c789ba32e471787570192004c0f794971c7a03bc72b950519c600dc9ec8c8c8eaf004c30694751702137464e80c9002607bca4b94d91c7a03bc9b7875708ea52845c28d392b3255d468887c70fa6573c0dd8cbe970b004c0f7949726de13745c08c9d15560d7c5c28c270eae11d40648e3d01de1834309808b032254143dd921f017209bc1038d8b04f2065ca7a44dd9556004c0f79497019213742f28c6101da0f646de4c6181921374555801303de525c9b78cb9184e054c306861118c200dc3dd806d243e1f8442a840d002607bca4b8cb901921794716847509323264059800d0022572c2b4841298c3032426e85e51556004c0f7949726de32e4613815306be183430894e9081a31845c28c9908ea32f6ad887ba89bb004c3068611274a07bc009949726de2aac65c84dc991b1ffc0eb80c889bb309c064815306be004ca4b80430c1a1844a50840d00ee1264a768b850f7601b490f886909ba38b464c95751a6a02ccad29177197a14c483e8d0c970b00dc01c8035170a31f2613d44908d12e0600981ef0c1a1844a744aab802607bc306861117022aac61394e91949313608287c0984f004c0f78b8115561cfc39b87830192525c3068611081a126464e8c99191a1d842f285bb066d2e06360860d0d5e183c3098227170208e411d8235045e36cc6be8d95040e0a2c8104b81844e183c3098de3045a08846d84aab955603249ee801303de525c9b78b810192039c01a80130c1a51d4aca8e389703004c0f7949717022aac06480e7006a4f749b78da12b2a374a5c0caab0192039c01a873f0e6e1e0c9ee801303de18343088b81189a338c206947508ea38bc9ec87cb184d318666f81911a6931363b083370026183430885bb0819) (ReplayFast.packedGroup 6 0x568a269c6d50dba2482246c96f06c628ea244c5fb0b29102604880df192a4e8a1e9c7a1078e16fcaf7917b2b461b1c46084fd23dd0b2e4f285c313d50a4e4e685c3139107ce4a988f480bf0ba4b18405d8d9e47d202dc053009e1b1c35d82d680b30f7c0368855277a104a02bc04b008e20b47b98ec50526015c02d8e7900be016437086e5204e01747b48fb9058e3dfc13a892d124607cc30b8faf091a3e8a163c0f52df50166149882d00b21b7c26982c71f5e012c7b9805f0526016436f90271ed2016c73c84771222274c13a86171efe1c647dc42c780963dcc02f829300b21b7c8138f6900b639e441684470e3e1c5c2048f7f1f723e8c13a8617124501660238ec5105a0f4c02d8e79105a0b1c7dc81f313b6016416542c7858e017c02d8e7900ae0a4c0238ec500963dcc121861f0c423e8c7b48477122209d47bf80f505fd0b2e02d8e79105a276c23b93ad1f450b1e02f805b1cf2012c7b9882d204e01747b48fb903e629744ed861700b210247d1405f80b639e4149804b1ee620b437486e30dce01747dc805f088e01647d781f313b5017e14986e70dd2011c762882d08123e8c1e9882d00963dcc14986e30dce01747dc86e900b639e40f9847713b5016e14980471d8a012c7b9882d096a3ebc02d86e905321b8c3738f6900ba3ee40f9853314b90176121844b0c8a1a3a02dc0471d8a0a4c35a86ad1a32345c9c584891f69016622384451f5e11dc7d14057808e3b140258f7305963e7c1608f7f054e015c003800500b2016c02f805d058e45f47b4873104de1e4c7cb829b05be1ec4412831d0fea3c140c68f5106fa05a23c9c3b50e63012c7b982c722fa3da40238ec505823dfc398827504e639e47cb819f1f691cc616389290096013431e42c780963dcc0238ec505823dfc14986b3105a346468b86451f720b1c9c486e10dbe409c9c58f691cf209d449185338c2e134e7d184c7888a1022163c82d00963dcc3228fb9008e3b141658f9f05823dfc163870907a712d47d742c7877a47544dd4293808e3b140258f73105a346468b8293058e078c1e9821c8013015c0058009000e001402c831d0f564eda0f9c1f30e123dfa1e9c82d00963dcc1e986451f7234640238ec50526345c1638253098e12d47d7823f1efe1ca4384895b008e012c1e086f923590f4e416804b1ee60a4c68c80471d8a345c61f82c68527011c762804b1ee620b468c8d1705920b1a142c183062257fa0f9c04b1ee6011c7628d171a3220b40f982bb058d07ce383804b1ee6011c76282c1047e03d417f81f307b23e220f9c2951cf2011c762826f000a016402e93b9105a002468c8d1704de0a4c1638285050607ca149c26f05260a3c0f9cf971ed20c5c0f943cda75254ea1d7c3632535018604b806119e50e765ab8b1116a90a2e0868b3e80c30a2c04b8061033635b21bfca7d073e2a2a030c28b012e01840ca8d6c80c30a2c04b806100260fb43a5874d0c1a184c0908291198e32ac08180e501c6358c6a5936118c254c46a193851a8e0dfc0cf8d55063a04949d4953286ff025c6b642bfaa7e3582148c03d0c261844713428b812e0a440748d4b06fe0afca578b7d0522037c04b801307da18343078c61073a54c46798cab1ace35d46a394551ac20d542988d59188a46ec0d9828b29c606821cec0972a6252521bfc37f05210afe14882bf06ff03ac04b8d62858b004c1f6861723f229341a78cf6857f0a4407480df012e32ac6a584b9096a025c63088a528aa35d46b0804f19e6114c06e801307da1cfc3a5860d0c1e35c42b28535188a286c8dd8987048a57c40af898a8523025c64141d98fd604e204bc0650026039c07088df012e53b463d8c61114a329464484b5192e0f7c31b81d918fe0a44640810b057e105c7d494b6857f12d464b853509723282148c013096a325c1ef8d85097231f4650853503eb561c46641d981ce025c46f94ed18c232940708c7b114a322425a8c970c6e07d4027907d03b107d6009860d0c1e010452a8617190d0766073809711be038463d88a5191253b46308ca5096a325c31b86c10e9a183c0dc8c930732059e1de85cc812f237c07780dd00260fb4306860f0c261cdc01e9361012e49bc1488d89009e026c4528df11b4a059c30b8e4903b20afc69a81f513fa06e466f8e0f063a468c1a581bb1baa4f6ca6c42bf8c2618349b08d8900260fb435f86af2912337ca84826f075e031a0fac0ef012e343446f80130c2618349b08d8902ce185c724824d24de013c01e809b211a03743a5874d024207d43f587fb03a204b40cd808d08ae52a20fac0ef012e004c30988df0c1a4d846c481670c2e3924937804f007a026c8468101114a3694030860f0c2204e429583552afa311c70741d981de025c009861311be18349b08d8924de22946d2804f007a026c846810107da0a44030880d0fca07646868355069e383c1e68dd483b337c401e81f482cf03bc30988df0c1a4d8404b8d8924de22946d2804f007a026c846810100260fb41488df100c2059c70781d9101a1f941aa8d0d03eb27f4b458cde83b307640319533074607d20b3c8df079a025c07788df24de22946d2801307da0a446f886130c1a4d846c4874d0c1e1cdc6ea833b062e2dfc1a582131c1e0b14572409980ca018c407884d2a660d8c336409781c2025c04c88df0c26)) (q (ReplayFast.packedGroup 6 0x45041d1836311d60c8498142cb8396494203cc79f00fe0b2c8d788f711ce49fc01e804300f249544b34079a24a01e2165d1af11ee239c93f807b008601f418a91410f3e0de416589dd2dfe24ba165c8f9113600fc02183630ece159c59185b72c1901fe02f803d008201fc165879f06b6251c4b78a3b235e043447b89a111ce23248a0891686b726cc3d18c74859701fc02f8959146e26141e083032d690a4e0e5925280ff493403c86dd091a017c03f839b074e24dc132c3c124b901fe0e5805f007e0104b719133060224dc4d083c12d6901e60e5803f007a010403c810d00fe44cc48688cb137101fe1d883a7121901e601e8041023624bc1d888ca80bf017c9268079052601fc3479621123501fe03f83a300f211d416582650f1618141d481f1228223ac47288310a31099603f80790526144c13296211451099637882cb0dba0e8c2c7914111d60a4c289850306b6099418195ef261a291203fc079052658844b84079859601e47bc807e87a70c0c9a143498db64a3c471407f8a2601e426989b5146d01e6289862b0de201e4ae883bd187a268203cc3490c561c1c289805f00f601e403e807f0b7a0f4a1a4c2cb0c5658f4472912717ea52040b28849069118ae149870b13b2292c36d933d290224ac24681751371134e927804300be18ac2698513059601ec03c807d00fe272448b8a2d091a0fdc4d083a9260a25ba149c2cb13660a4c289805f0f3e28da385c79f00bd0a4eb1e88e5224e23b445386cf0de217742898817105a194438584d905261ed2416c5dd0a260b2c40b85bd2c7a239489389b10e0e20b490d88c114164b844e248c180f201fc2ee870709fa176c9a4911509b2275a416c51300be01ec03c807d00fe0f4e1e98264902f58f447688a70d9e1bc42ee851300f601e403e807f078e036c40b84d70e1e0e1c16c8651059a26d4132934922f5205e231963d11ca449c8f785bf0f691eae1fb83a88f17017c3cf851d94b627643a9851c8e07229c1c346318a9a163228ec04100861b94319451b8de21c3228cc3030f861474191448d877a0e8447843a9a28248ec891439980924962165c2cb00be01ec03c8041008601f403f89f30c561d4cb0a8a010c6218cc8bd86cf0de2194435686b50dce244c1cc896922820e8c4769589114e0ee48fb4399a49a017a165c2cb25a10d260ba898e85972394893835b05961ebc3da8995102e2802165c9eb0b7e0b2c2e289e108da14348a2818b069226544fd83bd23e50d6e3d0805e84cb099450885c3141509962e285c71451017e3c5805f06b609940868995260a25a48a083a303e20d8c1818a9e84cb0d6c302805f0f1604341cc826507360ea49e08964875309941cd878b021a0d6c0e593052dc60c041d492cf13710ea602f878b021a0d6c01e804305e649544c783f7186609e41398e8e84cb00fc02083a906be492c3c5835b0c0a496c47583a90a322344281850111da22a495d805f0732043400e807d12ca26144b6848d04ca1bfc1e182f3059e0884a8b918b12ce5a6c1b245198f160d7c1ad805f0c0a0e64086830113365c5c4b243a98f160d6c92d88eb1136017c30283990eca4a7c3b396130ca20ea446883010a32266c4bf934912d9146603d807d06f2072c3d543a9807e010c28d85191e560f5479b4399a2820e8c1b196d886b7017c3c5807b008601f441688eb113623041bc835b13e625dc1b183a306421d9a1adc78b021a230441688e5224e23ac44d883707521e2c02080430e0618c431787330e721cec35686b50dbe1b941ad88d312ca259c1e1839902ca2124b66896e91a720b4475889b0f16234c46fc3630ecd234e02f83a300fa01ec4608379105a23ac3c58043064320c41b1830328660c8428f8dce86b727ec4b48a010c920d8c18187b5041e1d9c2df835b0ace04d4297855f13c11c0e460882d11d6226c3c586510ec61c0c2b595d312d11c0e41688eb11361e2c328876506c620b4475889b0f1619443b185671182239489388ed114e0ea402f86dd003a25fc4b2896d0e0619cc13283c30eba2614378870d0f6a508c16c85bf2b060b4c8ce855d035a57fa460c82d11d6226c3c58041008601f403f81cb260a23049f986310dbe194434987650ec60d7c2b3899b0e9e04344ca856b2d3e2662460c10d135920b6892805e8753017c36e91cb00be1b743c4878b23e60ee403c807d00f601fc31a917b00be23ac1d48657105a296c37f82f3021a0b3c13289ac905b181c02080430ca2195c31786310dbe072c50089850746301a1d4c8eb113623b4282878b23e61d941a588d280bf1e2c02f8913075204344ca405f80be0eac416805f07524c14483878b00f601f4961837906020d8c6e494332ccd20b602f839b2781017e3c5882d0736017c086890c905b1e2c01e8041105a243412d924f05d226e414f8bc90dd21b9c476898f2cc626b2416c10d0f171e2c497924f00be0ea408d839b137a2f24412c8e5224e2fd23c5c825030e26f43c582b514751e2e5038825030e26f4982898906061b743c588e5234a23ac4d983370a062344a4086a502ca582a412c3a30742262498289bc902f0bcc8ea47b188ba4ab23d5c3b32dc50c7e1b18303063d1e4e26c94428e6309dc81f47198ada1d9a1d4c3a900bd1c5e7ed831d1ff51aee0cb91448d1f0ed402f461fa4d240c2299c0db02de) (q (ReplayFast.packedGroup 6 0x1bf401d80130fba28c48c5825308f200d401c80370f2223b447588e5103221f48b282810a4e387c493872f1432225c8a296410b991f764fc84790a06596c43e966688f309f453086fd0076004c23c8a3113f21f74493885d13aa47b42e6839f107e25f242ec5032cb621fc159803500761b6c9a8483f85f21bf427480c50dda1c4492a879f1f211f764fc84791462140cb2d887d11d64492340c0390076187223cc68108f2249c4de89d488f31a0423c89268d0309f4530803b002600e444b85cd073e25f4a298a5326221a040868a6688f30e841d185cd12fa4c148f5895484fb09f44ea89f924fe23ac43e88ed056609f44ea8479146200d401d80370a4e11ec27f84d9228e290a13ec6cf0e0e09f42e6883f1102249c3ee839f10ba25f23eec03b00261c1c13e85cd107e28c43c286cf1102249c3ee895515ba2f22440c03500720e84503427d84fa23b4b1e427d914e206445484630d9e00ec00980390c3a294c372892d12aa1bcc13e892725f61b3c38784d713f222049f28a309103140cb2d88812c7909f601a803904f911e63678035007611e241fca610d9e240441f8a0a92031b3c01a803b1202275423cc45d08fe0acc23c4a0b94c21b3c01a803914e2255499e8927140f095c140881911da0ada40ec45d0f1e207423f4901920200e401d839f074225f4493899528a6294a42ec901132a294c36a803b0072187442e88eb146216e4b53963d14c126f648083a3074225f44de85cc921b0ab44864a01aa120c7440687e50079006600c934693fb00644fe498b8032262a4fdc0192b8527ce00c91c693d700648a949e580322d3a4f0c0191595277600c8bd0835300640d4438d80320e324edc0192bc1276600c91e493af006499749cd80324c6a4e4c01928ad271600c973293830064b2849bd80325ada4ddc0192c1d26e600c914a935b0064b0c430d80320c324d0c0192bf1266e00c945a93330064ae2499580324ed2458c0191161261e00c8986931f006495a49898032459a054c0190151261600c9520830b00640c2497f803250524bbc019283125c600c91e292df00649b3496d803249e24b4c0192509259e00c927492cb006493d495f803249da17bc01905ed23ce00c88f292b700648fd4959803247824abc01921191a3600c868c92a700648c74951803246524a6c019230500ce00c8032811b0064046459f8df2167a4a4c27704e63a0a4a3c3c1160909c636a92d104e247d24a1c13b039115c600c84530ae124fe2ee8c62917b10fc45e41ef809a07ba3e7c04d0f9d24eea1c8012926f0e7c598475580721d52498c6f12ba924be2e196ec89a7176c269492d8f0e4852495c4551859248e17896469243118c4a4491b8b8a4b2201ec1430079245e08294f2922710c4ac0406f88de01ba163c2c1058d002613c80089223176457b490d81c254a2483c50f17d5100637084009207072ca0d433b83960cea1a0c1cb06810cf60e5833c80af012402b46258396189247ac9a52cc1224e372889291e30edc97548218dde2082471d4a123211ee659187b891a70edcb1548c98076540a460d4cd002521961f193c49083170c95f4487ab9a178c912403d82060492008c477090e1f2c0598005002200f2416c019051a4d8404e9627032a4c6a0f7c0ef03dd1a7623b83ba8703239c4208305281e1a741c0482585d2186a40bc6ad0d66133a3fac477203d1f660a981510ecd1e2e02a80510a1a45d2385d63d23a226c219fc1cb067d05a60a8809501c2502c1be87fb241e1fd400181688df700dcb484693a4460422331c2770cc50dde00c83768d1f00645d7467b889e51dca3a957907c655542a691290d121b948f495a88c9f00d465e411f829a039c08f811488271f6443280cb0022104a315c6170a3e2d6a28ec3df08620ff228cc247066251349fa4513810a020c34944d380321c143ae842b0c9e2c04528821b23f649e409e8564891b114c70e40b784f202da1ddc0e72ae90ea621c844121fd0e9e15682ab20f50c8676b8ed305523b92165c6e305420a6c35e81eb282d0a4e0a481472185036601c935680fb2c8c63a8569176501ee0a4813880df099c06c80aa80bf006402892388087039406740419de20abc83f403f806a039caad403d807611dc21c92aa803f1b1c251401d8776576200cc06f0032007402f96bb126d006600e801900be010c037893f126e240c18383bd2d6a5bfc4a3401d875600fc01e81750341006603780190de2574403d803f00820b2c00e805f003e1e844a6401d80be24c400c893b127e49fc475889b003a0104021807d12be0eb44a8821d06c65d24ae9961312ae19444a1875d0c921ab4317407b8032017c037893b126e01e6412927e803f006446d801e80df21ac00c401f8032017c4d891af1286507448f894680330c8403d86db00f2017c1d3801912d224fc489801b8746099200cc079074e01ec23a80190526017c49f891313e629a44ca401980de006c00c801f26290e9e01e8041076a232a03dc07900f60c821adc6fb0cf50c8603c8a0080ff0e840f6407b807a010c92a89c080f3017c021807f00f2256403d811b021a46bc4dc88f70526239c4c2927f22822764b7f892a80f7017c03c8959235e23dc473927f25a2147203cc05f00f21e7c4af810d126e017c4af807b007a0104021807d1192240c14983791262) (ReplayFast.packedGroup 6 0x1dec66f463183b2052c653852b0c62391c07785e51caa396c2a68d1902061f7c70183192ad51f7e081814b033e065c6518d3f012604e43fc87ed243e1f8434e897d248e049a318c52b0f0a17742f085e319b638fc2a68d0f16b624643f68319243e37cc0cf8197193634dc2de80e72b2d076665387850e9217746b28d73195e35bc31881d901d603c46428d4d032a066c0cf83d91a4233246ab833d1aa2245c18c87df0fd62a4c295854d119a33d2318c44902822b943188cf495cb051c0a18d51198a33220ecc44903b233d42a6815b0b19076665e84491aca2b940ec84411aee32ce3bd938c83b301246598cc9033606442c68c851a4214ac9fd810b03b132ce02480370f5a1facb29858c95cb012465e8d650f0a05840af8d51199200dc572877b0b7a35dc23a844122ae1c246788d4c95cb01246b286b90d621e94678872915ca24641a7852b230e3522572c037062a0c6c18c8d451aae067c0cb83b5190a34845728cb31abd33c61e88cc3869a356a65ec449198616540b08d51046e08ec6a68cbd1aed337e224854d19bb056c2c94cdb8bc6390a662c77f29f1330e3bd877f1aee08ec6a84cbf806e00d4675819b194532f6391877b0f4932e6813833a996f1e143c385c3077a0f045784cb38872562a658c6af0d7e128a657cd730bbe35a2656c70905cd32a607587ad0fa655b2653c6b90d86132a64cc1cb06561d4264ac28d2c4d3236026804b1fcd31fe63f90870462412263fc233046e40f263ecc7d18fe08e4115906e98ff31f4832822f211131f6116823b046e41a263dcfe9045a4002631c319063a411262cd3d5018d14769ef851c98a305448d54c4782b62772622c23b2ced0a9611982a4883314c4a9f8fa908312b7e3f5953e85830b0411f821c90972d041df8ade8fcf597c1be87e710960e9249fd307006524b6281893e815b02b423d461d8b864cc44b143c387864b0c49683910c3900568c4851f001a00544aa40118872004234fc69f2e590d6e1ad85cc987f113427e4c3181c23b7a3ecc7d9241d30b612d860d0dce1b22610d165224e0c1c1de9434980f23948b28c3097d7072cb754be584ae0e848b04845a61e46ba228c3b725ca4c44948884508a20db417b4bd1809e262a5e3c44d27d523a62199564840b077c102414f821610fc0a78b2311d12ebe11d8037029a4f625c0c6b90d86133a5b1c03729d50c96313832508161d423e8c44109bd02d621883df016a105442a87d085870774161805308a2189c81395b912b255625adc103296d15f629881030af92d3e9e1824313a92cee0438c5096732b443644b31a0b242dc18d8f4096431c14aef4ac58e0a2b12533c3bd14cd2a7e5588a9f15752c6e58d85c716412ac62e185c515612766afe89d8960b10fc2c04af781ea0232572c62728592b762318701099d2b460f3826d004e0c4a567cc1b25fa2a92565c05304860232562c0db25312af62b39692956b29944114aa983c2082a538c94914e12a86284850315452a7e2e38ab289db13cc276808c95272a4c2e185c516c52a4e5b685c716c91cc6398827304f23a5a398c7311d0d29fe13c8a7d8c2e0ad253bc08501160bfa538d05104ea3a6a534c0db2905299e1e08a6e94c30ef41e08af294b751a410682ed059d296604580870b19295630b843d26d9294e1818b42856b0ad452983c51525294e55482b507720c1cb5a8abd078e29dc8d788f711ce49fc5508be509fe1a62526c39f030d249682790a706363cd215acaa9149a2b440868a9307560ad456287a3159e2fdc1e093c114ed0ad649289b3157a0ad40d48a7723d62a82526c9250f421e7c5628acf13661c2c55e8bf7156a0ef44e28a9294970c2c1034a458e0a44ea4f0c47113c1290e2ec89c89477194c90b41838622060c1c949e5a406279251bcb3b018d28c6044929c945b0924127833e94531b6c9479282943729fc1d08b4294330ecc8a64a118dea1bc459c4a0b84ea53f2205c45107ce102a503c3bd07822b624fcc24b048e0a6a4eac33b061608724dec10329e523a60a4857f11d201ea4bec0eb2ae9258e2e1879487030e7c1c046a181de1d9c3b187d925a91a7e350869f2e4d2556abb847727dd249e30687530ea1242e2e18798920b1b9c77e4901806e052c07687ac9133042c2978138912f037c91295be910306548a445a190fe22642e185030b3a1a8435285a10f3921fe47e88ef0b864d2a42ec6f50f3920fe22e944724fd20ce291876702460d7c19e482f813e031a40ec45509f91f76321917c8f23458c267446588ca0faa293c76d0a4d1aa637287870d92476413592e300650c8e01a8039007600dc78e8e6d09323c62140c39b07560ecc1da8281120a1aa44854281806a00e436e8281140e258a140d14111d620c4140832313251aa641983228ce33aa474586371d690a0601c803705011876188895a8a7b03e417f45278226584223fc67110f220ba23cc47910fa14f223cc03b006e387a191c039006e0e7cb95428190fa20c4b2d872f064509f601a803b08f21f744ea86db04fa2074518427d93f211b43ee89d50db611e413e8a610dfa00d401c803b006e1e4447688eb11520acc40c887d1062187423d847f0a4e387c52984d70d521cbc50c828106461754493897d099655e497247dd84fa298427487dd146220fc36e93e5124d20fe4fc827d14c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30c0d34cdf9a32337a7a9c36f06753d4603b80730b253d367ae8fe9069e40027a1c237241d3c5622984fc874f02445724321874e0c8478a90909cf73fe47dd8e7b188a1f2caba4f3788da118c2de4f3584ea3f7a471c49d27f2118c22788e307c6132a799cfad217e0d3c83f409d813a031a00fc6b5003d3cb6ad6849e9e5716a42de4f25893e066c6584f2382864bdc723ce471cce378478fc34d1fdd3c6e0248fa6893f1abc35f849e9e331abc35f84a69497292c19e493f8722060c49f4a4b94960ce278ac2af20cd04863a6874b02413c4612e868c9e1b22c419e4ca38092328a785c30b067d388e01d80351c450f9e22783e70aed3c260ad89189c573b2488b4e219c4238ac81c82352111399673290289e0f05841bc4f0581164fb2781c24d15ed0e9e1d383209e0352748724efb9f5a0d3485f4d9d82a23672151c6af0d820a8a77cc287052a1b22771c6af0d820a82699c6b325dd1ab6356971097fb197c32b8bfc828734cc0a140b5802651546558d631ac202d46414d379a6e3dea410caa92ac6249a14cc25910410a2614c82889dbf0e7c2e64edb85a61b1c2674ed5873e2a5a769c0371d97052c9074ec9887a10dc87e4df3829605446f94ec58296054479647178e2e3c2478683171e1d3afe79891a101413abe75f8eaf1e720c6c8284ec1876a0bdc1ed4ebf9d5e0c6418b8f1a9d5f411c796831d215138fe1da83ab1552183471f4ea9876a0f6a72ac3a91d523952737c037007600d47374e1fa8f64f2470f4d459a8a3aba651c04d19453aee8098ffd069a3d620a1c1431df2051c7864eb9a8fe3a6a56ac65f15a93a3e113822318f93a2e7478e8a9c4338ac7104e8f828a05447ba87091f15388e7118e8e9d6b1c1c307868b225935160768d449d5f351407880e91cf93aa607785e300ae483a736c037007200d47364ea7a70a4a2415a4dc780260a6c6458db71b8e29fc6bd4ea5a0361c2480943a988660ea26dfcdbf046608ec8314e9b9d3642cc7cd834f20ed301e15a8b77177e301c8a04e9b9d363e0c1a58f6e9d370d341aa906a9d2f0d341aa906c9d230d341aa8fe48a531ad42944e8b828a05447c14e87812a2b92090c12112ad3a0e07780e11db63b8c1a68ec09ceb184492b4da5832606346d24e6981de01240a2959f2485399e7a987091ec139967fa87092061373e0248dce9cc703bcb3c4e5581de073c3ff88010f7e07bc1d44e0f807603bc7074dd38092374a68cc0ed1a3130c60778c3095a32b443a8438f87560e3c0d24e039c063c4266fccdf1a31369638b8da49a67052c6994e4785b21c246f08f61069a406a71fd5630ea1337e0788cde9c6f0ed49c54e2b847208c411b8e1d209938a6a3d803103ba56a2713c091022a52e43fe82db2931388e75387091d49388670e8e1895532aa41058e1f8c261d4270ec22728fa31f270cc23304764102707c439287d382613982b49c073c2c3848f149be73c943848f329bc33fb4384900499d708cc18d8cea87ff00e430b843d07fd375e0be80329ba701340258f6c9b9f012c0238eba9b7f412411a90c89b0701246c14daf80a608fc04647178e2e0c6418d8fdc9b4b463478683171e11368e02392309a2f038468b4da18bc617948514d9b83fa00ca12dc6b504c6096c7b14d83808e3ae26b4c235045e40ca639c23b10b1198604895cc828705340a581431ea9196633486610cb231ca57bc04f15ed357eab080c69abb014c0464d5b848a092c19c4d5783960dc43c14d459a8a039c0778e909a8b39ec0758ff09a7f256c8b44cfb99f63b2406f8e7a9a7334e469f80eb01ca399269fce7d01be3b2a69cc0e701de03847344d37a10a0d34847412ba13e04ac84a4d3382a2051477d4d23a14a178c84d4d21809e03cc0464d19a6ee4dcc76a4d1782964d640e64cfb81ce0384733417f82fe13f2252c6b10d86129267bd37924b533c611b8ceb829a55741b44cdf81c63b2a66dc48f2a91332602a84450119331673a8f6514163d3265fc5e5160932f67e88eaf14164172657d1170bca446a653cf071e460d547a140b984ea02e2651c0471d7d29f613a8a7c9937038c0748e64990b5b143fd4c4d9e063d041aa8f1e8733110c1cc4b2586de1e92572d4ad019525f60a281531e0104ae026812a80cf052c0334919822e04fa42cc44329fd1fe60a881cd0f4a1ffc3af932a8fdf487c00280b08fdb03ec27e46318dc2507a1ddc6e70ea64552005c14b014231343f2800b10b20fe20ecc7850bba329c0ec86310fda17842f18cdb1c7e33840cd81910892057c2de858d193634dc23a852b0a9a0eec68787cb02161fbca5b47ed8c62076465387850bba391c67580ef0bca395472d844902be064465f819b29f234fc2de858d19461dec3bf84750a9a398c6f083bb00ae054462287ca8c63076465385dd0c621fe472385e50fda39523fcc5dd0bc2178c71f87ed88921f7e3bf92a28c6307643188de10bc6375a318c1d90bba18c43ef85e319b61fe40cf81970fd91fe609187850e9237cc19e831915251fb62f18c9b01ce1e142ee8cdb1a6e1fb459295748fdb052c91447df8c6207640a58037194e177472380ef0bca395472d84490fbe067c0cb8ca31a7e1fb43e5858b0b1a1dec0ad8e6300ae31123f6c69d12fa544471447df81de052c01b8e0306320734ab587ff000e040c6228d191cc6) (ReplayFast.packedGroup 6 0x82c39f874504a22f4414b44878e7e1d2c3a687370b6616f439f86bf0e961d143578565033a067c2d184b51ec1104e21981f482571c1c09587a487cf0cdc0bd8bd687530254243412b8ef604aa1d3c5e3039d0c4e8a285bc8503217c20b412b82562b420f7c8cd08261fc20f2c6bb0b79059e3fe904a8273042ca5b412b8146065c8a280a30796065c16f8b5107560ed41d98491033e35140ce87750efe16243ad85870a5616f423a812b0d621ae436186c519a224142518f310ff6200442f87eb10ea233409c81bb0a9a076432381e514c2248c167808d28d247a42bb816707ba392cab98e3a83cb0764708955f1c1504e668e8d0f0e1233f2095c47507560ed46a2875b0b0e1d7c09c81c52c76150c2a6876d0ea2558c711801f0942387418981e5059e04ac1d481ef19c2380c646814d241a39ec41d8ea50e120a941a5903683df37cc0e6920f0ffa01340258005243e02cc744412b9c4635141d38a6715ce30040e687fd1002487c0958cbd05b6238c9f8920c82730b7c1d58d450eb6161c29581bb0a7e15148cd814302720c8c73a85771c3a07bc1d48e471e4607340268049000a1ff47398fa1243e55da0f7cd451d7234dc08083e68273050c1da94691c7e31f46e98101050221b40e6920f0ff61ffc40087eb02722084220843303de425a3c7d3d310011246051819709ae1dd43ad87070736159c1d983cb076a0eac16f80f7095e12e406d9349097612fc24881c50916150c8aa8b390ea21e3c5308e1b0f2236e23c7cb2b0f1e23bc3db85e7196e562259cc74916712b9e73e8f351fe12b4638387a4955303840e7401181d60042243c0ef090d22f62f288bc93b7276c8a240b981d202e24c5c6d519ed25f60a98cbe854b053415248819102451244cc153113120961da8824920f3c0426848e388823b22421c2371c311bee0a5897c8ddf1134ad5422984523d2a327c6fd108512362ff848c84031a24100450f88d6241a094c03702511296073864e890b1bbc57342978d7e1adc37d8f6081470f5405141e1809a011c77640a3894a066438387a5094a143c71b84851e5a129428780f3009e16242c3808d0ef61dd43ad809b0bb6028c1e581c50a86153409e846323de4b2c26586b90ea2475c128829717d62aa40f089cc890b1c1c24287a48df7153426a44858e0e1294229877b29221fb43ba875b0b12121448380fb0bb6028c1e582df16a2071425d84b50136348406d8543027a089c1488033166a0ecc1da8ad11ade339c7128dc31cbe38d40a5843d009a1bea436cce11eb2399c1a78f1f0e123faa0f7c709194e3eac01b81ee90433bfc7d28f83175e3ec23b6ce75104115060268f1a8a1f028c28744a5894a028c2ed83cb07665ca2287c3cb05bd129605181a287cf050c75d81cd0ff61ff43f5921f296e33121d3ce0d20250b7e0e08549038d064e15680e381c6033c91682de81bb326c74a8ed7074e3fd2051c7070f4a03740d9876d0b121dec2c387071aca06b40c78143036a013c0b8819302ea3b0400c83b301463514252854107ce51a463e8dd311c64b147378e651caa38ac90743e79a8a050c1f38e6d1c3a39947978f690ffe3dbc7c487091df512961d98565094a1d447b48f6f0e123ae2252c4a503b2330c72195791a2a38747348e2481471c1c6b280dd035a063c0a180a3036606d4027852b1316089c25a85650a1e25b462683e726e23da443680ed1e5e3dbc3fd87ff0fd64f647d38b5b1e8931361138193031e050c11e81f91ba6587c7378cfb10da03b47b7920f189a10f421b8f911f4103760c780dc9c1b3cfc7068e9f2166047c82b40dd8796037270ece1d1c41037606e92370653176c26640dd8796176c22987072c12072491b8d650276153c2a185950ef64d2419484fd0fda020c06e8ac504461dec74783211dee0a047978f131cfe3b348009031204656fc0a693d90fad3cbe79881cd02a23cba77bc7fb0ffe1f4c0678edd1d6e3bdc5d78eec8713064c0bf4329822e13ac231808d09aa45a435c86b70ea20e248eb82510652558a001c003296d3e4646687eb1f171fec7984f599eb20d348094f89a1f64f648744f71869a0d2c7b8486d9eba21b41a6900091c74f449f186b111c53a467488f5c9db73b34ab78e7e9aa31c1476d4cf581c203b476b4cc399ea330c6a84f7fa09242e486390c90c2e28ba762d02f0c3e28ba6f0d1151d6611dc8854c019be63b12517d37f145d2ff65fe8c008a37474c8ed851a99df188c0ea4ce19bc23ff2668ccd119c21c246774f7b82a205147c34f6f9f6e43ec1a690c89ed34244843834d1ef9389e64d8ef5214a3acc863902f02a2389a62cc1451d0d2b465688c5895bb2b7424e4f1d9e7a3cbc18b8f1c9aef052c7974d658eea1e923fac7f51cfd301e772956f1d4524166b28d4d0e1235da100c20112092cae36686d30569059e603865302cd1e4659582db1edd127623193e30f221272602cf691e8d30066028c009eeb115ca32868a99f73df4843834f20cd326e64d8cfa9ee7114c24e4f6f856a194c5634e2d91620d02314c2050c521b22596cdbf241d2a16009943f1c1e10c47164a6d82c2163214cc2b514f229b414c8a8496572cb43298b2a9edb0c2c4e68a4a9ed342fc675905a904320842bb4f6583c60872682c4631a093d8639b874d0e9625927abd2731955326e0768c9a9a33)) (q (ReplayFast.packedGroup 6 0x51ac19d8283051e4f3c0e441e187a20f64b3692d901c60eec65f818d051a0a1c14a914d1d8a4dc49e78e2103c23bd488c80e1165907a6003805727d6111c51880a9178e12b425b817302e20f6417487a52cda504c1f5803304ba038cadc933f22f207a2071c7350e7a1e0a02bc007146216bc0718cbf0f4a0cac02b8615164a0634a4887ed123210bc223854108a205d47104451a14a40bc88c911d1e92442c7da80ed0a3e08e408191b4865728c422a881d0fda03dc0d58d330d5a0a6c26a81110266080c1958cd1084e145c4bf86b10ed5015e1ed87a5197e28c4b368399035634cc356829b10da044409981eb062a072c22887830ef251ac3ac829322fa31f402b8a2f0366514c9d78dcf007610f43d6920f0fa639fcab68ecc80af447402b86c487331d7c0c69491229a097c1e28e2084bf429488c90c71e92442c18c851f19e1038e13784b9096206dc25684b703624cf41ed86150f4a1dbc0c694910fda1d7c3be8647085e4bb4190825f01c60a247128d151c6a339c2be8e4e81c7038c8338f2721163df4500903c81c72cac071425f9dd23bcc7618eb70afa3bb2003c2f9000e32343cf81b702e206c40da86fd267a33dc388817904be461c267425fa7ae07744ad417986422c5c69b400789d20be437185af08fe159465f83cf0c2a001c3c3817904be0e444eb4007831a0f3c6ee87210e261e7c17c86e3000e1134b79957907ca4c4458088c51c42251c0d6911d214a40bc88c8f490ade3ed411c80ed073118560d581111ba5001e39082f90e0e09bc0c680c1000e3884277836b06da0232003d11d214a40bc88c910b1e9208e40a980ed088600ec28f82e7238620a400387e3024d159617c86e304de12e40db84ad096e06c40b8879f267a374c3908565053a343c1908b172056446c8508fb3028a35a4adb4565a7860a241908b171c9d11fe0ba85af28be06dc65f872105f21c1c13785650c2a4c447108e23218e4474852902f2232482411b844308fd15962d7945f036e32fc0b881af0c460be437181ab11960a8412e89a7026207fc27785648d8b431c88c910b007631ca311c2f90e0e09bc0c680c102c6188c71084ef0d8a234a311d0a5205e03b43114e2b82a6483a4fcc18d13f24662711d0c7223a1d8488c4e21a90a0e7c5494e1b846e1fe270cc4eb09ca0dda6eecddd21f130b6220844322211dce3828c2c8ed71dcc3b587509c2351ac0e04e0da7160702653d36b1c1a09dc6538e7e91b7063406081630119208e46d88229c1b3ac413b93691fe532be6579030980b44448818c050a3e3d1a68dcd1b1a45382e6358aad1a36486a6f9cdf31d2609e481d4e03a15641cc1a78f929be709dc1398e8494cb29943ca457d8a3e15f26eed0f30bc2405a6e9c1ab27ea0a6a1c3c6cf070d19c601a867104f931ce0aa8c729b8703ec04e4db9828e3d6a58bcb170ade15a458f4b17962e15b45854dad9462331409987ed0355361e53b93ea965b054c59641e78cca09b40f3833a943f15bc50f4d65889a111c1f54d37a1020d547d94d2387420e8c59f41e58dba079268ec6c9013e199268dc8fd0f6e23dc473878922b24d72687c2411ec933f684590e11d3a3b8411c939099f73a74adf8ee099ef43cc87685e5202d2cde57a810d166d1d96a08876499df2ed45c8948517862e7c37891de8ef3131c3bc4ce19eba408c298902a99a3457440e4cc5810a0224099896686e7239cb7e42939ef60a4c7ae437186e60dc2661d66d067532fe86d900d0bc2437a65ed0db201a179486b4c8d997a32342f085e3222132f6815902f0bbe40a265bcff504e63f8227dc4fb09f2023252ac23514a9329e2f28eac991b44542f2911898b303847434c4d989a3f4c7798c591f6531360a985e51f9e3a1c7784c0181f620ba4fbc71313ed2fae37191fc97af178c87c49c5879227121ffc01307fe23246c34baf89f603fa5adc10d171d188e7a490a5218e40bc798862324112d4690480ed19dd2ce66ee8dad069e3452341c75d0d052cae11c8231045640da53dc31b04ea29ea573c3c50389290600983ed018a3c6234fc5c30a061a7a4fbc71b0d9127be6918ff493a327dc90449238dba248a4d5c45708a61ca2491c257135524167a090172a5a3e72471c64f2716231637e84d490db21b47fa80e91cfd21b607680e71d291bfe16686ff0436085c94c486982be5af241dc44f1ee52086009843d086238e23c8c47709b91db64f78a4107ee27420c2c6bf030a22ba362c1ff01191b0e2d4878a8a0f141cae046bb809e015426646b98dfa590a2b2c4f50119128637096c886e30dc40464491884a193a243c53711390e165c78a8f176e1eac5a141e58daa0ad2051c0a3076a0eac3cf8487070a028cb3281e517490e160518385090f2f0cb5d8ac8870b028cb328ba52e260d264d98bba83cb0e6c5cb81e51776170c1a441e583ca4522182c257060a0e1415b429780260fb4a788d751c923294acc8d1a82571b3c4628bc881470f5c051819702560a5c38387370c1e1abc05195ad092244b404b94f107aa004c01d873f0d7e1d2c3a684870a921514a5a8e8b0766387490744918ef63dd2243c5b305bf168c2de42978146065c14b812b0796028cad682df009e12e42434297825621a43838453014606241ea80510a92056c0ce83b3076a0a5c2cd860f0c26089214bc60d0c26) (q (ReplayFast.packedGroup 6 0x64e062848f01f604c4046814304920cec3a784651161050e24a80e327aa347413681e304a1041e00381a701f612dc25883c7037e0ee42df83cf07a20a4c0a187ed0f4a207404580e3282659b4083933f1eba4004111834f1fd1050e14984d70e42041c7df85eb1eba3b3467087b710fe2b6a083cca319ea07343fd87ff0fa61fac07f8ae526ea00047e18fd30faa3f6207fcec71de63b0c7768057821654fa020cef10bca3b32003c5af000e015c23a8041197e32340f081ef205e44640a98143031a03fc0d68115020e3bd20a1c1ab035e54f42478495032605ac1ed81e9028507be54f8175074252120f4cf49205e446472d90c722160af418c851f1a2e3bd20f0cc8d197e11d40f0818d03d237740f780fd0e4e0f643d2820502ea13942048e20840b3ed41a690c683df021464641e981fe0f3c1e88293051e09dc558811d205d078664681ab018654f424781e11bba323427484e5010a1e941ec8163011a36bc0548977048a3dc47bf41e1991a06ac65f83cf02c60f441e7848f018613a427287a5011a1d7c1cc80dd04be0e2c7104193a8be05ae0ac891882872cec48c40dda29a44bc3a18d568083015c23a8007036e05c40d881b500823b6cb5185e5019e3ab4ab78ef0819f11d40a18edb2d46054c0f481cd0ff61f4cb5787a5180e06ac27584e5010a386420480cf01b9050e74e956f1dc1033eb578133010e2cec1538205019e39ac13c8ed081bb054c141404188c606d40d8817102e606dc0ba85bf031a030c06e819302d61e943af81ef07b2058c02084110986050c2178a77089610742228421195e3c34294897724be0b5c602820f03c218f46d2926916fd050e0a1816319ee02346d78227048a09346e78323195e3a447418c2d241d01060a1816319ee34146518a7705fe36bc1138245049a0c8c6578e911d063cbc9078ef7088201020f7c7a519ee32f49b583db19be09cc59283770efa1ddc12e8405289e11420b5c4630dfa18c4267916303de118c37e84cf0c6233dc65e936b07b612840b58273185e19141b6942d206a0d547b3419399ee118c14c87a503260f640b18a671a0a1c144b4841d085e11142258f0d0a5225dc52d82b51df6078430f42998dfa18c45c4803306ea07be1ec816307750376061818d08c606d40d881b702ea16fc25884b709d21394a4880850532037479e8ee121b640348698f9501c210d429881ee8533021427284e908c60b6426b87a507b2058c054808d12d236bc4bb82451ab6192c5338e0b16620a62204c131015202341228cc2840b51a410295a28777118c37e863105f63324267437587b60dd453386ff0f49037626b87a507b2058c054808d12d236bc4bb8d5b0c96284468d8794810b13a41ed8e190f49015e0ba8057000e32346e180ff197e16bc04281b3035a12d46ee80dd04ee0a3c39382c70a66361a147d0a5214217847fa40dd956244647da910f0a620ef4546408580ae001c6468dc3035632fc2d7946b01fe07241e783d10526021413b80dc81ff3acc75885e11cfd02164368ab1205e431c8528e2713a1015e00385af02ea06dc0b881b1036a015c67b80851a7203fc1ec8293051e35bc80090291cfe3b6c8158ecd1b0610fc3fa80352ada1f5c6548c45046631ec65782c31fc103fe67b8cbd07b603fc653837527c2299c7588ef3054e10221bac37506ee299c6a8870508424a620bcc145039902162d781b7000e015c67b8cbd036a06c40b8817302ea0634b13809d26d60f6c66f8085010609740bc8b250f4a1dbc3be8777032609cc1dd95791c52114665b85e520b50eee6a883218746281a0bcd36b19ee1bf43cf93e104e60c840bc8a692da2461c394417982f22c5ca9b82ad006607747684321a6d633dc6a884cf02f22c5c4ad81dd055a3b4212ed02b1de61bec0e682ad1909096e131870505a5015e0da81b1036e05d40b28dc3096212dc02b83d901fa12dc2588171036e517c6d687a5178e4fac6c3881d2cda504c071808b19864cfc8be825b2b45015e0d583db194609743d2876f06ea1df4323929904460c8402b8287850e39fc7fa827720190a1e143832b82a605147d94287993603740e687fb0fa633ec06782771cd509761ed815d19361c1c27784f50e42254c8cc864b059a19c41908227048e33f402b8c771be6054c06e920f04e609dc21a8e8080af29cc5339308800f001c02b8c8d0f4a05d40db81b1036a4cf467b825d050e0f6414782f5a0020d347ae428f852634e40e687fb0fa60a3c2f28efa851f3ac4ab68ef2850f18541ed425d99ee09bc0c6819305ea0f6414688db067210bc77d81e11b4a281a0f0ce830bca3cbc8618fb30f1e417a0c9ccf726d60f6c66f877d195e08e40f081931d99078611c86fb039a56dc40082ad105632b477840578b5e015c06281ab03c20a1c65f817528d60f446ee83d92602031423a826f0392118c27284b509760bdc0a081311c420a3c6b99003205a3d7c81295b90a6209747f14295a05e0a3e08e8eb2850f015c0f080fd018a06ac23a826f097206dc0d884e505ee27e40a08c071db60a0e08e8e99069a39da08ec11d2671097618b884a83d3039c0708e6a83c303140d581110dd24724699861504c2097425383db006606dc0d983e302dd015e00385af1462015c5e393eb015210bc22381e90f4a0f641e8966d01c607840d581110266) (ReplayFast.packedGroup 6 0x40340e888011056054c99e826f0e0e0be484580ed16a2077c171823114c22c4a071ce21205e44640a981d10ffe222c07187a50ebe16049198443086a442c88e910f098e19d48b140e383a2200441587ff1116054c137870705f242940768b5103be0b8c03582390b021be43b240c797560e7c5b24085860e294a006c0070bb2003404281a528d616b406380d3099206fc262814f14c21e1ca0292612616060c3a1874f255e04cc19a8225010e0f6c69b82ff0f3e033e19b8c750f722c4460540c7810a0694a35800d000e07041e280c7019e094412f40cfa1b640340a980ce818f02140d2946b03820f4406340cfa01a3b840708298818f02140d2946b052607041e285ad034e003400380cf0f4a01ec66f80f3053212f4261825f062a031c23a8d1904ba05cc0e887fb0fa6038c3fc806b046e201484d40e39f864dd476e40c783820f141498cdf0532097c18a80f30f4a16b4abc81b702e6031c0478ae51dae386c76e40c7818e020c071417399be0a4c814902b1f7e407c8008ecd1fea360c21f803b046e4bd2071c1d10ff61f4c071819302e506de57983a114e9064e0e887ff11161d7c9e186651b9e3ccc59c86c9160a10fc3758693100a587431084791d1e50fa0b9c1d10ffe222c3af8cc313aa19446e78f33160a10fc45e8693100a1bcc8ee847905ba54ba071cfd326ea3bca067c3c503dd021600685d9000e05d40db81b1036a078453082a7010a033c06e828705e61e941b7825f21b640340a9819281bb0ef454840cf8bb200340ba81b7036206d404281ab000e078453082a702e605c414983db05e60bb417887a5019e064c12f80dd0262127456e8421011903761ed82f105da0bcc3829639011a07a425e894d083a038c06e8cc283d32c8440b86c708d626642038cb92b45064e8068e9d112e3b82067c5d9036206d40068175036e021400381e114c20f6c17987a505e21c140b98171095a033c9f5881d198a038ca098cc31aca03766cd8192810b001c0f08a6102e605c40c6828f010a0b6407c89ad05e611d40f4833301ba0ddc12f842f21b640344f890d683d3059426b8e1918ea07a2042c70505a60b343638263048200cc1108427164202146e1428f87b6058c4d682f312d213943d280dd04be3e541a690ac83c3433c87990171f3a3b9412f815303a2038418a87fd15ca1f84048803d1d4606347a0400d800e4cf400681a5034e45bca3580c501822984199879f029e07040f0813107a20dbc1498315267a45bc530814f00f6337c07984bd098655e41478cc3169e25346e78f331e9a089c3fc8e0f2171053e25c81bf098a43b47e590f31f3a43a4298814e83c3001c99e800d034a51ac0e083d10bb2001c99e800d034a51ac0e0916f034e0ccc3cf807b19be0f3c0d380c5034a51ac00382930532078467742999f923b84743900c83c30e7c0f08b652d8e2db2147d3c316720a22079c28f01e640a48158f5d19c2053a03dd491096201ea006c175036e06c40da8a6121e6405c7ce8ee502a607440708ae50ff6003404887eb1d4654fc0c680c521d224147a0851f21cd0a3e0798fbe8507401c86688bd219503761b78a1901ba3db212ec463099e111412e93a706ee038a12fc25f074648d212fcb4507422a0212ed3a7093651d468e8efc84a30dbc199420598ea2e7c1d08aa683df1e7c19941e9982a302c8ff8c230b4a1bc42b141e1973e0e7c5ac41df8f8e03b43b840ff829203fa0c9c2452b72453c81382ff03be568a0a1c7b9183901ee079807a81ff05547aa409b82a205147c240078136001ca3581a48083010477940f3865603fa03dcfbf20563d746709023203e042c4898fa900f5026e00380f301360f440e2409b800e03cc0e280f3079e001c0d381430136323407d8cbf034a16bc25a84bb095e2b9c30d828f052615040f080c70a96238c27287a5032638848179119218e015c88580ed046e54aa0f0c0f3079e0a4c0038ae7197e069c2d7826f03c235bc7df902f20563d746709023051238840858435067654fc45887f107ba22220f0c3cf01da07343fd88010fd620ac02b8e210bc20c54861823724121c1c3fc40579fae44647da8057221d050e00380f30385041e01d920e81e7001c0d385bf020e07042d584b901ae13242608cf701e60f640a1962703c20b1c69b8e9b0bca0bd20f0c3d9034a18c43cf86e105f61c8c0f08d3727c22c5c37c8c650f29078616093c322f227540189535232610142bb41439df2044e7218d6f0bca393a079c107000e070425c8cf70992131406b81a701e616ac0d283db02ba07a406381430f4a2c943bb876f0efa191c9768d37026607846b7811283d3001c08381c10b5612e426284c907b633dc65e81a701e606948b781e90f4a1dbc3be864725da34dc0f08fbf19c239941be8bb083d31e7c388949b0cfa4bb469b83c1162d07862f28fad06aa41fa0a1c631185e1282083c007037e0f1c08383cf07a24dac66f8c4d1f7e40a48158f5d20023b3421f8237069e4dd47f487d727863dac01c8fe0820f041c27284e9000e069c062862d096e12b425883c7037e0f141e783d10f4a0a4c0a1808701fe35bc9ea8f651e9903fe67a81cd0ff61f4c3f580ff15ca4dd40068fd31f9a54fc7a74143852603ec046822702862b2c7a68cf5039a1fec3ff87d30fd603fc572937500023f0c7e987cf1f99)))) (q (q (ReplayFast.packedGroup 6 0x19c66aa81531bed005630f875f002637dc6f88c91002a335a325d18919c9191e0098df719ae534c696463f8c2a1d7c009803b241a50fc4468d670b5e48ca311cd47045a353a2c3c587243a08c46be4149907a05222c4c58926c6359a310c04d008e32ea30fc013087210ec71e4615aa0a544a2f5c75f002639347208ce5002a327a2d7c01307da50922d6c75f0026385466c94d31a5d16ae72c8e410bc635b22d2cd431aaa320c53f8d748903124c24042eb8d6e1abc175458982aa054c6a74587a43a36ca0a4cd67029233ca2c0c04b009233e22bfd44929b915f6118822b1af113f603b807109f915de1448d1c8acb0cdc0bd94be8ac7162c003453b8c6e2872294c33702f647fc99440298d6e1abc014426180ee01d4348414784c2353c0a38cf284c305140a88cfe843b4f0c785821c8117155ca3540298a9226ac66e402180520084013826113ad0226044808b06f1145e218843b1c5d03fe4c58b36813703fc04d8db91ffd141e7828f0689d70a6c58182a08993375c49f44c7a85e1d9a261c3c1077a2be2260cf571a9512f61de8aec897708ec11a9042896f3a5c7b88f86895b12b40a88d76895b40040a68f12830b06144db89da880f05745d143e5a1aa101c1f244a780aa0f8c4c4449d8e0e40748e18d4d1a9627da0b7d45d127e0e54212816e893723642ad44958026339469d94d31c9911fe19b817b13d227b420e400380921fec3ff87eb00061efa1f4c3e916e911ce2ef8ff288e311cc2389113087a4402210c04d008e10847758ecf1dce297c7774473887e11ca07fc15301fd11e653c810d150d11ce21c8441221111c621d8443220911ae2c48587011904b60968a7114cd11467de85e51f8d11166318f17062e3ca21f8c3f12155108602680471db1107621f863e881310fc2bf44078bc2177c80443f19e760c6c829438d8bb211b4a1b86fd052a0da43a5838d0d910b8650189ff05c10fa60868b4287cb43642f2900e87bb0efc2838914877714242e0931e873315b446f438b956e2c74b838bb086ef0f1414a4369809e0154462418b8bb2062a1aec21307821bd4303830306d2233c45688350a6a0d721bad1af16310da637c83c106064c34ba5418b831625c44cd4355821a30ea195c10d1839096612c83bf27350c3638084210cfe59ba182c1c91232071a17fc9890d1905660ac940685eb15ac29d42e3821a317216ed1eb15d90b5e0868c12859b04345f442c7840631b215ec3c10a350a66380961a80b711cc238805b00650a560c5945d13910a4e3288844851f4cf4579428d838212e40e24287878e5812131c3c5261505ae0e3816b0391085e10b82cc84bb00dc9738916829f00d411b8277029d094600983ed196107a611b82392161029605281e8840b1c9c61f41ef974e15b45cd41e997a615bc5f441e183c215bc2b48b6a83c32d542b68b60829f03c40a784d92385077e39b873f0f0505ce074823702e506de22683e4832702546e8417384ee1f24331414f81e208dc470412da1e2415c8658e9f14fe438a079c2772a19033e07e87251039031e35687108183325414680291f3102962b6856917bd01ee3c2846d1e222faa034c0f91df220ba02bc0e701de3aaa006c0971b0a522466083e9193d001e003801307da27cc0068019034a069c02b8069093e21bc5be895713fa04bc030825f1bee35546f68d0307e234b202bc0130076183c30980c1017635b4726895713fa025c0a9843b025a344c349955b0a62089c7198221129a0322006c00713e6003400983ed1bfa00640d281a700ae01a4437895713fa04bc7108e5900260fb424f84b90c6207041e8807a80d34e2c6b68e4d1a76330404b81531d0d015e05d8d6d1c9a255c4fe80972952054c0e681011a262df43fd8adf1c6500364f58007800e003402b81a528d62b9a02bc175000f001c0348057034a029486d900d1f9207443fd87eb113251ac7ca40a5800e015c0529485018e0e8463a8a9f0f3e4cf406740a580d20292071c30d0679015e006805721bd0296006967e80af029403481a5001a001c12f8315040a1d7c1b7902f2232431c0a981d10ff61ffc3f5883906d208b411d946b210644748c38056814b038c003800d00d259fc05240e380d200348178007034a07443fd87eb2232469c0e181c500ae0ee425a911517ee22f2034c17702ca01a4071948516ba2a7a071c00d21be001c03480e3062a0034102875f06de40bc88c90c703a2054c3ff883906d208b411d823321064474830918722fa4acc81340e3800e01a412f817702ca0034071948515260c1454f40e384be437a034c06902ee003400380a5267a0ccc3cf80cfa90a2c6c1df8bf7186d031e60585c71829029618a902f2232054c0e880cf0ffe1d7c1b78839104a431c1b4822d0466420c9e1906080d305c41378177001a01a423a80c5035604cc0a082951c42403408e8e9c80d305dc006800700d205ec0528e2121b640340a981d10ffe222c06390d32af22b5c86891a708763e542978108818f14b421a857e814b31d40b8826f21be40bc88c80c70f3e02940a9910b0a3e3d24099818d14623acc6f0811c814b55e488785311f6a06b40d7816b099a2f1c1ed406982ee003400380e321be521454990db201a054c0e887ff111603cc3d2875f00d21604919897d0a5e434486b80a5178e06bc0b583da81e7) (ReplayFast.packedGroup 6 0x2ca55875f03321252005c0150b12077c009803b0e9a002c0ae80b7125631842408087044e090c12485ad0676469c09994af0b0204045be8517241a1fc40758cf3057e359a075c107002502de360874d02ba0e5c005801503be004c1f686bf0c1a1abc30980b7065a112c07591b70986128c37d82a516e20cec1e89525007e358c68f926b08ee0df459e403f80260fb435f86af09463734325803f06fa09e411994bb15110a9637d80130c3e09bc1528d671ac6347c6b0950d01260f7c3e5895510a215a4ab942a584de1bec2c4809724521bfa0a7c621114a11a2075c6c10e9a05741cb800b002a16240ef87a10c1a184c0cd80eb16e20cec12f867e81d71e8400a800b02ba02dc0cd81df0e464f9c2c48d9f025e257c45280eb00c6188c13786c10e9a0e5c0eb87fd07a20ba490f8a610dfe324a075c01503be02dc196844b0e464f9c005815d0336367c097895f114a11a4137861f0b12004c0a78d63190603aca77414f802a077c05b832d08961c8c9f3800b02ba066c6cf812f12be229423480130b1200ec04b8a84816f187c360874d02ba002c00a858903be18343578613054a46dc26182a10df62dc419d8587007e358c6a7926b1a864ccc6a58909029d00fe30f803f234e02da261c19b00150c5e116822b1b650a9600a815d0d8a187c005858903be1e8400983ed0d821d3430686af0c263c940cd82a116e20cec2c3868d123a273c4b9922726820c5c945415d833a002a05bcd0d0bca3442005c01503be002c05b8481034102de0ae801503be1d3419e94a529ee1b041cb87a10ebe0a941e880b72a4a46dc08f8d1f0b5e0df459f411f812e047a152c01503be1c8c16c874d067a5294a7b86510b121e843af826f054a049466385af1a9e33ac6a141258c3e004c01d809729ae37343258105024a1f943f0880d098608cca8e44c38f361eea152c60f16f255a45bd415d8c3e00540ef874d067a5294a7b87a10d8a161c094815d12e618fa094cd67198e347c2d7812882bb1b1408fd4d70cd6373205bc6c10e9a0e5c12f8646801700542c481df0f42004c3a6800b125631842408227049228b42d680b7023e359c6638d1f0b5e523421d812992d604a208fc1df0c1e18349098cd108ea24ac1248227002600ec08f84dd097212c43108724823f180c2f08ce31bb2362c08f8c9c816f00540ef82430f421adc36083ab07960b3c261400b802a077c0cf842d07ae002a008c09729ae4e746e6400b802a1d3419f858900261b0435786c5053e161c05b86fb0016358c2d780108017004c1f6800b29ae373432594bb08ee54ec6de87e50f9a282a05bc6c500260fb435f86af0946187c3d0860d0c7e27b448e8a3f139e1eac4b9400b8b0e187c3af801329ae3734325800b0a3e3764a9d94030549005600a815d0d6219d405b861881b3145c0a480611c9a363472e8d131c6603643f8953e816f0054a71801307da18340cc877d0e6a0f6405b82919a864e1499982b4816f183c3098675002a06643be80b728da04bc14894df29c64924009803b07da025c72e94511c56393205bc7a1002a02dc0118779a34e1daea5780068e6b1b040cc94e30d5e540233ac015016e066ca71819d0efa18341ec8dc718be1694a24849b029219d224dc10f093519d62d6867489371cfc3a5805128d6257c25a849a8ceb004c01d8734865f321c6f48c88816f0054a71815d0f42004c1f6860d0c1e184c308832f031e0444b19831528da19d424f94ab031a1db4019808f1c82363464f8dfd1b5611dc05b4675802a0644197c0150ed619d4a5581a7065e1dc68d38149002635b47208d3b193e11dcace46758ed60054a7180130c1a1df433a86fb033a46dc15185a529c229fc3254675802a538c3b5877d0f4206742d2809705461b043a683970c3e0dbca24879f07b2097c52386710ce9169615180130c1a16923b5c7710ed635b23b8c61f002a538c3d080130076183404b877d0ed652ac7268d8d1cba054c11a8617147e50fa3b5c19b0029192e6c585e51b11005632580151ad9192e1ec877d002a192c0ca801307da1b0430686af032e0a841238ea68aff004c3068c911b0229f4703401587b2185400a864b012e1df4009803b0afe51244c28735a95e160439a43698d7e184c30885bd1e560da44c447658c2618442de84fd13111cd65be87258a2e483a325c64b07aa0692325c0150f420f540d084930b7a1d2c9ca44dd802633a47298d3d09ba32822d6c0971a9603a464144dd8a3e1372261ca610b5900563d0801307da187c00a849f2956130c2f5c5eb002618343b6875f150604043258e4c898700543af8494802b1e8426180150e27536c388cf2b032a094200ac36f00260fb435f860d0d5e065c0ca84a3002a367c3b689fb04bd0b7e00983ed0d7e1abc16f44c387b2130a37fc01329f6543469a46fbaa4e320a261c61f0c2a004c01d86b70d821d3430692db0d8a1df41b7944907aa0f3ca4794dd072e0b3c37d91b72a4a130c89694d729c237349078ebf06fa24ec4d746fb8f42291c31f424780260fb43578613048e3d8a362c0971ac603c46a546b186de58ca356c0130c1a271c4f183f7142d145e28b80128d1b004c01d87bb287e487c6b18d1f2b1a320a33fc01307da35549458c912b3a34b233ec5d128d519d6009803b03ae50fc3fe857d243e322c6de869d1a51)) (q (ReplayFast.packedGroup 6 0x1026204823b045e3652204cde3045a36c2083c019234e00940cd8191020e0a361e8828c857f004c7038c911a5a10f42524107804a0054a9885812726002c3bd9249028e018405181070b4908f60098df119221a746964019814608f400c81a4847b028c012800b047a123424982778032068211ec015004a57c405194f700161dec00983ed0d821abc307861329e208f424f81a5135a06ac698826f204236342568dab00c21d5211ec01307da1afc357823d0946005401295f101461e8400586b70d821e7c45a80bd0ae6522c35f8a59164214f211ec7a10e7e1d2c3a686130c221cdc2de89890bb216ca05ec0bd02bb0654090411d8bf20c4a012c0a30e9a009408e801502ba0cf419d801307da18343098a4110de04bc103807512ad057608e80250c1a184c0ae8a4104150576005877b014608f408ec0250146002c00983ed0d6e1b043a686af0c26057424982a1002a1dec08e833d067606447b18075025e257c4ab84b50972294208ec00b0ef6028c00a86c10d5e00940ae8493054211d400983ed0c1a184c39b820b1c3a16946e3857f057e469c0a3811d016e012402384e329690476009843d194a09dc08e42bf8f3e00940ae8493014616b400a800b0ef6004c1f687371c3a184c36086af0542183410594f7034216e42d281110bf2135c2b383db0772092415f83890bce2ad444f8b73117e2d7a1c4c73f0e9616fc5498c2500310afe009803b0c1a2d649cf8b76817332946768d911b6202e413b93bb2a11057601280a300260fb43a6815d057e3c9419e42bf82ba0094128800b0f020afc0628246857f028c00983ed0e9a3c941a0415d804a0944306861302ba0314105415d802a028c01282bf29ee057215fc01307da3c920aec01307da005439b800b0ef6387435786b70e5217ec05180250ebe16e41ed83b9049205745b98b5f13662dea0aec01307da53c4362803b225a36740ae42498c1a183c4bc8a33130108f636086af053a004c1f6860d1bfa370472e8d8d221a3822104c01300760e22012c0a3004a002c3bf87a10ef61d34104823d04920cec3cf84530d8218343578613097e1fb4041911e8493004c01d83ed0e6e38748d380611ada3974689843d2ab508f6051800b0ef61dfc3a6833d0f3e114c30684bf0fda020c46e820d057e37f2104c0a3004a002c3bf877b0ebe004c01d83ed0d8a53c4104823d062a092499a94dd0902069c6c284088903004c01d938b0813537c1c4cd6d1b3a376a124c6c504de35b46e08ddb226e317c1738151265908f6104800b0ef6004c1f694f10d8a00943bf803b0e6e38748d38d6d2ab6344a104c00b0ef6028c012877f0e9a1834309833d0492082c104823d04de3b8c00983ed0e6e1d3419e8e1d29e21b1401d81a51a62051c2c08dc1226e470a124c0a300161abc0128248865b004c01d8097022246d48e18cce804b1e84012800b0f3e16f425f8765228a45b20efc74d0c1a0cec2c38dc7234e15fc4a48709052d0096005877b00260fb4051877f0f421b043578613004a06440cd85bd0542077c7b1914514b1077e3a687370e961cfc2d9949d00260fb4a7886c500760cec2c385a5234e051ca5a920e831f004c01d818e804b028c3a6800b0efe0cf43d0873f0e96183430986110e6e16f40ef820b0412009477180bb14b2262409085490b65077e00580a30f4216f435786c1053a077c44085bd014609e436181a083bf313c0ef8278857f004c3068e5d1b1a29fc64f42a584e609dc64342798c2618442de8989034109260d586c1053a077e9c58906816f025c0a380ea814702dc30786110016028c5e78013007635b47198097009a10c43bf877b1bb62e5472e40b7833a02da051c583014502de1eb819f0b5a183c308800b016e17e40518bcf0ef62084229801500260fb430686130e6e46cc1da8e1d04163a9c088858d02b652d4075419980260fb439f874b0e8a18343098737232e387a0c7c111241d02de1eb801307da1afc35785a3033e1b1405b860f0c22002c39b80150bf6028c5e7860d0c2646cc1da8e1d04163a9c0c7804d1c724614a1e89d2831f0444083c01307da53c4083415d9baa36cc3848de28223052c0a88cd2816f1dec00540158efe002e00983ed0c1a1e8400a81df0b12002c05b81111b0a05740cc892b031e127ca55876d031a255c69c808f1ada390464f94bd2aed06663a6808704920cecb19418f816e0644005415d816e063c00540b7801600540ef87a100260fb435780b702ba0664a55892b2426115403a808302fe34c43b54199802a077c0058199125601d400c4199816e002c3d0871282bb02dc005801503be1e8400983ed0d5e065c0ae94aa816f002c00a81df0f421d3405b833d294a53dc4ba8018816f002c00a87a1032e077c00983ed0d5e02dc0aec92b242611540418388816f004c1f6861f093e17aa005c01503be1e843a6800b016e24ac03a824903320cec3bc815c83331e8400a81df001602dc495921300260fb4357808308aa05fc0cc815d802a077c05b892b0492002c3af80131c9a376c6c68ce50a3e33aa05bc00b002a077c30686130c3e52ac0ae832d0896053c05b81a726c235b46ed8d8d012e31420aec7a10026183400594ab07da127c3b680150b121d7c36280b71c9a35b472081d7000e1ffc295888b081102de05b83b3001652ac3b881a2816f) (q (ReplayFast.packedGroup 6 0x44012800b0112019c05c802901ea02dc77180bb02b902de3a6860d0c2602dc10540f58022009400580b900521abc35b80671356022400983ed01ea495413c40f5a93a52d40308821032a03d40a38587031e35546638d1f04ba353a07ac00b02c2176c2c940b9801600943d240a38e220682044c067004a00440cf819700161cfc35b874b0e9a1d143578737025a1ca401484b912c9019e012800b0022115c979869080230094005801307da1e94008819524aa0da2008c6af0d6e019c00580250022028c3d287290962145c00983ed0e6e1d3419e8e1d0c1a184c0d0849301124e2c105842129ee02e46b38cc71aea18ac6a140b9812e063a044c5bf004a002c00880a30f4a068435786b700ce1ca424985bd07b60ee429484b10a2e1c1c00983ed0e6e1d3419e8e1d0c2a183413791bf01760d0c4ab8469020212e4afb85d50112004c01d83ed296645cc19640a380ce185400880250016004c1f686b70d821d3430686af0c1e184c05181951e561c4415085ad08ea12c425c8247184e0d046e3857f079e4954169821f23ce02e41ff86d712760e8c15a40a380ce1854008802503420f3c05184b10926145c613812d020e091ca47826f062a521ca6e80f51aaa331c1468d1e820f1c1c36086af053a4e2c46191e701ea352c68f8d59032632aa07ac615002600ec04b920e8147009400586af0d6e019c05140899ace130458b40678c2a0044012800b00260fb43a682e50c3e1b143888089067a5294a7b8587020e312c09294f50c96019c6e68273020a45cc4b587c08113002c3068025002227cc1e782e50c2a1d343098089062a0d045b8833304de46dc03380f52a490226005860f0c1a0224aa840f58fce047c68f4011804a004c1f6860d0c2600440cf85ad016212c41da83b307aa082c753801307da1cdc70e80f5296a06ec310412d80161e9207ac517031d02c600586b70d5e028e39487a48023009400582e50c3e0b7c2cb85a9033e10b46a2861507aa161c08380a30df6019c3258011023e0c6c91340a3801631d44f6868c80cf535c66340258bfa17ec2dd861f0bba002c009860d0c1e0094033819d0322028c09083d90162358c64185a51a3e35d423b935b01262ff4137887081631624090861f0bba1d3404b81d70ffa0f4490f88070cfe03d49ad833b234e0704452840901621a3207ac26f1b3e1bfc18a8c8119260df41d240f38b4a004c1f6860d251619c407a89d3057d028e033819d13e6064401285bb0bba002c3069571014603cc6418d551a3e3ad46a581731a9d03ce2c486c10d5e0a84362861f03ae1ff490f823d01e64cd463e868d009632246c986631a4903ce2c486af0d6e1ca436082a10d8a187c005801307da18343098737234e082c70e829702fe1a3436b81df073e243a051c6af0d6e55c439486c10542177400983ed0c1a538c6e38ea7014617c41e781c52892469c1678315025a07443fe921f101203cc197417f8c3e002c3068149052e1a344608a5c825315f44fa8d7a80cf009403382768243002caf5406787ae019a058c00b002618340258db11b2a35e452f8da680cf065c30a80250c3e177400983ed0c1a184c36283b3076a082c1ea95710f46161c75380b500ce075c002917328521ff490f80b3016209d49a041078e9a0cfca46812880cf004c02c8e4919da32943c88d4080b3002c306860f17b20162012c5dd0016004c3a6860d0c1e184c0cf819b004a541c9b083410f460f64a7b86d71cae35d467680970a3e019a012c5bb0be21774ab887a3004a4e2c26840258d8a066c30a8195033e187c36086af04de02ec14e89570242521c08080c9004a041c0dc83da820f066c0cf83cf291e0c54083817f2a16331c146c7e71ab105fe009803b287e18e40258ccc820f355431c8cd6804b1b1430a861f002600ec01294df287d02de123833c816b004c01d8097287d028e128800b00260fb4306860f251603d47038bfd17fd0166005860d0c1e39c2012c4c10c2a187c005860d1d6a16bc1708d4a8047342c356400d801a380200ac74d067a367c128801307da36dc66b8d8119224a2c53d8dca801b004c3068e61194229fc6c7400b802600ec3a6860d0c26002c0518025002a1dec006807700a20114029805500e601840a384091042008c19d936126b609bc05a848d0bfe11d44708059192d02d601280150e9a028c011833b26b609bc306861326c2002c3bd800d00a6102402a8821008a014402780b70169008e0518025002a002c3bd800d00a6102402a8821002600ec022805100c2051c3dd87e10046006207ac0131b02185c703401980aa014c028874d0c1a183caf8833f29ee25ec4c182c5294e378c70389bd19d90036005877b002a0094051801300760fb43a6860d0c2600640af80f5020e0cec9b0824526b615c413794f1034e36146b68e5d1bb633040068d3902a208ec6d141078d5e03d400580190f42009400983ed020e114c07e848d0e4e05fc0c6886f13fa0a32083c02501ea006400593930ef6005400983ed29e200ec8d380611ada344c6df955a81eb002c00c815f0f421dec00a80250146159c009803b07da1cfc3a586c10e9a183c39b8191072e066c083833b120609149ad895f0ae2229407a94f104a211ac4ee85bd28d6053c2d98061028e16fc3cf83d105d2341c5088a610f2a23f43db85e9241e) (ReplayFast.packedGroup 6 0x225429d400d986a000e00685ff00050046005860f0c1a2ff45ff95b31805000e004800d0bba183c3088d6d1c82025c0088e5d0bea53945e785730a56344c0a281cf028a004c21c8097001618343078801000621d432c84e08023004c0048e410872025c2ee800b00761834307868b08ae1c1caa886911bb6089c12181511b56012c91e400d8f460032007c00b0c1a183ca64400d801a00242ee801300761cfc3a58d6d1c9a025c21d8153001e17dc0088b7d096a111c2af84f31982055c0468047044e50fa008c0091cb2002c307860d0d163974726873f0e96156c719852d1015003e004800b0c1e18343458e5d1ada39340a98013087600342ee83ed093e180446085bf0cfa344c0078049082202d432c822f0c7a31c2007c0090016183c306868b1cba1cfc3a58561112a539a006c00b0c1e183434580090026393472e8ce50a3e0162004c009001a002c03980770b2a00340058015001e006400480510292002c130805510420184029804500ea004c01d86c10c1a1abc30994dd0022066c1508207241e1692008c00d00320024008801500a2052400587a50046310c79540238012014c005826129ba0154410805100c201cc038804500ea01dc009803b07da1afc36081a10926483c6af826f09390066004800b04c201d40cf819907ae014c0058261249201440a4805510420184022801300760fb4360860d0d5e0a7c9078ea6802b0024006800b04c201d400983ed0d6e1b043a6860d0d5e184c00a80230e5200640cd81911e4a0e5c17c83d907a2081c01f40198d5e1adc005800904c2008c3948015001a01440a4801100aa20840308053008a004c01d87110342032490687e507b20062011c00d02590056004800d001609841eb80b08023002c130805500a6014439f874b0c1a183c6128f511a16289c5098a17143a1954a919454801b002402a805100161cfc3a585bb0be2309450a802280130034012800b001e00240cd80a2801f1c9c3d2400d801e002400880250016004c01d83ed0e7e1d2c360874d0c1a1abc30986110e6e16b40ce8191054216cc0518dbb016e0034a718f630416409c1ed8589044e0c5409785bd0066257c23a808f096a208423487bb037200a43df921f0ffe02cca4a81d70bc23272006c6c10d5e0a84005860d00ce371c006857f054a0ad400a833702f62a9a05bc00f0146002c17240a38e9a1cdc3a580110e7e00240c885b3004a09442de4029802600ec7308ddf10b2394a00ac0132a4617849c3400f83360026007827707ae0022007c009033e065400a8727004a0044004860d0c264d840cf8195001e005401494f70e9a1cdc3a5873f0b660d0400586bf0b7a312c05e94db0ae6238a014c3d900110056306861326c204843a6834100160f64a7b86d71aea33b46a080970cd5003e012874d0e6e1d2c008873f032a16cc0cf86c1001218343099361116a16f2004c01300761b0430686af002a028c05c82a10b5a02dc0338dc70afe0a9415a8009087a1d5c01486170e0e321c66582e70296209c3f794b280130a940098d9119da32949af82310012052c5b183f5001d02e63a687370e96004439f81950b66005401286b70d5e02e4555872881471afc008874b2dd20054012812d094216f200ac011004a002c309861105ca028c07981a113121d34309860d0d821abc1508b7106820684005860f0d161c1c009803b01d60054a7b858707b60e241dc8d711b8a39143988249022210e4a5940f381460044012873f0e961b043a6860d0c261cdc0ca85b301e62dc48e485bc81e7028c3a683410022002c17280eb29ee1d3439b874b00221cfc0ca85b3004a002c2de8c4b017a22eca6d40eb80161834307955108965392051c00b05ca004401286bf0e965ba416f40118022028c01287270259028e07a89f30022009400983ed020e0484051819b03223c94075939326b604c448182f70b7a257c005801307da1754262858b08b103ae00983ed004a004407a89f3020e028c79281910336048400583d1007e0c4c2c5403f854616943a6833b007e381c25d80f2807f097c37d803f2a49028e09080a32be246cca7b83d10016004c1f695e7032a03aca4e814f023e1b5c179924123ce4bc4030818f2929047e7038d751bc636446768d41012e0444119825c81d757c4a7b801307da183409280eb236e54941be811f270a2d1a092c00b0e9a57c419e94f71895041e1ec801081eb0f5c00840eb9b9a347a055c0fd08a6261a044c16117a100a6005860d0c1e0ad4ad98ad515a50046008802500161adc357802929f226ac3d240298022066c2d680290d821abc150819113e60094005860d0c26022405884b10a2e02ac2c487a50e0e03ac105812f0972257a075c6c10d5e0a84009803b07da18346e385870afe0a9415a91c3009a42ea055c025002200a40cd89f3011202c42d6860d29c6019c6e38c5f0962309c28b8191033603ac24d81488113002c306860f0d161c8436086af03360a84309860d16e2183c32881910e9a02ac2c4833b0b0e022402583db07722eb412485cd12524e0c52b40ab8016183c30686af0d82066c150861316e2064435f95510896309c07a8089029227f40dd80aa81eb184c3068b71299e04a2044c61f0b5a004c01d87bb0d1a487c8db86fb28761bfa033c6c10d5e0a7400983ed0c1a0a42014c19d0023))))) (q (q (q (ReplayFast.packedGroup 6 0x1bf4a4842a380964a5a006c52d00190a863fe8f30853f153c2a180d8853b1154565429782960ea2148c5e521890a362f185e121790a2638091f1016e47a47b242818bde077a13dc065039d09e68be81dd235259ba13bc2ad2995082611f820882f70cdc0bd824684eb286c1d1839f151d09ce22993be84c3077c300425d8bf61dfcb5e42598dba0adc40d827a84a30144936424991d621f447682b31152140c36d83f726aa46f42f695c726a2148411a8441149d091e1248b0f048e2e7c8d788f711ce05d423e916f16b245045534249848e30f45cf4247848e2d641248c230de22fd45f288f7154e239c128927104b109461248c2317ea23dc4738b0f04a209669688c1e84a309246118bf511f61414378837b06662f94553824716b24c441638651264109263cf837b0665091e1cf91ff281e308447241078eb6041a11ecb9f0a062ed2110c50d13c222ba10fc0290c01082e105821f169a05d41e283ab110a480c54d8aff0dba006a10fc47d04172e3416683bd17ee1e7c5f340678616019a104d3c313a9081e8c095be840b1af435a85bb284251d42e99286807f449c01f41fb92b61bdc01941df8f4600a20ebcd2306fd0746b8181c481471b7436d8a9c80cf07ec19d402980ce00a42db80450f4201c2033c029008a58f4472912717ea16dc0e881d70146134c3d080671779028eb1e88e5224e028c5fb41d7ac7a239489386f10b6e075c5fa83c72c7a239489388eb0d5616dc5d485010f6a16fcb0280db0bfa1e8409a85c9177a104417a41d781461e5a0e8c7a1033101162dd85f1036d00fe1df91d2805316ec2f881b700521e8408d8b11166600fc0868b9703ae2ec201fc11b021a00fa014c5bb0be217f40db80450f4200a40e841d7abca166a014d63d11ca449c47596c717ee2fd4b0b8b99171a134c01441d1ad8e58f4472912711d62fdc5fa91af128e00a45758aef075a10ac9a48b371d7a19e433b813b13b1011637885dd0f420744022810d17ca4cf455741d183a2067c5ef41d1a8ce0b720dbc17515ce0eac1e2916f04c65a3a010c0212c7901164c98ba717161bc43d880451736134c2e6419f821a2e2a0cec81f165100765c58b4b003a2bf20ccc32b1739065e328865706b1064e599811a831f2e2c5cc856b171905fe1718bb680431c0c4764003800600820acc00302b101a6001806880f7000c03d415d800632620aac003136d053e0018c008293000c2bb4147800618a20a1c003280d04b600182888253000c1e1412580060b0a090c0030649047e001882e8233000c293411180061aa2083c0031419029e00180a681eb000c9c440f38006572204fc003013d03ae001958e81b3000c19a40c9800651c205ec003267502e60018118816f000c36440b580061d42059c36b06da13b2058c3551751028e1de91af15e101c6038811a812f0f7c20b408f914656d203fc391099101d60868b9680e304345dd403f807e2be2033d63d11ca449c475806180522fda022d63d11d6226c47688a70d9e4b1c45584852c4a5964025822b09b6011202cc45d0d9e58f441f92f911d901160aa841c807f47ac5cb402997ea5d242e640258df20962011c6f907b900663c3838c802b03f410240138bf236ea008c483036d003e90387b4801b054c349400b886a1062004c6dd00fd000e0048d6d001a000c0058015001e14ac7a8400f8016098402a882100a2018402980450012004c01d8d131b5638cc72e8145045e0f7c31b82810f5900360048d6d012e0034001800b00260fb4306860f0b162c1c979852b001e39742b28019011a27742298e331c8216ac02683df25e2344c0a28023093e0042011c04d0026002472e843d0076183c30984771226327c42f87ad04420322008c0130012397421e8d6d012e0fb435b860d0d5e184c0088729004a3d8c7bb802304de0bac64f94e3248210244704025802610f4004803b07da44346c683fb046a4aa2011c0090c1a06647bb81aa80330024307861302c2056c6ed8d13069e08846d5400f80164912006c01307da002400784750006002c307860d00321594a55800d0c2635b4726809702a6178472c84b11c660134011851f19ca2904437895713fa0404097820b01b1008e004801300b2232439382391b81003e00c800f0012000c005860f0c1a00642b28d6d1c9a1784009802316460fdc97089eb18b9008e00980090006002c307860d00321594a558d6d1c9a178472c84b11c660f7c0268153012e10f401d80590e4e370411c806d10aa213c1fe80230a564d3432a84168047006400480030016183c30685651ada39342f094b1112227ac0a1400f8012000c005860f0c1a1594a558d6d1c9a178472c84b11c6601340a98097002610f401d873f0e9600440078bfd014a1c9c28f8b230ac237046728a550472469c6c6831529c6082200cc00d00123972006c0090016004c1f6860d0c1e1a2c318800b05ca000c005800929560f9c30f860f0c1a18446b68e4d1c82025c0a9800d2afa112c905852b26fa55446d5831708fd003600480130006002c19b817b1ada39340a98e33001a15e4443885f2b410036001800b066e05ec00480130c1a307c1f78d6d1c9a054c7198f8f08ee327c44a8d312432224460a4003801a000c00a86b700aa1afc02785f309a90056684800b04c2015402980510012183c72e8dab1c66) (ReplayFast.packedGroup 6 0x305a1a0c37b033229345ab836f0682209455283a10f3e2b3a1a0c37b033229345ab836f060e0ef458686f9235e4e5c47d839b2362229c3cf83db18360b6410486cf0e1a471432882130532306219fc3c7235e2c3219ac5cf003b10ac00e433382b60b82197c5f10bfa17ec10f407baa5e398c387400f801e01ea011c00f0045000e00780028503003c1404261801e0982142c00f0509087e007821e8443003c11041fb801e07ea059c00f016500a6007802883bf003c0ef407f801e01fa071c00f01c502ae00780aa865b003c2b14185801e0612195c00f08d50bfe00782fe8317003c0c54329801e2712192c00f18a50c5e0078370800f003c003430d801e13ea17bc00f1e190bd60078e2c85d7003c49f42e7801e290a172c00f1a7d0b8e00784ec8223003c08842e1801e15c216fc00f10590b7600784d285a3003c34742cf801e526a166c00f13b50b260078892858f003c4e642c5801e26e2161c00f13410afe00789988523003c4ca40a9801e02a2146c00f12fd0a26007912084a3003c4b7421d801e25b210cc00f12d107be00782f68353003c47941a3801e2562094c00f233100ce0078032811b003c046409f9b42426203bcda1213901ce14682912181015602a90f50bca43ba02ac5e111ad014e8768bd7202d01467fb809f1fe1013e37e846d09a9003e0078053078e174cb04400f80a6013c02882190ba6068c0e18165057e014c2e996090772013c02881c302ca08640f784e700aa211c007893d11662642007c0530ba658241dc804f00a2070c0b281ef09e20154039800f0b3e257202ac0530ba6015403b407380aa16fc03985c700ef0b0c0b281752c1226741e39327128901ce2df804f00a201cc10c81c32c1205941e382be80e716fc0d1405380aa01dc094821d03520944094807700e607bc02984d7146a486c47e87b722b2279a128c1a925ba04a20d4c12900ee015450789b313c504a60948219135104a602a8a1300ee28ac2e3807300a629241de830710ba23e4b40824680ef013c02881770bb2070a039c05503de135c0bd812900e606a42e2825113ce142403b425182f601540948073035209444d98a3c84a307bc26b85c5143d06a602a81ef09ae278c50785030b8601de24385e680e7068c2df805502f604a40f784d700e613f42f38a65113a1be4893879907720a244b08a1f128101ce0f784e90f4901560f7825100aa01442ed855d00e601dc0d4805500a2176c2ae804f058a08640e19609132e05941e39327129d0b162ed804f00a208640e1960902ca0ee41e39309057d0b0e0278051038509462ff85f704a108762e285c3141d014e380805500a64c620f7c1ef0d7608742df89b48433013c02883c518dd07be10c81ef0d7616fc3cf833700aa013c62186d113be11b451e9207125e1e541dc86f90512258210ec055009e17641948a3914425b1c502421983de08643af87a484331aec10c8c4304390afe4d29327129508762df804f00a207040b2817702ea087436d927f11ca46948e789a5077a4ca2144c053009e5c6210ed313139508661e283b918861aec2df93290db604344c841ef8ba61aea0f0c3b52c8906a63c585948347013c0288a62825304a4504856d13c504a65918569144d03fe9b291b8816b14343c2875b124d028e0d392b70355007605a801d11aa056c9a4938d0ef64d2200ed3491966150c288874f0e724d2432891f104861d743809669123e02040a0926502c2057c09484cb264a31a4359895b0436077410e86330d2a1c8c38381dd26e2132c3598633099a116c2de8c7f0a82498419989ef003a0ed49eb401da716259c6a281a3073605940518b37252603fc36a83f507e60072051c6f90c3a028c0cc9263070904a693293490e421d1c39c934923e21c0434a8a3108c61b9426a80b705920a2205ad34908ae47c4121875d0e0259a42c284ed13b102be85790a90bc63fea03ec07d03dd027e2f1847280f7072c45880b480f35b748f8842b061a08646ae813b24c900fe21592b2804b4a9446f40238bf6077a001c6e30f0a000c03d401980322a1c0118b0916910066012803f0236008c5a4801916ea02bc4c687a3066e1b742e1812915d20f04994403f804a09bc0118b49131a05d49e08ae9235e0f0447d88f72362239c45c8b87078a279404f4025a382008e01183a1150e00645ba8079267a2ba41df80250b860cdc3d1811b2c7a00fc47240798df24cf4574402580322dd41688b60804700645ba81a9066e1e942e1802516a613a4231807915d2498c1df80230d3621fc397912a80f30cdc00c8b750b8602bc17983c72c0e5b44590820f0c8a104431e8b86804b00645ba81a9066e01e422e86db145200945b5859b15d106a63d1807902361b3c931948115d101e60b2801916ea01e419b85c311421eba03cc7a302361b3c9318ae900f258845a9407980322dd44248b608033006419b87a3023606a45a9898d0b6e263c03c8b4883530064a2c8336813f4b445c140198bba26340bb80190b7206a4a0687a50ac62d244e083b515d25c1c54340198bba1e945a980af013e00645a4409f82ee027c8a28b6a813f1b6c0bb85dd0a5617142ec8b6f0b16078427f927f1faa3944994966b11d501be04f806e850b036c2ed83c9050a0e4403f84251a7d0ad6313840b02b90a7e087829f027d049e28e8126854b)) (q (ReplayFast.packedGroup 6 0x346da8c79002a00046cc805f1bd600e40438237046237246bf81dd0c4a1f74090403998f2181c01b803904fa020c66a8d7f0c8600c415a8856810f013407681410c12181c90687ad1002217c20b852b28d63cc466a4083807200d46bf8cdb191d017e1f184b30c82020a000c22b000100560068db51aa603b40a08c7900d610d46f583e3096212cc3208dff0bc2020c6cc801500bd020eac181e3095602da02fc60b0c0e017a00bc00d1b6a354c07681410c16181c0418087044e005c702829d1b32000421a8deb096237fc2f081d50ff61f1402fc21505520aac6f281b91969005e11380ed0282110c0008d990482372419888632a89000607681410c16181c0008cb5037606e46ff8de50bc20aa410a8015902a0752000c04b0c16181c15582150f8a204c3d687d700020332006cd53001a017c6e4801728d6335400a8df506663c2411382451a5605146bf4015801a00546fd4099896a32d200ac5670916077c00a4017801a017c6e4844d011e37d400b85dd1bf6122c00a408f81fa056c19980a91b5e089c1228e051b3202646bf405f8496017a00bc00d0a56005c04784431c0a04ec054408f8ace050403fc10903be37ea00bc567001a1134016852b0282223c443888b101e213442f87ff0662381413d8cd5001a18243038017082e018c0738deb03ee323c1f18cdb1afd00b629580fd0282055c19280a9011a36bc6e48e05044e09146cc8d7f013237d43b08443011e0cc2006c0b9001a14ac6a98def1bea179421f80ef002f37d46a981411bf6077c349400d9aa637bc05c8df50bca03bc0a0860b0c1251ac66a8037001a32d4023802d0202045c6958095002d00b60068cb5008e51ac66a80371aa637bc05c8df50bca10fc07783d91b920504917814118f21f543df8e05046608b46bf81251b310036a358cd51aa637bc05c8df50bca10fc07783d91b9206e46f2802d001a06ec6f5826107c601fc06d8a60805b00dc01682c11b32012c1168eca849b182c304813f0202005a05ccd5307b237246f78c7902b6113c1a18e05049a3c0c1448cb501f2323c1a2813f017216421a2c6090a5615346f58661095255ca1a1c15b01de05043058609047611041a18d7f048a023457b80f9196a323c023803527f602440a987a7020204fa1a1c23b0072054c784946b1a5633540a2c3cd03ed026601c86070c0a05140a9809910cd00366fa8def0bca03bc0dd8dff04c2003202fc44d01fa017a19fc43b065107de3058605063607da198c6070c0a1d8411d84430cd90ca630486050a3e0ff2164c0ef074d08fe22993c682a715346f5804d0282051421b9592829703bc0768def1b6a08fc17041458c12181c295854d1bd610dc20b41419aa60514680814b19aa05446e481531bea050463c829e857b182c3028315066207dc6bf40798bb610ac16e95fd00f109a60c1807e843b1e1c079826904d605d427486fd0dc2176c10e864f03f651d4188813d24222e1492a42b988be11843d3421fa62e23aa0e9c2db057905f6135817d0729009610f80250396008457781d3051a2bcc2b68939126a0ca457c82c90f2a1a5c57682b90b6a287c1a386a085930ca457c828d15e6008457792dd05922bc210fc28d15e600842e28aee804b2b640108aef03a60a34579856d043e2bd401292d0843f074c1468af3067e2bc456c802115de15b4012927f228258f43c68aeb14de2be41cd821e867f2b640108aef03a60a3457985c1075e2bb2194c28d15e600843858aee8573074c0108aef0ad649fc15c88eb10ee2bd2146d68515e2008457796c715d9008657681d3051a2be4367878911ca449c01091d2851b0a343d18af2859323dc473927f15d64b443c6912515ea0e6c537821f85f20b220e9c21f15de074c1468af2843f2bec0e98af3043e2be457696c715e205dc194878d24fe0e6c5758525224a29ba194c5c511d62394355912722d6486c208835a843f074c3858af283a71e8457d402183a62bcc19f8af1068600842e641d3851a15bc57785010b8a26c447c86ab1136074a010c63506522bcc01086512caa5b1c577402192622bbc2e8801d0e0e087c26b86cf00410d0e28187070cae5d2449888c715de17441a18567043e135c1c343438c0e4a9c3b1835126f50cfeb428af286531a7c1a2892c851b2bb44d9891f15e102fe05f828c81771c0460440278056009c05d828c80e701cc7ff8ffd0bbe400a03ec5dd00f909660778638833f09645ef819f06aa2bf212cc7a1048e067c57e80a517ee1c2c4da83bd0416170c5c583290331067e43580a5814a1e8c5ee40a597ba1e7c5ef824704b22f6c37a819f17a602942e2833f2436196c32e88f911fa226c3db89bf138629942f480ef0fb1067e12c8bdb0dea091c48f81990b86258c98988f702ca239c8928a9922de067a12ccbdd04b20d0c3cf8bdf06aa04345c58175078a0eac175940508521a0a1aac10d187a2e2a1a1c79f17be2f4c5a587a3048e029496e819906862a64086917117150d0e012914084b32f743cf8bdf08fa067a12bc3a104ae09621a0c10d155d06660cc801b96122a9423e86dd00350cfe2e291b926ca486a00dcb57078a0eac44293c1154a006c5864199973a06643d0837b048e0d041e3833f03322c3447d88f7149a5c1c45388e716ae2a943cf8c1b06862f5496894272c6e305a1a1c29125a2) (q (ReplayFast.packedGroup 6 0x37ac25a8c59196901fe37e8c7901da03846da8cb50e3e12bc034406d8002340402481411e8612346da40158076000468080490282181c30280151b92354c077806d0ebe1dec702823b293d01b600286090c0a10e41fd8dfb08ee323c03681951a5501b621c801319aa354c07780151b920004680805f0b161774a3783611cd1017e0008d0101de1824303852b03ea48846f585e30a8a37fa00acd5302c237ec00a8e0508ae1e04244401581de05843048605000a10e41fd8477191e004c66a8dfb0076000468080490282181c32880150ebe527c113822f047208d46cc8db51afe03e44ee8278802b03bc0b080011a0201240a081951a560a843f095bd062a3cc43ff87bf044e0de2009c00500761824302815f0026381421e83fb1aa600546e4804d0002340402481410c0e18140558db5047203b40368879009719b43af8272802b354c3048605000a004c702843d07f611d401d807f1b6a012c2468dee8027057c01d801500be37bc0548db5002637246a9807f846e000468080ed2ab5018e0c88d2a8027017c6f78781002637ea02fc6050c12001400a804b07f501366f7804b88ee00e6647819b1bf500560358439086237bc6f5809902be02a46da84570002340400a860b0c0e03ec64780391b320aac10382148073191427a877b0a25005e0008d0102be00561678014800b354c0008d01002e37d401c8cd502be012c07680ef029636d46f78d9901560012025cd5310221ff400081791a01010e3048607082900e66a980171bea20443fe8f311aa6213c3f4885b101e0004680806301da039c0778db5191e37bc055803d1b920c546fd81f7092603046bf40179aa6213c3f480011a02005c66a81030a3e572a00bc03b10a6354c00b8d2b005b06446fd40178fd6000468080490c16182409c810b113214c43d38dff1bd602542628cb4802b2b2c006cd99000b0d3c6e440018002379c01d860b0c12354c0068cd5000a37fc0dd81b1196a34ac02380e1012a04143d38f8a800b005400285dd1aa631e42f185e11bde37d4229815b007100560068cd5000a17746a980011bce182430386050a5604f409d80151bfe178c2f08def1bea51e46f5804d0862025c430885f10220fec23a848d196636d47028239120100560068cd50002379c0a086050a9206c42aa8df51a5637ac28f8105024d00366a980011bce31e4303810f28d614ac0068dff0a9206ec0de81b1011615442aa8df5196a37946958deb0876038404a809710a21f5ca94890d2a8e0a9c6da8d99234e0364104400da8d614ac0ab810f000a17746a980011bce00ec0a08c790c0e178c2f08def1bea37ec22994790af6150c6f580d9234e32cc0cd804d0862025c6e4815d191e217c047884301ce1eb2002c0171a56001466a946b002a14ac0068dea800b005c69581ad196a00046f380051bea10ec6a98141065220443fe8aa8802f00046f380051bea10ec6a9801719aa147c19493df0141005e0008de7000a37d421d81410c0e51ac29580151bd6025c42f888700fd0056a358d53002a03b40778db51bde111c0164015a8d6154c2ac8d53028231e43058605234e0c540e5815d019235fc1938dc90466200c0ea40059aa600046f3803b0282056c00289191a5600546ff81bb196a011c0708095049900560ad80051aa600046f380151bd611242c680231bf500560a086090c0e10c46fd823f1bde2fbc16440059aa600046f386090c0e181429585490a9a37fc6f58431012e218442f88110ff60fec0068d2b000a37ea006c0011bce10c4303809710a2354c0a081ad27d232d2002c47502820594164811d1bdd00060068db5000237bc0788141000a00540d681af0362354c65a8de507ca0ab49128042802b00146fa800d1b6a00046f780f1028234ac00a8dff037606f46a98cb51bca1794912890c802b34ac00a8deb000237bc0028df50bbe16fc21f800d1b6a03c40a08d5304c2005c0dc8cb5052e025466a80cb28d61f5c295888b0211005e1f18de505d65c8c5304015800237bc0028df50bbe16fc21f81410c123e34296885f110e09840844005801a36d40008def01e231e40ad8d53002a34ac0028cd5021e51ac8d394790af615242a1829f02ba37ac6ff8dc91afe013421985e318a100560008def001a36d43048117035e3c240d694791bca14ac65a8deb055a55cc2548042800b00dc6a9844f02b600346da80011bde03c40a08015000a02540498cb5191e3484113920f086619ec6f54015820a354c01b844f02b600046f781410c16182400a8cb5037637fc16487fb0f4e01340258deb1b3219ec0698d5c802b00046f7800d1b6a050414b82771bfe06f46f240019aa600046fa815b089a31e400b85dd002a00e609f80eb19b900562ee8015001a36d407680011bea056c303854f1bf6122c12e96bd19665a843ba8e0503d2193413e8152802f00346da80ed000237d40ad814118f2182c302801719aa043ca35857b0a860a7c8d38dc9062a057411b81cf100635fa00bc0151bd601340068db501da00046fa815b028200dc0e787fb10be005c09f8919049a00bc69586ef0126323a00bc6090c0e14ac20d4015800237d40ad854d10c900062268017000200dc01a8cd5191e055c07d808c800300047028443001a36d411c8d5301da021c6f584b11bfe17840a084b5196a011ca1f40019aa6) (ReplayFast.packedGroup 6 0x85c04540a7ac76035405340fd8e721034b1793fe80f701ec6b540fb88ae058404640f98e2a1c7403440bd86de0f542ec80bc81ef29345d540f19e1e3cec2f28f38817b0f641e7876f0eee05dc14a8785038a071c05e8159020e22bca06956327ae4e2c0e8401d80320a2c00c80f1003a2d042b585012d8e0fa4b428b451236171450f806d00de03bcb1a86ab0c72040c29c401d81e203dc63a93990ba20fa400e85cd01f22cf496f962108f2281c91540f98db621248f591f502ca00841dc960281ef26cc48f83e8803b007419a91f1269204ec130824305c503c6086801880cb019478e40eda5724b42075c707013f0cbc23e83c50ba605d41d58ae7034a060c0ab813280ef11447e2403980721732028c05100ee178404f40e983623232073c5db03f5039610985cc81c3056c0a140df8a0229aa066c6f904aa07c436c860506060f043ce85a111f623e447f88a9266e22dc41b83d30d02485c89183e10d4e142c21e83f910a60ae410881da81970ef4ac2913f0f31030689392e90f8502ee591942a8173140c2848b5481530434547405580aa3fea053d5e924fa086c4dd40a18eb6088204cc9030589025e15f833a80ef01dc7fb4095825e0682049cb23012500f6380846d02aa244401e842705fd024e2e1869f0a0624b4180853706be0cf443d964a81230f0425e408f96b62fca045c13d0e0a0b94169854d0ab2099c128405b80b622ba043c5cf066a0982041c36d06d6023203fc5c5270101be47588f9226901b643d887d224e23ac89a406b81b6035c1364065a0aa412418e90ac80c705d40d3405f8eb245f2011c0230f490156808900a809b01343d1815f0352113c17d82e105fa277417c879f0b160f5c38a871d099a48445c086d10a1e151c29f811f08de003c051404d809a057c0cd81a9089e4952026c79f0f46162c0c883128097015480a8be120310126329851a808f23ac44d8398803b10ac00e8ebc80870d045454027876e009a01ec0a700dd00ee01880ba80730074a2040378bb605ba01ac147041900b60d181108053011c0b440178eea046200ac32b1799004625b8010802711144924011a0f612dc7ce834f216d003638380288017058418b8592800b1c1c5184001800234040068cd5020600446fa80051bce0054303800b0071004600a8011196a005c6f580011a02003466a86090c0e12e46ff8535083621543f988cc8023004464780011a02003466a8103005a012400940178022323c0008d01001a3354081802d002a012425a8cb50027037c048804c8023003466a80011a02005c42a87f3119a00540028de70dde00ac009848f089a103c2a586e7092e37ac00880011a0231e429585351bfe17cc152858b025a3bf200bc0051bce005424b8deb0dde00ac0098e05086e010a009c015000a379c2a5826f01f6003466a80011a024fdc6bf8013101a1f9401e831b1b9205841684013801a33543058605045250246cc89511b9100360028de7002a1134009815f001a323c24780fb0dde103c046802f2a86584400b9310801b00d40068db4806b00dc0028de7002a00d47028437007337ac9d88dfa806b004c0028de7002a113401a87db0072005a01ac03700ca00046808d53006a1fec0bc40398076005201ac015000a379c22680350026005c07b8cb50122203c01680011a02012430586090fa61e9cadf8101054e0aacb088d99057a2d3a01bc035002600b40028de7002a11340008d010092050401b87d3001a36d407487bd109a00e47028017007703dcab68cb4807300d4009815f002a181c302804a801b004c0af80051bce005422680011a0202ac07e8daf001900de01a802d0002340402481410f5a039c6a94035800a379c009815f002a089c1708db5046e08e41188dc91c0a35fc3138518802700540028de7000234046fa80351bf64ec46f58435002621546a987f30272018a01ac0150002340429785311bfe12c46f54015802a00b601b80350072335200acdef1aa603bc01d8df5000a379c0008d01028218240358dff0bc600b466a8103039e1fec3fe880110be1fac404887511d252dc6f5852b002900b6016805e80d701b40da805e802b0f8cabc8475100a59c40358e05279a55ec00a406d80be37bc0008d01196a00b466a810300da024464781951bf5017e69580870126323c04187e10fee354c0008d011bde00146f3803b1bea113c352872b1bf612640cd957919aa37ac050843300fe148402f853510f637fc8d291650bde1674536816d1b920d3439640878002340408580490c1618243d480838ffa354c0008d011bde03bc0bc407f8c12181c209403b8076354a036c0e500023404024804d8c1618245fd403b9bde1794077843f000a379c0008d010282073c3fd885f002637acabc84751009004e30486070a62105a002c6090c0a00140098df508760cfc1fd8cd5009a00140098df5067e33546fd8d53000234040c88d2b0216181c0058deb096a12c465a8dff0a5e4e3a009c0131aa500566e481f71afd004e00a8def002617e46fd4013802a37bc22980130fbe3722009cdfb0c121814002807f191e00ec23a83fb086237ac00a8def002633540008d010206020a01dc0e7002a37bc0008d0100263354081803b00da10c46f58083896a32d4aa9816680ff00546f78453007605040ca8189092634ac03f806d0862)))) (q (q (ReplayFast.packedGroup 6 0xbe417982fd07a202740bb85bd135a0f640498c8d009a047c05140938f3e16f40bd82f905e60f440da804d19ee32f44a38091021602e4049819d23d600e2089c04d0e3a044a090c5bd0659047e0d681208227044c08f412184120042066c3d705f24e2c066411d82f64f841d0807c821732f467b832114cd03f65038a67128e1c5c757836307465a72066c1b5034d02ae1e880ab28bd02ee17c82f30f3e0f4407e80b787ca012c00c810d016d02e61d08a66810f0d742e64019810e0e8c00c40879daa0062011c707004501161e093f0803701140ba87871612498423e83ab078a1cec18087430e9e0c3c188839505d6094c35e826b0316048400d817b0b7a00b404381a1093211940668ae702b20f6c16c80bb0b8602e205dc5c10175033623e83ab078a05d41ca825324c21d0c180873b16121e1c2df84c5038205641ed82d9017202ee284931f023902e608e88ed263e206428180b915422ee4606408782ea01141e292610e860c3c1d582eb072a09ac090847d0e760c4435e818b0b7a00b400d8c3d06022c24a35819b15ce49542df83ed02f60474475887d077605ec04380bb181a0e7458580cd154501a60348a36803705d402283c524c21d0c18783ab05d60e541358121187a062c36383110e9e1cec23e8b0900362b9c0e084c507d60fb41d583950d7a05ec2de8199005a047447588e510fa449c9468374803705d402283c524c21d0c18783ab05d60e541358121187a00ec112818b0e7611f45848787026a0564070946b28be0f6c3918f992b5e05ec00d810b0b7e047447588e50d56449c3d983748217012c03983c106962b8403f810a82435c8409d82512d7a143a08ec1e50f1103960728024823304ec0e2411184460042085cf21063241d2083c3a1124503fe0d08493034903f63cf87a302f503d62728bc481bf181406f40bf8e022fb2019c6e9259a02fc01940ed80da148a056c79324fd02061c095f28013002438380ed079e02b401181830f0e05d493081a50e861d3c06c400987360eac4a386f10012020401240ed8e0e09bc01180ad078a0f6c59d83c5030605d423e8133034902b64a38bf681031bcc36981ec80d702040438bb3149a308400c88e500d502060438bb3073e0e840408018810f11f40438b091571021e00c86dd0746099461e8b1e81032ae4043811b01020cdc197963d015a23941749127235e2c7a059c1eb186502b619b8c1307622894511963d01ea23b462488a9056602b40f080ff041646f41fb8c3304921c240f58c3b228e424c2e595f501f902b6b1e88e5224e0ec405983db0772474a040c11b18261b3c1d885dd0f1223b415980ed015a135c0838c490216082c37681eb28a60fb4b7f8080820f4b941019491053502b63678c130f1223b4159810701fe312414892e50406082c1f680ad053503fe07f820b02170fdc619847b03d65a5207fc0c523921bb400f81eb01fd041e26c820b0dd2031437682912d5607ac62480ff87da514a076c11b0d9e1e2447688a705b20ba458f86f30e1e166426b820b27ca02060408c3a810f2ae40768087182503b655c8c1305f21b8c1d880f518920b2c07680c50ca2082c3948c3303d64e8207ac3b105225d0410591eb163d03b61658365018a082a043c0ed010e3122076c7212621021e1d884d725a223b4159808709d2082a043c3f7186611ec0f58acc8103170c7bc8c1280d74b44624806b2dfa2ae2035c29124fe082a027c8e70f1900f655d914116d900e601e80390e0e013c5c8941d171e1c2c5fb820b0782044401286eb0309013e02785cd007a2e4c13887a11731013e01c8707007a013c9a491f1010e11543d092b0809f082c08396c7033d00e60358b99172e1bf401e8b930072082c0278b8f0f462e442e293950e82067c55f80ed0b99013e01c820b172e4b7408e403980d62e645cb803d1726176c48f8b8f023a210413884ff007100f601e8b99009e01ae3cf8b96809f00f45cc804f04161c2c3d08b90809f00f45cc87a11722067c4d9891f171d00f607a810b007a2e5c040806b009e1732035ca890dba4d24105886b004a03fc1dc870b00d503fe37891cc810300f45cb810b01ea19445fb8081016f0f04012408197ee0ee402785cd05ba082c03580ff136101ae06d8b912902174cb02830507663c24a35808103be259a027d63d268a2fda01ec03d0ca219cc34285cd108a00941798118807b042c54486dd0f462e4401e85cd0dea013c5c791cb12c5013e01e80f5039656bc0fe86df22aa1bf4085878508da02dc2ec806b009e458c253915082330f1c562403d8dbe1e8c5c8934904164b745c7878502320f0401285d9007904663d1810b15121b741058b91022f1714994410b81ea4c44088810b0b9a19cc5fb8b9681eb1d7c59e836302322a2407a8b970de2044426381172bad04461e0811081eb03d408ec7a31721046607a8b91167a1d7c8a083a311d620c444d831f2ba6237c0f586510ace04645cb86df2b5e18bc0c787330e7255e436541198ebe045e0cb818e81eb2cf41b185dd01ea2a248a088eb1136315c0cf40f5967a03d45cb811711f2226cae988df032e15b410540f5967a0d8c07a819e822f46bc088d33d004903d62ee89b318ae2e3c499878508da0f0407a8024821749c498882930049042605e8782820f5a145c741058d1207e477e41018432) (q (ReplayFast.packedGroup 6 0x49843a18311078a05d459a8031013e05d41e2915b000201041e28175166a05f41ca87a50d7a1e1c01b825101ce034c00b80ff1e2901060208ae314ea1bc458d86cf1795010602089b325ba2c2a020c70b163100c61618012805b1b34024402b8bba5212010c24f01f5000600080210ba60f140ba92610756071c59a8311072a035c0db85bb09ce0b1c1024001800200843d08192804300c40108001048e170c016804f11ee46bc90d802b162900b60008041174a00842e1839b005a46bc1428b14805b0e6c00083c50722060c01088f71142481c4738165014a4b441318395072630a435e873b0059010601085c3000201045568187073e2d7c3d788f7240e239c05292d1052230a2020c0210b860e840654031800200845888c10804300c40008021032500c60188021804206040094031800200c40c38ba4806300040188041073e2e92020c00116bd00c6010836f073600c4000817718222e941d083bd155a019c29282c3033e091c36d8116806300040cc85d706ee00045d28193149a00c45af402f8396175c3c28287059a244418580c880430664000c021000214042b485c5123603b495e806f22b21aac0778539020600bc1818638805f01bc06088d111ca4bfa000c02f123e0002018c17701410006000804108fa00c41d0804500e22b041b78825164e5c148f588f717e2239c14892d118b50116b4c802080830004010804113662dcc1d18b0915810106000802100620e7cb4c8b7280630d24010402f804200c4017830917620ef41838699006b13fc9ca402f800200842ee8b69073e004c5d84001800200bc5b480350612061c5d84035805e00c4010402f923e00ba000c02f123e00bc00080210bba0ed4009817708060e2a018c9b3187100be3c688e5224e46bc0188187005d00c64d9802080030004010878d11ca449c4758187060646bc4d988d109fe4e54017cbbb187a2c9a015c2dd18d5008601587a1013e0084086811a804300bca2c8bbb16222ec4969962125be17340109201152900be08d96851776140c5888bb100ea20fc8f581650b360a32015c02b178605ec0178b7b076600c459783bf006a3d4c180874f23d64c9cb5a8bf902ca4b5c62a403580562f0cb838ac90406319c96888e5224e5c12018c17b005e2dec1b7802b17865aec1de830715925ad434c82e9260249c462a84ff11e22fe40598c66805f00ac5268bc2805700ac0098c5480570eac281802f00561a62017d6c7078231041428b2e80570c049304013878a0eac00983db017a1e92014c0df11f1004e1e882e680235c1c9f0400f8f3e00ac00785bb0022162c2748f370dfa006c1eb86e108ea0be4179870707a2004c1ec87230506047470b90b5202a43ac87b80f302a2110415d8029029203bc3e8907903360c8c1518872805343ac75080570fa248fc08a40138056003c2dd879f0036004401485bf0b1613a479b86fd02f60f5c23a82f905e60bec38383d1128e011453386dd224a23b447588ef1032226c3db8013003a0e8c1ec872300aa00bc0da81bb098a01dc04d8031033600d40e687fb0fd60d8c1cc81391f0100d602b827f04aa2c5a018c02b001e0f5c0d08163093211640d4402f80aa00bc61880f1006215d42388df9006a0fc2018cf31100221d476984df06ce42a2009c011005613a400785bb1e6e1bf41eb83d10026133c01783d905f20bcc17d833d0412292c39187432a9e4c8a017c1911c21004e17c82f30f3e003c00d8a670dba251c01585bb002200a42c586fd02f60f5c16c80d7098a004c39e874907b21c8c19d82090c9207ac12b807d0b9a51146d486371c61004e1eb82f905e6004a014c79f0b1613a40bd83d705f20bcc93381d90176035c009c0f307b2079a008c02b09d21e7c007801b0b7605ec1eb82f905e60f442ed84910c9e499c0ec841f01ae03cc0d486650232064417a80b7003a535407e8012801f0f5c3cf87a3065a1e7c3d1817b009a0be417982fb05fa0f44008800f012606a2007c3d100561e7c3d1817b00220f64391945f005e18b402682f305f610bc211822300620594b9091a7014633dc65e8caf191a251c1be81bb0aa2155c01285cd0082003c157865d1a9200a46cb403185f60f44179802b0f3e1e8c0bd801107b2108c111945f005e18b402682f90062469c032818d013a028e4348630813b33dc65e8c8d017206ec2a88557004a010400782af1a4d019641d80e9034d00c617d83d105e60f642118110802300ac1e8802f0f3e1e8c0bd862d009a0be4018809d035204ec1ec801d00ca51a4008409d87a20be4179879f05f6108c27c83d9003a088c008809d0a92042a04ec05314ce251c1d18363015d00c61ec82f6805f1e7c01587a302f6013417c82f305f60bf41e8802f006210040d4832d012606940d5809d22860db419c80ab05bd027617c8f990f3e00741ec8064812704a40af813128be042a026c02b05f21e7c1e883ab07225a2493082690f463e6439d9463043a0cb2015c2f90f3e0f441eb804d0036018c134802b2c4d01363d183d705f20bf40268093013a259c0d085bd0b4e1e1407c409d81260134393879f0f4605ec1eb82f905fa02742eb85bd034e033438a8112813b024c3cf87a307ae17640904093809a1e8c1eb82f907a2071c0e2938b034e06842de8157021e247c09f404d8e4e1e7c3d1817b07ae) (ReplayFast.packedGroup 6 0x107c17782750a66033c0e5836f00bd00260048012802b002400a4017819a239200ad41d0025003606d8705078e176c4a181c9124203d4080808c80131e84002c0052c7a23948938009235e043401c4009ac7a23948938005002a19443da85bf23a60ee4475802d0012029c0304009801258f447291270f6a16fc8e983b90de22b4499e962129020a1c01a816528d63c2402c800d04a6031c522400980462b44b428005002a197c016817f002e1944b1e88e5224e474c1d983bd00120332011c017000a0054328963d11ca449c3da85bf23a60ee4475889b15a200b4b428199003a01841b180cd2c26029c0584017800a0054328963d11ca449c3da85bf23a60ee4475889b11da229c568802d2d0a1b3c1cd9431002e066400e839f1dbe46bc1b180392c26029c5d4401795a200b4b428005002a194432f8017262205fa00bc005002a197c328839b2c7a23948938ad1005a5a140bf80a90742002400b4015800a58f447291270f6a16fc475889b11da229c3788ad10d9e511400a955680130014b1e88e5224e474c1dc87b50b7e035447688a711d6226c367943115a200b42e69685133e268c0cc8009006a029c5d481f30046001433486672c7a23ac44d887d11da229c3788ad10bba1b3cb1a856b0a02584c0a6804500f62342004c1cb01321014162808302e2030c04a4005a8ce1b3c0028035005a002400987890e16239403591272e262ef42e187b4801300a40028035005a2a5cb108008805b03ac568400588ea00140188ad0800b00a454b8009078e11d43788ba72c7a23948d291270f2a00b4b428177000900b62df8bbd2cf6588a014c029006a47ac99e8038805358f447291272602005e8d78038802b159c0064013809a00bc0148015002e004c0bd82472d8e4b445d588ed114e4d24328838709ae01e2009c029002e17340168b45002602d2016c029002e00b454883b5002a194c378817b06de039c02e402d802a194c0148017005a009401d82d9007a2d141d9817b06de186a01ed141247628ea01dc6f123b900b600a86530de213da00bcc3d002e00f416d803b08fa032400a95db005a2de201ec03b187a005c5848015158e194c422403ba4c21d0c1e283ab04d230f401d402f802600a45da80c9009a474c47b88e708fa2c2401e402980260dec014803f01720cda014c2470a060c1c4418014802705ec017891f00260dec00a824700e2016c06e80291565016eb5d8012805f05ec8988035017a0054123805b005e4e5202dc3ed07ee5bfc01a402f89fe0d9493f865111d62af4a09401382f600bc0098070805f44c401a8015005e30cc123402f806a00bc00a81f1152247ac147402f802a2d141d9836f048e44c401a8365186619448f581eb1986009404b85d9005e29648b680aa802b00540bd403f821a2ed200ac015016e016c5848071010e00fc047891f016b1b3c526823d0b9a087c3c4408fa8ce2d12043c071010e2d141838bf511f22d9402d80b516da1e1423680df0ee64c3405f8b78810f03dc02d933d01be016c038808f017e56241cf808701ad02d6b63824680b7039403886cf0de203a412f80ed149a2f24ac4858f11d60ee453085bf00b600fc2e6823d262d016eb1d8753016a2f8c0bb805b2ac61acc0e38119020a18cc77e80d1051103b65408be5168903a6074807081cb01c40728a81149a2a44074c0c917ed039603886f10d9e2f940728b45019230f48e98ae311f6095416d81d323620ac432888b9041e0a645bc40e58de21b3c1d195890b1e0ee40648a612e3a521206fc501048d02de05b8070802b01c400a80b797ee03241de8bbe802b0dbc1d981cb01ca11f405b8a610c360bc4176801508fa02dc53080df077201c4378824701da5b1cb8e80e881db0ef45d540e995762f945da40e586de01c432883b30de20394073c3b907b60b648ee40e587661b3c28d82d9252a0f6a06fc36f0766080c988820106721a1c098808d03de119a026c07102f5000e0bb85d900050126024804d0105035e709802481572c046238286805300a48e9408f81922982034c2f700ee06840d781b302c602ac0464039802e009201ac039006a1e1c0ba83ab08fa2c241e2817d072a01c435a86bd0d8e000403481a6806305d41e280310ba206da01cc0350192208c2df81b7006b00e41de8bf70082067c01c83bd060e2fdc0388c7513661a6401a808e819b449c61091af0049017e3c1805f198500de0078036819739e41a78e8c819330f41e08016818f0f5c4d640c1821a039205dc1770b79001606d87050bb251cc9ca846d115e001428a813f038501b603786ab00da4af43d9891b22b218ec09b825881730ef405bcbf700e1011639783011065006e02284e715a1004e38380128003006c000400f801e0002001c003000102ce3688000815f031c00040ab975e0002052c30d0001028e35c800081431284000409f8c9e000204ecbc10001024eb14800080ef51840004075a4ce0002038c79f0001019e390800080cb1c6c00040578dfa000202ac6e30001013e3708000809b13d4000404989de0002022c4e9000101063d18000806f1ca40004017806e1e7c00b403782ea005c3c3800f078a0eac985916f003605f41ca81a500c60f6c35a86bd0d8e01a420384a0802f0f14b44801680630eac1ca926122b606dc140838f034e51ac70640178756))) (q (ReplayFast.packedGroup 5 0x2e002800f07b60eac038801d07363aa400380090026293403e85d92cce002c44d88df00d5002e002807100264b7400a80a907324a9415b4007800a007c00b83b500aa002400783db02d6002c1b5836d0042001c02b80030092034c01b894d013e16f2005c0050016003c00f8017076a0f6c1af80050012004c001933d001a00d493f802500560efc03f400d800a0ed402a8071001900960028071128e002400988eb11ca226c893871910960d4c012400b800a003c00f8017076a0f6c00480710026002c01485070096019c00180a10b7900b60048013005601fc89e8a9280530014007801f002e0ed41ed800902d6004c1b5836d004201240254021800a0024038800f05aa0082005c005001e007c00b83b507b600240388013000e014c16a850708a6002a00fc3ab019200b200bc01f002e05941d9839b02ee00140048071002600a400a80850152041c15b8b43008e2ea2014c0130b864c4a012ca4d0049005e00f839b038e036c00b878c803f001400783db000a0024038800f02d6007c16a8f0502c20086010808913ba028a00fc00902d6007c014946b035a03fcb464029803e07140028009000e01c400d80ba803f0014004807100ae007ca3980750241007e009804b07ca00141af800900e2036c5338947224a23ac08e93028013247c004400d8036007a004c013001a0024b4c8005005200240008071033a19bc00e810d002a46bc8f588f7006a239c14892d102fd0026002800d0002003c0048023800a01c4009803900462ef48d783c123d615bc47b8933006a237c47392d111ea449454740239366004a006c0050026000403881990b8600340218055076a00a40178091003a008c497806f073e00d441b8ba7003e0d8c1ab8067041e024c060400d8dba00140078009001900be002800100e2004c0148091121624bc47b803511ce0a449688c2b021a2e8200fc005001e027406280af09d6007a000c00500e2003c3c383ab00020f14930817507b60e540c187430e9e03641c7402d800a015c03880130f0e00041e28b0900c6014c032801b029d00a6002800f0011008e0098383121500565de96bb158500360cc8013001a03242d8400d833202442d84009878e036c2ed802903910016004870b000a003436780150f1223948938bf517ee03245d44005a26200d494a80090de21b3c00280ad0ca205dc4da85bf038a00343c293950e721d040708108801b4a54367800d0f1223948938bf717ea0f0401c400d8046003401a4023801211d426c85db01b65814011802984b6022a011c5db01b6250c99e8c3d123e00242ee80150de2001416c83d705da0bc410c812b0656) (q (ReplayFast.packedGroup 4 0x343b1927f22720cec091865111d64f0caa6887d0a46303a007c005000e0f2c0388009065a003c2dc80350db60ee4994400f800a001c1e783cb0016240c0388009065a162c00780130242013c1e3801104de009c06286ed006607fc9e1807700d204c4a358191014a023404d9649037e014403983e5046e032c5b381731f81004600383c700020ee43cc88f711ce004401191251515004600280710002004c1b983411366043400a400d800a00040048071002601f40088b168017001400383cb00e20024196800b006a16e41dc8001001a0f1c016400d800a01c4000801d000e0ee40048013001a020403e400d801600d40068005000201c400e800707960024196800b006a16e42c583cf001e004c00b81bf037a3cdc00d80a10166461c70181d704ea0ebc00c4017800a01c400e80090b16001c1e783cb21ba43141b1801880170004002807124fe239489386db003a001c1dc96c10f2e1a8c49b83c70071001e002800b08fa0ecc00385bf001201c4007801307b60d7c00b806b00de226c3b38c5705ae01f200bc00b062a001c2df801300da001c00992dd0bb20662005c00500160f54004807106be001c2df800f000200742ec8121014200343288017000a0024038801300de226c3b4806b25ba005200bc005001201c40098a4d00f9) (ReplayFast.packedGroup 1 0x28041000a00240388013000e0ee41e583cf065a002c000800f0b7e3cdc1e385c50b8601ac05885b92bba05dc0018933006a13fc3a7874101c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36353 : (runProg 6 (evenMask 217) (s36353,get4 s36353 0) p36353).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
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
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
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
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h27 h46 h58 h62 h63 h64 h78 h79 h91 h96 h103 h106 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s36353 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3472,(R (R Z7440 u46 46) u80 80),(R u1 Z4 1)⟩,⟨Z903,(R Z4574 u106 106),Z903,Z903⟩,⟨Z1739,Z5695,Z1739,Z1739⟩,⟨(R Z2502 u80 80),Z6558,(R Z2502 u80 80),(R Z2502 u80 80)⟩⟩,⟨⟨(R u68 Z168 68),Z3713,(R Z7623 u46 46),(R u68 Z168 68)⟩,⟨Z1101,Z5081,Z1101,Z1101⟩,⟨(R Z1950 u46 46),Z5966,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2703,Z6799,Z2703,Z2703⟩⟩,⟨⟨Z387,Z3954,Z7803,Z387⟩,⟨Z1235,Z5250,Z1235,Z1235⟩,⟨(R u57 Z2086 57),Z6193,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7048,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u78 Z635 78),Z4295,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1469 u61 61),Z5404,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2268,Z6362,Z2268,Z2268⟩,⟨Z3098,Z7238,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3539,(R Z7466 u80 80),(R u65 Z24 65)⟩,⟨(R Z967 u91 91),Z4608,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u103 Z1797 103),(R Z5769 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2599,Z6610,Z2599,Z2599⟩⟩,⟨⟨(R u65 Z208 65),Z3762,(R Z7678 u46 46),(R u65 Z208 65)⟩,⟨Z1126,Z5132,Z1126,Z1126⟩,⟨Z1972,Z6018,Z1972,Z1972⟩,⟨(R u53 Z2728 53),Z6851,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z436,Z4166,Z436,Z436⟩,⟨(R Z1311 u58 58),Z5285,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6236 u80 80),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u128 Z2902 128),Z7104,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4390,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u62 Z1509 62),(R Z5545 u106 106),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6418,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u128 (R u96 Z3309 96) 128),Z7265,(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3591,Z7510,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1004 68),Z4652,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1837 4),Z5798,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2647,(R Z6658 u46 46),Z2647,Z2647⟩⟩,⟨⟨(R u78 Z268 78),Z3823,Z7720,(R u78 Z268 78)⟩,⟨Z1161,Z5168,Z1161,Z1161⟩,⟨(R u103 Z2018 103),(R Z6086 u46 46),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2748 117),Z6911,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z546,(R Z4216 u106 106),Z546,Z546⟩,⟨Z1339,Z5331,Z1339,Z1339⟩,⟨Z2217,Z6286,Z2217,Z2217⟩,⟨(R u121 Z2937 121),(R Z7141 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R Z4474 u106 106),(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨(R u63 (R u27 Z1571 27) 63),Z5567,(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,⟨Z2402,(R Z6478 u46 46),Z2402,Z2402⟩,⟨Z3355,(R Z7304 u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3644,(R Z7561 u46 46),(R u4 Z152 4)⟩,⟨(R u117 Z1059 117),Z4693,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1891 53),Z5829,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2679,Z6702,Z2679,Z2679⟩⟩,⟨⟨(R u4 Z339 4),Z3866,(R Z7764 u46 46),(R u4 Z339 4)⟩,⟨Z1205,Z5200,Z1205,Z1205⟩,⟨(R Z2055 u39 39),Z6148,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2782 117),(R Z6997 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z592 68),Z4244,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u27 Z1396 27),(R Z5379 u106 106),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2239,(R Z6322 u80 80),Z2239,Z2239⟩,⟨Z3072,(R Z7200 u80 80),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z845 65),(R Z4554 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1677 1),Z5672,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2461,Z6524,Z2461,Z2461⟩,⟨Z3413,(R (R Z7407 u46 46) u80 80),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3489,(R Z7447 u80 80),(R u1 Z10 1)⟩,⟨Z914,(R Z4580 u106 106),Z914,Z914⟩,⟨Z1761,(R Z5753 u106 106),Z1761,Z1761⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6570,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z172 68),Z3726,Z7641,(R u68 Z172 68)⟩,⟨Z1108,Z5103,Z1108,Z1108⟩,⟨Z1959,Z5978,Z1959,Z1959⟩,⟨Z2707,Z6811,Z2707,Z2707⟩⟩,⟨⟨(R u1 Z396 1),Z4127,Z7810,(R u1 Z396 1)⟩,⟨(R u121 Z1268 121),Z5255,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),Z6202,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2878,(R Z7068 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u79 Z640 79),Z4302,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1479,Z5412,Z1479,Z1479⟩,⟨Z2278,Z6378,Z2278,Z2278⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),Z7245,(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3547,(R (R Z7475 u46 46) u80 80),(R u65 Z29 65)⟩,⟨(R u4 Z973 4),Z4622,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1805,(R Z5775 u106 106),Z1805,Z1805⟩,⟨Z2605,Z6620,Z2605,Z2605⟩⟩,⟨⟨(R u65 Z219 65),Z3780,Z7691,(R u65 Z219 65)⟩,⟨Z1134,(R Z5151 u106 106),Z1134,Z1134⟩,⟨Z1976,Z6034,Z1976,Z1976⟩,⟨(R u53 Z2735 53),(R Z6865 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z464,Z4171,Z464,Z464⟩,⟨Z1319,Z5289,Z1319,Z1319⟩,⟨(R (R Z2162 u46 46) u58 58),Z6246,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2908,Z7119,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z703 78),Z4396,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u96 Z1528 96),Z5551,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2325,Z6432,Z2325,Z2325⟩,⟨Z3319,Z7275,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3596,(R Z7518 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1012 68),Z4656,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1853 68),Z5804,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2661,Z6666,Z2661,Z2661⟩⟩,⟨⟨Z281,Z3829,(R Z7728 u46 46),Z281⟩,⟨Z1167,Z5174,Z1167,Z1167⟩,⟨(R u103 Z2023 103),(R Z6112 u80 80),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2752 117),(R Z6934 u80 80),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4223,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u27 Z1344 27),Z5337,(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2222,(R Z6300 u80 80),Z2222,Z2222⟩,⟨(R u121 Z2941 121),(R Z7167 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),Z4482,(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R u79 Z1593 79),Z5573,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2428,Z6493,Z2428,Z2428⟩,⟨Z3373,(R Z7358 u46 46),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3651,Z7576,(R u4 Z156 4)⟩,⟨(R u117 Z1067 117),Z4710,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1907 117),Z5840,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2684,Z6725,Z2684,Z2684⟩⟩,⟨⟨(R u4 Z346 4),Z3875,(R Z7778 u46 46),(R u4 Z346 4)⟩,⟨(R u96 Z1210 96),Z5205,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u103 Z2059 103),Z6158,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2789 117),(R Z7012 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4274 u106 106),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1420 u32 32),Z5386,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2243,(R Z6332 u80 80),Z2243,Z2243⟩,⟨(R (R Z3078 u58 58) u64 64),Z7212,(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨Z859,(R Z4561 u106 106),Z859,Z859⟩,⟨(R u65 Z1700 65),Z5677,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6538,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3420,(R (R Z7419 u46 46) u80 80),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3498,(R Z7451 u80 80),(R u1 Z14 1)⟩,⟨(R u27 Z928 27),Z4594,(R u27 Z928 27),(R u27 Z928 27)⟩,⟨Z1765,(R Z5757 u106 106),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6580,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z176 1),Z3733,(R Z7656 u46 46),(R u1 Z176 1)⟩,⟨Z1116,Z5108,Z1116,Z1116⟩,⟨Z1964,Z5990,Z1964,Z1964⟩,⟨Z2716,Z6823,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z418 65),Z4143,(R Z7833 u46 46),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R Z5271 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2125 121),Z6214,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2891,(R Z7076 u80 80),Z2891,Z2891⟩⟩,⟨⟨(R u78 Z685 78),Z4376,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1495,Z5525,Z1495,Z1495⟩,⟨(R Z2292 u106 106),Z6394,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),Z7251,(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3566,(R (R Z7484 u46 46) u80 80),(R u65 Z33 65)⟩,⟨(R u4 Z982 4),Z4629,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1822 4),(R Z5783 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2610,Z6636,Z2610,Z2610⟩⟩,⟨⟨(R Z249 u14 14),Z3789,Z7695,(R Z249 u14 14)⟩,⟨Z1151,Z5157,Z1151,Z1151⟩,⟨(R u103 Z2008 103),Z6054,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2739 117),(R Z6874 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z478 78),Z4190,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1328,Z5295,Z1328,Z1328⟩,⟨Z2198,Z6262,Z2198,Z2198⟩,⟨(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z7125,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨(R u79 Z744 79),Z4401,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u96 Z1537 96),Z5555,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2346,Z6442,Z2346,Z2346⟩,⟨Z3331,Z7281,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3620,Z7525,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1018,Z4664,Z1018,Z1018⟩,⟨(R u68 Z1860 68),Z5817,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2666,Z6677,Z2666,Z2666⟩⟩,⟨⟨(R u79 Z315 79),Z3837,(R Z7744 u46 46),(R u79 Z315 79)⟩,⟨Z1178,Z5180,Z1178,Z1178⟩,⟨(R u103 Z2027 103),Z6124,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2756 53),(R Z6955 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z563 4),Z4230,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u27 Z1352 27),Z5356,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2228,(R Z6308 u80 80),Z2228,Z2228⟩,⟨(R u121 Z2945 121),Z7185,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4488,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5581,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u79 Z2434 79),Z6502,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3380,Z7386,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3690,Z7588,(R u68 Z160 68)⟩,⟨Z1082,(R Z5063 u106 106),Z1082,Z1082⟩,⟨(R u117 Z1914 117),Z5853,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2692,Z6754,Z2692,Z2692⟩⟩,⟨⟨(R u4 Z353 4),Z3879,Z7785,(R u4 Z353 4)⟩,⟨(R u96 Z1216 96),Z5227,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u103 Z2064 103),Z6170,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u63 (R u53 Z2808 53) 63),(R Z7023 u46 46),(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4286,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1435,Z5392,Z1435,Z1435⟩,⟨Z2255,(R Z6338 u80 80),Z2255,Z2255⟩,⟨Z3086,(R Z7223 u46 46),Z3086,Z3086⟩⟩,⟨⟨Z882,(R Z4565 u106 106),Z882,Z882⟩,⟨Z1723,Z5683,Z1723,Z1723⟩,⟨(R u128 Z2483 128),Z6546,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3427,(R Z7428 u80 80),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,(R Z7458 u80 80),(R u65 Z20 65)⟩,⟨Z947,Z4601,Z947,Z947⟩,⟨(R Z1790 u39 39),(R Z5763 u106 106),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R Z2581 u58 58),Z6594,(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R u1 Z193 1),Z3739,Z7673,(R u1 Z193 1)⟩,⟨Z1121,(R Z5128 u106 106),Z1121,Z1121⟩,⟨Z1968,Z6006,Z1968,Z1968⟩,⟨(R u53 Z2722 53),(R Z6835 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4160,(R Z7843 u46 46),(R u65 Z427 65)⟩,⟨Z1300,Z5277,Z1300,Z1300⟩,⟨Z2138,Z6224,Z2138,Z2138⟩,⟨Z2898,Z7087,Z2898,Z2898⟩⟩,⟨⟨(R u78 Z695 78),Z4386,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1499,Z5529,Z1499,Z1499⟩,⟨Z2308,Z6409,Z2308,Z2308⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z7255,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3583,Z7501,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z989 4),Z4636,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1831 4),Z5792,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2634 u59 59),Z6646,(R Z2634 u59 59),(R Z2634 u59 59)⟩⟩,⟨⟨(R Z254 u14 14),Z3800,(R Z7708 u46 46),(R Z254 u14 14)⟩,⟨Z1155,Z5162,Z1155,Z1155⟩,⟨(R u103 Z2012 103),Z6070,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2743 117),(R Z6902 u80 80),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z515 u15 15),Z4199,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1335,Z5303,Z1335,Z1335⟩,⟨(R Z2212 u59 59),Z6274,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u121 Z2933 121),Z7131,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 Z748 79),Z4406,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1553,Z5561,Z1553,Z1553⟩,⟨(R u78 Z2383 78),Z6460,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3341,Z7290,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3637,(R Z7535 u46 46),(R u4 Z144 4)⟩,⟨(R u53 Z1038 53),Z4676,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1865,Z5823,Z1865,Z1865⟩,⟨Z2673,(R Z6690 u46 46),Z2673,Z2673⟩⟩,⟨⟨(R u103 Z323 103),Z3859,Z7756,(R u103 Z323 103)⟩,⟨Z1182,Z5194,Z1182,Z1182⟩,⟨Z2044,Z6134,Z2044,Z2044⟩,⟨(R u53 Z2760 53),Z6985,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z580 68),Z4238,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R u27 Z1364 27) u59 59),(R Z5375 u106 106),(R (R u27 Z1364 27) u59 59),(R (R u27 Z1364 27) u59 59)⟩,⟨Z2235,(R Z6314 u80 80),Z2235,Z2235⟩,⟨(R u121 Z3027 121),(R Z7196 u80 80),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4498,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5666 u106 106),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u103 (R u79 Z2442 79) 103),Z6514,(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,⟨Z3386,(R Z7393 u46 46),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3696,Z7600,(R u68 Z164 68)⟩,⟨Z1093,Z5074,Z1093,Z1093⟩,⟨(R Z1945 u46 46),Z5914,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2696,Z6761,Z2696,Z2696⟩⟩,⟨⟨(R u68 Z372 68),Z3883,(R Z7791 u46 46),(R u68 Z372 68)⟩,⟨(R u96 Z1223 96),Z5231,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2068,Z6182,Z2068,Z2068⟩,⟨(R u63 (R u53 Z2821 53) 63),(R Z7038 u80 80),(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨(R u78 Z631 78),Z4291,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1444 u91 91),Z5398,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2264,Z6350,Z2264,Z2264⟩,⟨Z3092,Z7229,Z3092,Z3092⟩⟩,⟨⟨Z894,(R Z4569 u106 106),Z894,Z894⟩,⟨Z1734,Z5689,Z1734,Z1734⟩,⟨Z2491,Z6552,Z2491,Z2491⟩,⟨Z3445,(R Z7432 u80 80),Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3473,(R Z7441 u80 80),(R u1 Z5 1)⟩,⟨Z908,(R Z4575 u106 106),Z908,Z908⟩,⟨Z1744,Z5698,Z1744,Z1744⟩,⟨Z2507,Z6560,Z2507,Z2507⟩⟩,⟨⟨(R u68 Z169 68),Z3716,(R Z7627 u46 46),(R u68 Z169 68)⟩,⟨Z1103,Z5082,Z1103,Z1103⟩,⟨Z1951,(R Z5970 u80 80),Z1951,Z1951⟩,⟨Z2704,Z6800,Z2704,Z2704⟩⟩,⟨⟨(R u1 Z389 1),Z4122,(R Z7804 u46 46),(R u1 Z389 1)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5251,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u57 Z2089 57),Z6194,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2845 117),(R Z7049 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u79 Z637 79),Z4296,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R Z1471 u61 61),Z5405,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2274,Z6366,Z2274,Z2274⟩,⟨Z3102,Z7242,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3540,(R (R Z7470 u46 46) u80 80),(R u65 Z25 65)⟩,⟨(R Z968 u91 91),Z4609,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1799,(R Z5770 u106 106),Z1799,Z1799⟩,⟨Z2600,(R Z6614 u46 46),Z2600,Z2600⟩⟩,⟨⟨(R u65 Z212 65),Z3763,Z7679,(R u65 Z212 65)⟩,⟨Z1127,(R Z5148 u106 106),Z1127,Z1127⟩,⟨Z1973,Z6020,Z1973,Z1973⟩,⟨(R u53 Z2729 53),(R Z6852 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z440,Z4167,Z440,Z440⟩,⟨(R Z1313 u58 58),Z5286,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6238,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u128 Z2903 128),Z7105,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4391,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u62 Z1518 62),(R Z5546 u106 106),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6422,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u128 (R u96 Z3310 96) 128),Z7269,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3593,Z7512,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1006 68),Z4653,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1838 4),Z5799,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2648,(R Z6660 u46 46),Z2648,Z2648⟩⟩,⟨⟨(R u78 Z269 78),Z3826,(R Z7723 u46 46),(R u78 Z269 78)⟩,⟨Z1162,Z5169,Z1162,Z1162⟩,⟨(R u103 Z2020 103),Z6090,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2749 117),(R Z6913 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4218,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1340,Z5332,Z1340,Z1340⟩,⟨Z2219,(R Z6294 u80 80),Z2219,Z2219⟩,⟨(R u121 Z2938 121),Z7143,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R Z4475 u106 106),(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R u96 Z1581 96),Z5568,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u63 Z2404 63),(R Z6480 u46 46),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3357,(R Z7349 u46 46),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3645,(R Z7562 u46 46),(R u4 Z153 4)⟩,⟨(R u117 Z1062 117),Z4694,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5832,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2680,Z6704,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z340 4),Z3868,Z7770,(R u4 Z340 4)⟩,⟨(R Z1206 u32 32),Z5201,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2056,Z6150,Z2056,Z2056⟩,⟨(R u117 Z2783 117),Z7003,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z595 u80 80),Z4257,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u27 Z1398 27),Z5382,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2240,(R Z6326 u80 80),Z2240,Z2240⟩,⟨(R (R (R Z3073 u58 58) u59 59) u64 64),Z7205,(R (R (R Z3073 u58 58) u59 59) u64 64),(R (R (R Z3073 u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4556 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),Z5673,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2463,Z6526,Z2463,Z2463⟩,⟨Z3415,(R Z7408 u80 80),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3491,(R Z7448 u80 80),(R u1 Z11 1)⟩,⟨Z915,Z4590,Z915,Z915⟩,⟨(R Z1762 u106 106),(R Z5754 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6576,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z173 68),Z3727,(R Z7648 u46 46),(R u68 Z173 68)⟩,⟨Z1113,(R Z5105 u106 106),Z1113,Z1113⟩,⟨Z1961,Z5982,Z1961,Z1961⟩,⟨Z2713,(R Z6814 u46 46),Z2713,Z2713⟩⟩,⟨⟨(R u1 Z398 1),Z4133,(R Z7812 u46 46),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),(R Z5268 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2102 57),Z6206,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2880 u64 64),(R Z7070 u80 80),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u79 Z641 79),Z4303,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1485,(R Z5522 u106 106),Z1485,Z1485⟩,⟨(R Z2289 u106 106),Z6382,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z7246,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3548,(R (R Z7479 u46 46) u80 80),(R u65 Z30 65)⟩,⟨(R u4 Z976 4),Z4624,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z1808 103),(R Z5776 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2607,Z6622,Z2607,Z2607⟩⟩,⟨⟨Z225,Z3784,Z7692,Z225⟩,⟨Z1135,(R Z5152 u106 106),Z1135,Z1135⟩,⟨(R u103 Z2004 103),(R Z6042 u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6869,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R Z466 u14 14),Z4174,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1322,Z5292,Z1322,Z1322⟩,⟨Z2189,Z6253,Z2189,Z2189⟩,⟨(R u57 Z2926 57),Z7120,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z4397,(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5552,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2342,(R Z6434 u46 46),Z2342,Z2342⟩,⟨Z3321,Z7276,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3599,Z7519,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1013 68),Z4658,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1854 68),Z5807,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2662,Z6668,Z2662,Z2662⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3830,Z7735,(R (R Z303 u15 15) u39 39)⟩,⟨Z1172,Z5175,Z1172,Z1172⟩,⟨(R u103 Z2024 103),Z6114,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2753,(R Z6940 u80 80),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z557 4),Z4224,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u27 Z1346 27),(R Z5353 u106 106),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2223,(R Z6302 u80 80),Z2223,Z2223⟩,⟨(R u121 Z2942 121),Z7178,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z757 79),Z4484,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u128 (R u96 Z1636 96) 128),Z5574,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u103 Z2429 103),Z6494,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3375,(R Z7366 u46 46),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3674,Z7582,(R u4 Z157 4)⟩,⟨(R u117 Z1069 117),Z4712,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5843,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2689,(R Z6727 u46 46),Z2689,Z2689⟩⟩,⟨⟨(R u4 Z347 4),Z3876,Z7782,(R u4 Z347 4)⟩,⟨Z1212,Z5223,Z1212,Z1212⟩,⟨(R u103 Z2060 103),Z6160,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R Z2805 u126 126),Z7017,(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4275 u106 106),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 Z1431 96),Z5387,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2245,(R (R Z6333 u46 46) u80 80),Z2245,Z2245⟩,⟨(R u128 Z3083 128),Z7217,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z864,(R Z4562 u106 106),Z864,Z864⟩,⟨Z1706,Z5680,Z1706,Z1706⟩,⟨(R (R Z2478 u46 46) u64 64),Z6541,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3422,(R Z7421 u80 80),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3501,(R Z7455 u80 80),(R u1 Z15 1)⟩,⟨(R u27 Z935 27),Z4596,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R Z1787 u39 39),(R Z5758 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6581,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z180 1),Z3735,(R Z7663 u46 46),(R u1 Z180 1)⟩,⟨Z1117,Z5109,Z1117,Z1117⟩,⟨Z1965,Z5994,Z1965,Z1965⟩,⟨Z2717,Z6824,Z2717,Z2717⟩⟩,⟨⟨(R u65 Z421 65),(R Z4150 u106 106),Z7835,(R u65 Z421 65)⟩,⟨(R Z1282 u91 91),(R Z5272 u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2126 121),(R Z6218 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 Z2893 128),(R (R Z7078 u46 46) u80 80),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4381 u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1496,Z5526,Z1496,Z1496⟩,⟨Z2293,Z6402,Z2293,Z2293⟩,⟨(R u63 Z3231 63),Z7252,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3570,Z7496,(R u65 Z34 65)⟩,⟨(R u4 Z984 4),Z4631,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1825 4),Z5789,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2611,(R Z6638 u46 46),Z2611,Z2611⟩⟩,⟨⟨(R Z250 u14 14),Z3795,Z7699,(R Z250 u14 14)⟩,⟨Z1152,Z5158,Z1152,Z1152⟩,⟨(R u103 Z2009 103),Z6058,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2740 117),(R Z6878 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z490 u106 106),Z4192,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1329,Z5298,Z1329,Z1329⟩,⟨Z2200,Z6266,Z2200,Z2200⟩,⟨(R u121 Z2930 121),Z7126,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z745 79),Z4402,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z5556,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2347,Z6450,Z2347,Z2347⟩,⟨Z3333,(R Z7283 u46 46),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3632,Z7526,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,Z4673,Z1023,Z1023⟩,⟨(R u68 Z1862 68),Z5818,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2667,Z6678,Z2667,Z2667⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z3839,(R Z7750 u46 46),(R u103 (R u79 Z316 79) 103)⟩,⟨Z1179,Z5183,Z1179,Z1179⟩,⟨(R u103 Z2028 103),Z6126,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2757 53),(R Z6967 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z564 4),Z4232,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u27 Z1353 27),Z5360,(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2230,(R Z6309 u80 80),Z2230,Z2230⟩,⟨(R u121 Z2974 121),(R Z7190 u80 80),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4491,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1643 96),(R Z5663 u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u103 (R u79 Z2436 79) 103),Z6506,(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩,⟨Z3382,(R Z7388 u46 46),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3691,Z7592,(R u68 Z161 68)⟩,⟨Z1087,Z5065,Z1087,Z1087⟩,⟨(R u117 Z1917 117),Z5854,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2693,Z6757,Z2693,Z2693⟩⟩,⟨⟨(R u68 Z361 68),Z3880,(R Z7787 u46 46),(R u68 Z361 68)⟩,⟨(R u96 Z1217 96),Z5228,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u103 Z2065 103),(R Z6174 u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2810 53),(R Z7027 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4287,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1436,Z5393,Z1436,Z1436⟩,⟨Z2256,(R Z6340 u80 80),Z2256,Z2256⟩,⟨(R u128 Z3089 128),Z7224,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z885,(R Z4566 u106 106),Z885,Z885⟩,⟨Z1724,Z5684,Z1724,Z1724⟩,⟨Z2485,Z6548,Z2485,Z2485⟩,⟨Z3430,(R Z7429 u80 80),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3534,(R Z7459 u80 80),(R u65 Z21 65)⟩,⟨Z956,Z4602,Z956,Z956⟩,⟨(R Z1791 u39 39),(R Z5764 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2582 u58 58),Z6596,(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨(R u65 Z202 65),Z3756,(R Z7674 u46 46),(R u65 Z202 65)⟩,⟨Z1123,Z5129,Z1123,Z1123⟩,⟨Z1969,Z6008,Z1969,Z1969⟩,⟨(R u53 Z2724 53),Z6842,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4162,(R Z7844 u46 46),(R u65 Z428 65)⟩,⟨Z1302,Z5278,Z1302,Z1302⟩,⟨Z2140,Z6226,Z2140,Z2140⟩,⟨(R u128 Z2899 128),Z7089,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u78 Z696 78),Z4387,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1500,(R Z5542 u106 106),Z1500,Z1500⟩,⟨Z2313,Z6410,Z2313,Z2313⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7259,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3585,Z7507,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z990 4),Z4638,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1833 4),Z5793,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2635 u59 59),Z6648,(R Z2635 u59 59),(R Z2635 u59 59)⟩⟩,⟨⟨(R u78 Z262 78),Z3801,Z7709,(R u78 Z262 78)⟩,⟨Z1156,Z5165,Z1156,Z1156⟩,⟨(R u103 Z2013 103),Z6074,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2744 117),Z6904,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u79 Z526 79),Z4206,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1336,Z5307,Z1336,Z1336⟩,⟨(R Z2213 u59 59),(R Z6278 u46 46),(R Z2213 u59 59),(R Z2213 u59 59)⟩,⟨(R u121 Z2934 121),Z7132,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z749 79),Z4407,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u27 Z1564 27),Z5562,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u78 Z2389 78),Z6462,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3351,(R Z7295 u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3639,(R Z7553 u46 46),(R u4 Z145 4)⟩,⟨(R u117 Z1053 117),Z4678,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1871,Z5824,Z1871,Z1871⟩,⟨Z2674,(R Z6692 u46 46),Z2674,Z2674⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z3860,(R Z7759 u46 46),(R u103 (R u79 Z327 79) 103)⟩,⟨Z1186,Z5196,Z1186,Z1186⟩,⟨Z2046,Z6138,Z2046,Z2046⟩,⟨(R u62 (R u53 Z2761 53) 62),Z6986,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u68 Z581 68),Z4239,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u27 Z1365 27) u59 59),(R Z5376 u106 106),(R (R u27 Z1365 27) u59 59),(R (R u27 Z1365 27) u59 59)⟩,⟨Z2236,(R Z6316 u80 80),Z2236,Z2236⟩,⟨(R u121 Z3028 121),(R Z7197 u80 80),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z833,Z4499,Z833,Z833⟩,⟨(R u96 (R Z1653 u80 80) 96),(R Z5667 u106 106),(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨(R u103 (R u79 Z2445 79) 103),(R Z6518 u46 46),(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,⟨Z3388,(R Z7400 u80 80),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3707,(R Z7601 u46 46),(R u68 Z165 68)⟩,⟨Z1098,Z5076,Z1098,Z1098⟩,⟨(R Z1946 u46 46),Z5954,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2697,(R Z6781 u80 80),Z2697,Z2697⟩⟩,⟨⟨(R u68 Z373 68),Z3884,(R Z7792 u46 46),(R u68 Z373 68)⟩,⟨(R u96 Z1226 96),Z5232,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2072,Z6186,Z2072,Z2072⟩,⟨(R u117 Z2833 117),Z7042,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z632 78),Z4292,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1447,Z5399,Z1447,Z1447⟩,⟨Z2265,Z6354,Z2265,Z2265⟩,⟨(R u128 Z3095 128),Z7232,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z895,(R Z4570 u106 106),Z895,Z895⟩,⟨Z1735,Z5690,Z1735,Z1735⟩,⟨(R u128 Z2492 128),(R Z6553 u46 46),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3469,(R Z7434 u80 80),Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3475,(R Z7442 u80 80),(R u1 Z8 1)⟩,⟨Z911,(R Z4576 u106 106),Z911,Z911⟩,⟨Z1750,Z5699,Z1750,Z1750⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6561,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z170 68),Z3719,Z7637,(R u68 Z170 68)⟩,⟨Z1104,Z5083,Z1104,Z1104⟩,⟨Z1954,(R Z5972 u80 80),Z1954,Z1954⟩,⟨Z2705,Z6801,Z2705,Z2705⟩⟩,⟨⟨(R u1 Z392 1),Z4125,Z7806,(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),Z5252,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2091 57),Z6196,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7050,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u79 Z638 79),Z4298,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R Z1472 u61 61),Z5408,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2275,Z6370,Z2275,Z2275⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7243,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3545,(R Z7471 u80 80),(R u65 Z26 65)⟩,⟨(R Z969 u91 91),Z4611,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u103 Z1802 103),(R Z5771 u106 106),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2601,(R Z6616 u46 46),Z2601,Z2601⟩⟩,⟨⟨(R u65 Z213 65),Z3775,(R Z7682 u46 46),(R u65 Z213 65)⟩,⟨Z1128,(R Z5149 u106 106),Z1128,Z1128⟩,⟨Z1974,Z6022,Z1974,Z1974⟩,⟨(R u53 Z2731 53),Z6857,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z461 u14 14),Z4168,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1316,Z5287,Z1316,Z1316⟩,⟨(R Z2160 u58 58),Z6242,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z2904,Z7107,Z2904,Z2904⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4392,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5547 u106 106),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R Z2321 u61 61),Z6426,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u128 (R (R Z3311 u126 126) u127 127) 128),Z7272,(R u128 (R (R Z3311 u126 126) u127 127) 128),(R u128 (R (R Z3311 u126 126) u127 127) 128)⟩⟩⟩,⟨⟨⟨Z88,Z3594,Z7513,Z88⟩,⟨(R u68 Z1008 68),Z4654,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1848 68),Z5802,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2649,Z6662,Z2649,Z2649⟩⟩,⟨⟨(R u78 Z274 78),Z3827,Z7724,(R u78 Z274 78)⟩,⟨Z1163,Z5172,Z1163,Z1163⟩,⟨(R u103 Z2021 103),Z6094,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2750 117),Z6914,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4220,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u27 Z1342 27),Z5333,(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨Z2220,(R Z6296 u80 80),Z2220,Z2220⟩,⟨(R u121 Z2939 121),(R Z7154 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z4478,(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R u96 (R u79 Z1582 79) 96),Z5569,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R u63 Z2407 63),Z6482,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3359,Z7356,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3647,Z7567,(R u4 Z154 4)⟩,⟨(R u117 Z1064 117),Z4696,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1903 117),Z5838,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2681,(R Z6716 u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u4 Z341 4),Z3873,Z7771,(R u4 Z341 4)⟩,⟨(R Z1207 u32 32),Z5202,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u103 Z2057 103),(R Z6154 u46 46),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 Z2785 117),(R Z7005 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z599,Z4258,Z599,Z599⟩,⟨(R u27 Z1404 27),Z5383,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2241,(R Z6328 u80 80),Z2241,Z2241⟩,⟨(R (R (R Z3074 u58 58) u59 59) u64 64),Z7209,(R (R (R Z3074 u58 58) u59 59) u64 64),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4558 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),Z5674,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2472,Z6533,Z2472,Z2472⟩,⟨Z3417,(R Z7412 u80 80),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3493,(R (R Z7449 u46 46) u80 80),(R u1 Z12 1)⟩,⟨Z916,Z4591,Z916,Z916⟩,⟨(R Z1763 u106 106),(R Z5755 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6577,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z174 68),Z3729,Z7653,(R u68 Z174 68)⟩,⟨Z1114,Z5106,Z1114,Z1114⟩,⟨Z1962,Z5986,Z1962,Z1962⟩,⟨Z2714,Z6815,Z2714,Z2714⟩⟩,⟨⟨(R u1 Z405 1),Z4134,Z7815,(R u1 Z405 1)⟩,⟨(R u121 Z1271 121),(R Z5269 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2121 121),Z6210,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2881 u64 64),(R Z7071 u80 80),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z683 78),Z4304,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1487,Z5523,Z1487,Z1487⟩,⟨(R Z2290 u106 106),(R Z6386 u46 46),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),Z7249,(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,(R Z7480 u80 80),(R u65 Z31 65)⟩,⟨(R u4 Z978 4),Z4626,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1815,(R Z5779 u106 106),Z1815,Z1815⟩,⟨Z2608,Z6630,Z2608,Z2608⟩⟩,⟨⟨Z228,Z3786,(R Z7693 u46 46),Z228⟩,⟨Z1137,(R Z5153 u106 106),Z1137,Z1137⟩,⟨(R u103 Z2005 103),Z6046,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2737 117),(R Z6870 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z467 78),Z4175,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1325,Z5293,Z1325,Z1325⟩,⟨Z2194,Z6254,Z2194,Z2194⟩,⟨(R u57 Z2927 57),Z7122,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z742 79),Z4398,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u78 Z1532 78),Z5553,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2344,(R Z6436 u46 46),Z2344,Z2344⟩,⟨Z3323,(R Z7279 u46 46),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3603,Z7520,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1015 68),Z4659,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1857 68),Z5808,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2663,(R Z6674 u46 46),Z2663,Z2663⟩⟩,⟨⟨(R Z304 u39 39),Z3833,Z7736,(R Z304 u39 39)⟩,⟨Z1176,Z5178,Z1176,Z1176⟩,⟨(R u103 Z2025 103),Z6118,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2754 53),(R (R Z6942 u46 46) u80 80),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z560 4),Z4226,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u27 Z1347 27),Z5354,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2224,(R Z6304 u80 80),Z2224,Z2224⟩,⟨(R u121 Z2943 121),Z7182,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4486,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1637 96),Z5577,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u79 Z2431 79),Z6498,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3376,(R Z7379 u46 46),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3675,(R Z7584 u46 46),(R u4 Z158 4)⟩,⟨Z1070,Z5057,Z1070,Z1070⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5844,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2690,Z6734,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z351 4),Z3877,(R Z7783 u46 46),(R u4 Z351 4)⟩,⟨(R u96 Z1213 96),(R Z5225 u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u103 Z2061 103),Z6162,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2806,(R Z7018 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4278,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u96 Z1432 96),Z5390,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2248,(R (R Z6334 u46 46) u80 80),Z2248,Z2248⟩,⟨(R u128 Z3084 128),Z7220,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨Z871,(R Z4563 u106 106),Z871,Z871⟩,⟨Z1712,Z5681,Z1712,Z1712⟩,⟨(R (R Z2480 u46 46) u64 64),Z6542,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3424,(R Z7423 u80 80),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3503,(R Z7456 u80 80),(R u1 Z16 1)⟩,⟨Z940,Z4599,Z940,Z940⟩,⟨(R Z1788 u39 39),(R Z5761 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2560,Z6582,Z2560,Z2560⟩⟩,⟨⟨(R u1 Z186 1),Z3737,Z7667,(R u1 Z186 1)⟩,⟨Z1118,Z5111,Z1118,Z1118⟩,⟨Z1966,Z5998,Z1966,Z1966⟩,⟨Z2718,(R Z6825 u46 46),Z2718,Z2718⟩⟩,⟨⟨(R u65 Z422 65),(R Z4152 u106 106),(R Z7837 u46 46),(R u65 Z422 65)⟩,⟨Z1288,(R Z5273 u106 106),Z1288,Z1288⟩,⟨(R u121 Z2128 121),(R Z6220 u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 Z2894 128),(R Z7080 u80 80),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4382 u106 106),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1497,Z5527,Z1497,Z1497⟩,⟨(R Z2294 u106 106),Z6406,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R Z7253 u46 46),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3574,(R Z7497 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z986 4),Z4632,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1827 4),Z5790,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2613,(R Z6640 u46 46),Z2613,Z2613⟩⟩,⟨⟨Z251,Z3797,Z7700,Z251⟩,⟨Z1153,Z5159,Z1153,Z1153⟩,⟨(R u103 Z2010 103),Z6061,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2741 117),(R Z6879 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z493,Z4197,Z493,Z493⟩,⟨Z1330,Z5299,Z1330,Z1330⟩,⟨Z2207,Z6270,Z2207,Z2207⟩,⟨(R u121 Z2931 121),Z7128,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 Z746 79),Z4403,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5559,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2376,Z6453,Z2376,Z2376⟩,⟨Z3335,(R Z7287 u46 46),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3633,(R Z7527 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),Z4674,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1863 68),Z5819,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2668,Z6680,Z2668,Z2668⟩⟩,⟨⟨(R u79 Z321 79),Z3854,Z7754,(R u79 Z321 79)⟩,⟨Z1180,Z5184,Z1180,Z1180⟩,⟨(R u103 Z2029 103),Z6129,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6976,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u4 Z566 4),Z4233,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u27 Z1358 27),(R Z5373 u106 106),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2233,(R Z6310 u80 80),Z2233,Z2233⟩,⟨(R u121 Z2976 121),(R Z7191 u80 80),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4493,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5664 u106 106),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u103 Z2438 103),Z6510,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3384,Z7389,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3692,Z7594,(R u68 Z162 68)⟩,⟨Z1088,Z5066,Z1088,Z1088⟩,⟨Z1924,Z5857,Z1924,Z1924⟩,⟨Z2694,Z6758,Z2694,Z2694⟩⟩,⟨⟨(R u68 Z366 68),Z3881,Z7788,(R u68 Z366 68)⟩,⟨(R u96 Z1219 96),Z5229,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u103 Z2066 103),(R Z6176 u80 80),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u63 (R u53 Z2817 53) 63),(R Z7031 u46 46),(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4288,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u96 Z1438 96),Z5394,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2259,(R Z6342 u80 80),Z2259,Z2259⟩,⟨(R u128 Z3090 128),Z7227,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z887,(R Z4567 u106 106),Z887,Z887⟩,⟨Z1726,Z5687,Z1726,Z1726⟩,⟨(R u128 Z2486 128),Z6549,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3441,(R (R Z7430 u46 46) u80 80),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3536,(R Z7461 u80 80),(R u65 Z22 65)⟩,⟨(R Z964 u91 91),Z4604,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u103 Z1792 103),(R Z5765 u106 106),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R Z2585 u58 58),Z6602,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u65 Z206 65),Z3758,Z7675,(R u65 Z206 65)⟩,⟨Z1124,Z5130,Z1124,Z1124⟩,⟨Z1970,Z6010,Z1970,Z1970⟩,⟨(R u53 Z2725 53),(R Z6844 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4163,(R Z7849 u46 46),(R u65 Z430 65)⟩,⟨Z1305,Z5281,Z1305,Z1305⟩,⟨Z2145,Z6228,Z2145,Z2145⟩,⟨(R u128 Z2900 128),(R Z7091 u46 46),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u78 Z697 78),Z4388,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1505,(R Z5543 u106 106),Z1505,Z1505⟩,⟨(R (R Z2316 u46 46) u61 61),Z6413,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u63 (R (R Z3237 u59 59) u61 61) 63),(R Z7261 u46 46),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3586,(R Z7508 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z999 68),Z4640,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1834 4),Z5796,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2639 u59 59),Z6654,(R Z2639 u59 59),(R Z2639 u59 59)⟩⟩,⟨⟨(R u78 Z263 78),Z3803,Z7718,(R u78 Z263 78)⟩,⟨Z1158,Z5166,Z1158,Z1158⟩,⟨(R u103 Z2014 103),Z6078,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2745 117),Z6907,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u79 Z532 79),Z4208,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1337,Z5328,Z1337,Z1337⟩,⟨(R Z2215 u59 59),Z6282,(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨(R u121 Z2935 121),(R Z7133 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u79 Z750 79),Z4410,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u63 (R u27 Z1566 27) 63),Z5563,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R (R Z2395 u106 106) u126 126),Z6470,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3352,(R Z7297 u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3641,Z7555,(R u4 Z146 4)⟩,⟨(R u117 Z1056 117),Z4679,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1879 53),Z5825,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2675,(R Z6694 u46 46),Z2675,Z2675⟩⟩,⟨⟨Z334,Z3861,Z7760,Z334⟩,⟨Z1189,(R Z5198 u106 106),Z1189,Z1189⟩,⟨(R Z2052 u39 39),Z6142,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z6988 u46 46),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u68 Z586 68),Z4240,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u27 Z1367 27) u59 59),(R Z5377 u106 106),(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨Z2237,(R Z6318 u80 80),Z2237,Z2237⟩,⟨(R u121 Z3039 121),(R (R Z7198 u46 46) u80 80),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4502,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,(R Z5668 u106 106),Z1659,Z1659⟩,⟨Z2454,(R Z6520 u46 46),Z2454,Z2454⟩,⟨Z3390,(R Z7401 u80 80),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3710,Z7609,(R u68 Z166 68)⟩,⟨Z1099,(R Z5078 u106 106),Z1099,Z1099⟩,⟨(R Z1948 u46 46),Z5958,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2698,(R Z6787 u80 80),Z2698,Z2698⟩⟩,⟨⟨(R u68 Z379 68),Z3885,Z7797,(R u68 Z379 68)⟩,⟨(R u96 Z1228 96),(R Z5248 u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2082,Z6188,Z2082,Z2082⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7043,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u78 Z633 78),Z4293,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1450,Z5400,Z1450,Z1450⟩,⟨Z2266,Z6358,Z2266,Z2266⟩,⟨(R u128 Z3096 128),(R Z7234 u46 46),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z899,(R Z4571 u106 106),Z899,Z899⟩,⟨Z1736,Z5693,Z1736,Z1736⟩,⟨(R u128 Z2494 128),(R Z6554 u46 46),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3470,(R Z7438 u80 80),Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3486,(R Z7444 u80 80),(R u1 Z9 1)⟩,⟨Z913,(R Z4578 u106 106),Z913,Z913⟩,⟨(R Z1760 u106 106),Z5702,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6562,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z171 68),Z3725,(R Z7639 u46 46),(R u68 Z171 68)⟩,⟨Z1105,Z5085,Z1105,Z1105⟩,⟨Z1955,Z5974,Z1955,Z1955⟩,⟨Z2706,Z6803,Z2706,Z2706⟩⟩,⟨⟨(R u1 Z395 1),Z4126,(R Z7808 u46 46),(R u1 Z395 1)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5254,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u57 Z2093 57),Z6198,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2859,Z7051,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z639 79),Z4301,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R Z1473 u61 61),Z5409,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2276,Z6374,Z2276,Z2276⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7244 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3546,(R Z7472 u80 80),(R u65 Z28 65)⟩,⟨Z970,Z4612,Z970,Z970⟩,⟨(R u103 Z1803 103),(R Z5774 u106 106),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2602,Z6618,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z218 65),Z3778,Z7688,(R u65 Z218 65)⟩,⟨Z1129,(R Z5150 u106 106),Z1129,Z1129⟩,⟨Z1975,Z6030,Z1975,Z1975⟩,⟨(R u53 Z2732 53),Z6861,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z462 u14 14),Z4169,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1317,Z5288,Z1317,Z1317⟩,⟨(R (R Z2161 u46 46) u58 58),Z6244,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u128 Z2905 128),(R Z7114 u46 46),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4394,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R u96 Z1527 96),(R Z5548 u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2323,Z6430,Z2323,Z2323⟩,⟨Z3317,(R Z7274 u46 46),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3595,Z7516,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1010 68),Z4655,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1851 68),Z5803,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2660,Z6664,Z2660,Z2660⟩⟩,⟨⟨Z277,Z3828,(R Z7727 u46 46),Z277⟩,⟨Z1165,Z5173,Z1165,Z1165⟩,⟨(R u103 Z2022 103),(R Z6110 u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2751 117),(R Z6928 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4222,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u27 Z1343 27),Z5334,(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2221,(R Z6298 u80 80),Z2221,Z2221⟩,⟨(R u121 Z2940 121),(R Z7159 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z4480,(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨(R u96 (R u79 Z1587 79) 96),Z5572,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R u63 Z2413 63),Z6486,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3372,Z7357,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3649,(R Z7574 u46 46),(R u4 Z155 4)⟩,⟨(R u117 Z1065 117),Z4697,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1905 117),Z5839,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2683,Z6719,Z2683,Z2683⟩⟩,⟨⟨(R u4 Z345 4),Z3874,(R Z7772 u46 46),(R u4 Z345 4)⟩,⟨(R Z1208 u32 32),Z5204,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u103 Z2058 103),(R Z6156 u46 46),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2786 117),Z7009,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z619,Z4266,Z619,Z619⟩,⟨Z1409,Z5384,Z1409,Z1409⟩,⟨Z2242,(R Z6330 u80 80),Z2242,Z2242⟩,⟨(R (R (R Z3075 u58 58) u59 59) u64 64),(R Z7211 u46 46),(R (R (R Z3075 u58 58) u59 59) u64 64),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4560 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1694 65),Z5676,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6537,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3418,(R Z7416 u80 80),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3495,(R Z7450 u80 80),(R u1 Z13 1)⟩,⟨Z917,Z4592,Z917,Z917⟩,⟨(R Z1764 u106 106),(R Z5756 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6578,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z175,Z3730,Z7654,Z175⟩,⟨Z1115,Z5107,Z1115,Z1115⟩,⟨Z1963,Z5989,Z1963,Z1963⟩,⟨Z2715,Z6821,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z415 65),Z4135,(R Z7827 u46 46),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R Z5270 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2123 121),Z6212,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2883 u64 64),(R Z7072 u80 80),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z684 78),Z4374,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1490,Z5524,Z1490,Z1490⟩,⟨(R Z2291 u106 106),Z6390,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z7250,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3551,(R (R Z7483 u46 46) u80 80),(R u65 Z32 65)⟩,⟨(R u4 Z980 4),Z4628,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1818,(R Z5780 u106 106),Z1818,Z1818⟩,⟨Z2609,Z6634,Z2609,Z2609⟩⟩,⟨⟨Z238,Z3787,Z7694,Z238⟩,⟨Z1146,(R Z5154 u106 106),Z1146,Z1146⟩,⟨(R u103 Z2007 103),Z6050,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2738 117),Z6872,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z472 78),Z4178,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1326,Z5294,Z1326,Z1326⟩,⟨Z2196,Z6258,Z2196,Z2196⟩,⟨(R u57 Z2928 57),(R Z7124 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z743 79),Z4399,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u78 Z1534 78),Z5554,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2345,Z6438,Z2345,Z2345⟩,⟨Z3325,Z7280,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3613,Z7522,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1016 68),Z4662,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1859 68),Z5811,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2665,(R Z6676 u46 46),Z2665,Z2665⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3835,(R Z7737 u46 46),(R (R Z306 u15 15) u39 39)⟩,⟨Z1177,Z5179,Z1177,Z1177⟩,⟨(R u103 Z2026 103),Z6122,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6952,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u4 Z561 4),Z4228,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u27 Z1349 27),Z5355,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2225,(R Z6306 u80 80),Z2225,Z2225⟩,⟨(R u121 Z2944 121),(R Z7184 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4487,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5578,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u103 Z2432 103),Z6501,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3378,(R Z7384 u46 46),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3677,Z7586,(R u68 Z159 68)⟩,⟨Z1076,Z5059,Z1076,Z1076⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5847,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2691,Z6740,Z2691,Z2691⟩⟩,⟨⟨(R u4 Z352 4),Z3878,Z7784,(R u4 Z352 4)⟩,⟨Z1215,Z5226,Z1215,Z1215⟩,⟨(R u103 Z2062 103),Z6164,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2807 53),Z7020,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4282,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u96 Z1433 96),Z5391,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2254,(R (R Z6336 u46 46) u80 80),Z2254,Z2254⟩,⟨(R u128 Z3085 128),Z7221,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z877,(R Z4564 u106 106),Z877,Z877⟩,⟨Z1718,Z5682,Z1718,Z1718⟩,⟨Z2481,Z6545,Z2481,Z2481⟩,⟨Z3425,(R Z7425 u80 80),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3505,(R (R Z7457 u46 46) u80 80),(R u1 Z18 1)⟩,⟨Z944,Z4600,Z944,Z944⟩,⟨Z1789,(R Z5762 u106 106),Z1789,Z1789⟩,⟨Z2576,Z6584,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z192 1),Z3738,Z7671,(R u1 Z192 1)⟩,⟨Z1119,Z5112,Z1119,Z1119⟩,⟨Z1967,Z6002,Z1967,Z1967⟩,⟨(R u53 Z2721 53),Z6826,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4158,(R Z7838 u46 46),(R u65 Z424 65)⟩,⟨Z1299,(R Z5274 u106 106),Z1299,Z1299⟩,⟨(R Z2131 u106 106),Z6222,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2897,Z7086,Z2897,Z2897⟩⟩,⟨⟨(R u78 Z688 78),(R Z4384 u106 106),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1498,Z5528,Z1498,Z1498⟩,⟨Z2295,Z6408,Z2295,Z2295⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z7254,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3575,Z7499,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z987 4),Z4634,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1828 4),Z5791,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2623,Z6642,Z2623,Z2623⟩⟩,⟨⟨(R Z253 u14 14),Z3799,(R Z7701 u46 46),(R Z253 u14 14)⟩,⟨Z1154,Z5161,Z1154,Z1154⟩,⟨(R u103 Z2011 103),Z6062,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2742 117),(R Z6897 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u27 Z509 27),Z4198,(R u27 Z509 27),(R u27 Z509 27)⟩,⟨Z1334,Z5300,Z1334,Z1334⟩,⟨(R Z2210 u59 59),Z6272,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R u121 Z2932 121),Z7129,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 Z747 79),Z4404,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u78 Z1543 78),Z5560,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u78 Z2378 78),Z6454,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3337,(R Z7288 u46 46),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3635,Z7533,(R u4 Z143 4)⟩,⟨(R u53 Z1032 53),Z4675,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1864 68),Z5820,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2671,Z6682,Z2671,Z2671⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z3858,(R Z7755 u46 46),(R u103 (R u79 Z322 79) 103)⟩,⟨Z1181,Z5187,Z1181,Z1181⟩,⟨Z2030,Z6130,Z2030,Z2030⟩,⟨(R u53 Z2759 53),(R Z6978 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z574 68),Z4234,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u27 Z1363 27) u59 59),(R Z5374 u106 106),(R (R u27 Z1363 27) u59 59),(R (R u27 Z1363 27) u59 59)⟩,⟨Z2234,(R Z6312 u80 80),Z2234,Z2234⟩,⟨(R u121 Z2981 121),(R Z7192 u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4494,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5665 u106 106),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u79 Z2440 79),Z6512,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3385,(R Z7392 u46 46),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3694,Z7599,(R u68 Z163 68)⟩,⟨Z1090,Z5067,Z1090,Z1090⟩,⟨Z1937,Z5863,Z1937,Z1937⟩,⟨Z2695,(R Z6760 u46 46),Z2695,Z2695⟩⟩,⟨⟨(R u68 Z367 68),Z3882,Z7789,(R u68 Z367 68)⟩,⟨(R u96 Z1222 96),Z5230,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2067,Z6178,Z2067,Z2067⟩,⟨(R u53 Z2819 53),(R Z7032 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4290,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u96 Z1439 96),Z5397,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2263,(R Z6344 u80 80),Z2263,Z2263⟩,⟨(R u128 Z3091 128),Z7228,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨Z888,(R Z4568 u106 106),Z888,Z888⟩,⟨Z1729,Z5688,Z1729,Z1729⟩,⟨(R u128 Z2488 128),Z6550,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3443,(R Z7431 u80 80),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3538,(R (R Z7464 u46 46) u80 80),(R u65 Z23 65)⟩,⟨Z966,Z4606,Z966,Z966⟩,⟨(R u103 Z1796 103),(R Z5768 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2598,Z6606,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z207 65),Z3759,Z7676,(R u65 Z207 65)⟩,⟨Z1125,Z5131,Z1125,Z1125⟩,⟨Z1971,(R Z6014 u46 46),Z1971,Z1971⟩,⟨(R u53 Z2726 53),Z6850,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4164,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1310 u58 58),Z5282,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2151,(R Z6234 u80 80),Z2151,Z2151⟩,⟨Z2901,(R Z7103 u46 46),Z2901,Z2901⟩⟩,⟨⟨(R u78 Z698 78),Z4389,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u62 Z1507 62),(R Z5544 u106 106),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6414,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u128 (R u96 Z3308 96) 128),Z7262,(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3589,Z7509,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1002 68),Z4651,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1836 4),Z5797,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2646,Z6656,Z2646,Z2646⟩⟩,⟨⟨Z264,Z3806,(R Z7719 u46 46),Z264⟩,⟨Z1160,Z5167,Z1160,Z1160⟩,⟨(R u103 Z2016 103),Z6082,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2747 117),Z6910,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4214 u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1338,(R Z5330 u106 106),Z1338,Z1338⟩,⟨Z2216,Z6284,Z2216,Z2216⟩,⟨(R u121 Z2936 121),Z7139,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4473 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 Z1568 63),Z5566,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2401,Z6474,Z2401,Z2401⟩,⟨Z3353,(R (R Z7303 u46 46) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3642,(R Z7557 u46 46),(R u4 Z147 4)⟩,⟨(R u117 Z1058 117),Z4683,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1888 53),Z5828,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2677,(R Z6696 u46 46),Z2677,Z2677⟩⟩,⟨⟨(R u4 Z335 4),Z3862,(R Z7763 u46 46),(R u4 Z335 4)⟩,⟨(R Z1203 u32 32),Z5199,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2053 u39 39),Z6146,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2780 117),Z6995,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4242,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1394,(R Z5378 u106 106),Z1394,Z1394⟩,⟨Z2238,(R Z6320 u80 80),Z2238,Z2238⟩,⟨Z3052,(R Z7199 u80 80),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z843 65),Z4504,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),(R Z5669 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,Z6522,Z2459,Z2459⟩,⟨Z3412,(R Z7405 u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3712,(R Z7619 u46 46),(R u68 Z167 68)⟩,⟨Z1100,Z5080,Z1100,Z1100⟩,⟨(R Z1949 u46 46),Z5962,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2700,(R (R Z6789 u46 46) u80 80),Z2700,Z2700⟩⟩,⟨⟨(R Z384 u80 80),Z3886,Z7801,(R Z384 u80 80)⟩,⟨Z1231,Z5249,Z1231,Z1231⟩,⟨Z2083,Z6190,Z2083,Z2083⟩,⟨(R u117 Z2836 117),Z7047,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 Z634 78),Z4294,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1459,Z5403,Z1459,Z1459⟩,⟨Z2267,Z6361,Z2267,Z2267⟩,⟨(R u128 Z3097 128),Z7235,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨Z901,(R Z4573 u106 106),Z901,Z901⟩,⟨Z1738,Z5694,Z1738,Z1738⟩,⟨(R u128 Z2497 128),Z6557,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3471,(R Z7439 u80 80),Z3471,Z3471⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36353 ok36353)
