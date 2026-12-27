import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s24730 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3424615) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 1144052852273938460) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 1022435872601735188) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 114359947362336) (lf 1957999) (lf 1957999))) (node (node (lf 10403029131) (lf 139646903238700) (lf 10403029131) (lf 10403029131)) (node (lf 131403519221903) (lf 9150611976940543574062) (lf 131403519221903) (lf 131403519221903)) (node (lf 123709085573325) (lf 11811971120) (lf 123709085573325) (lf 123709085573325)) (lf 8389566517)) (node (node (lf 14161240211) (lf 1117005966212005966) (lf 14161240211) (lf 14161240211)) (node (lf 1107989973884518550) (lf 1008918473160212556) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 139103322218701) (lf 103363488743436) (lf 139103322218701) (lf 139103322218701)) (lf 1139548161054703836)) (node (node (lf 33537319477275) (lf 1144052852743716988) (lf 33537319477275) (lf 33537319477275)) (node (lf 8523341883) (lf 9372081014206750490710) (lf 8523341883) (lf 8523341883)) (node (lf 65427989127207) (lf 8560027921910960783380) (lf 65427989127207) (lf 65427989127207)) (lf 3457327))) (node (node (node (lf 1597579) (lf 3424633) (lf 1597579) (lf 1597579)) (node (lf 7046766629) (lf 1144027563506122796) (lf 7046766629) (lf 7046766629)) (node (lf 13758980291) (lf 1022407285701640218) (lf 13758980291) (lf 13758980291)) (node (lf 16040714415) (lf 101166210285606) (lf 16040714415) (lf 16040714415))) (node (node (lf 79174300680324) (lf 837768495663366196) (lf 79174300680324) (lf 79174300680324)) (node (lf 3959840803) (lf 9371909858729212428340) (lf 3959840803) (lf 3959840803)) (node (lf 14430134419) (lf 16845865020) (lf 14430134419) (lf 14430134419)) (lf 8523800663)) (node (node (lf 810731505810817156) (lf 139647037456468) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1531963) (lf 9150548944137946316878) (lf 1531963) (lf 1531963)) (node (lf 8523571287) (lf 7010456380421731205134) (lf 8523571287) (lf 8523571287)) (lf 3514795)) (node (node (lf 2214780943) (lf 837768490630152220) (lf 2214780943) (lf 2214780943)) (node (lf 1441185969645944864) (lf 9371981940512506298464) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 66527500738601) (lf 84672461881366) (lf 66527500738601) (lf 66527500738601)) (lf 3408193))) (node (node (node (lf 319495) (lf 3539327) (lf 319495) (lf 319495)) (node (lf 3020251171) (lf 1144039658134208556) (lf 3020251171) (lf 3020251171)) (node (lf 130306960629901) (lf 1022424878290599968) (lf 130306960629901) (lf 130306960629901)) (node (lf 958547) (lf 107764488110136) (lf 958547) (lf 958547))) (node (node (lf 1140973581) (lf 918836587491065914) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025196665124454420) (lf 8486430117691059191866) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441649815) (lf 16846028880) (lf 119311441649815) (lf 119311441649815)) (lf 13872496543863466164312)) (node (node (lf 3825475609) (lf 126452763508826) (lf 3825475609) (lf 3825475609)) (node (lf 4094124077) (lf 9372081009808703979598) (lf 4094124077) (lf 4094124077)) (node (lf 123709890961569) (lf 101164599672846) (lf 123709890961569) (lf 123709890961569)) (lf 3244303)) (node (node (lf 10551816850932691550222) (lf 1144026463994478620) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 55531042054213) (lf 1022413881831981068) (lf 55531042054213) (lf 55531042054213)) (node (lf 909387) (lf 87971265249306) (lf 909387) (lf 909387)) (lf 3457357))) (node (node (node (lf 1187973) (lf 139647037456412) (lf 1187973) (lf 1187973)) (node (lf 90673421238059478307651620) (lf 9371873826633658515502) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 131405666967695) (lf 15235055652) (lf 131405666967695) (lf 131405666967695)) (node (lf 2023635) (lf 14765506622) (lf 2023635) (lf 2023635))) (node (node (lf 14026940557) (lf 1026932874152804428) (lf 14026940557) (lf 14026940557)) (node (lf 12819308723) (lf 9371972912422530613306) (lf 12819308723) (lf 12819308723)) (node (lf 103972048106303450790821912) (lf 81373255860236) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 2056315)) (node (node (lf 6107144219) (lf 1135032459349426276) (lf 6107144219) (lf 6107144219)) (node (lf 68723570810925) (lf 1144039658134208596) (lf 68723570810925) (lf 68723570810925)) (node (lf 1859747) (lf 82473304375316) (lf 1859747) (lf 1859747)) (lf 3359007)) (node (node (lf 11476967587) (lf 1026938369496236060) (lf 11476967587) (lf 11476967587)) (node (lf 127008023109831) (lf 1022420479036063758) (lf 127008023109831) (lf 127008023109831)) (node (lf 2056395) (lf 90170691190816) (lf 2056395) (lf 2056395)) (lf 3359067)))) (node (node (node (node (lf 286739) (lf 3441003) (lf 286739) (lf 286739)) (node (lf 10847144907794660253702) (lf 98962086723628) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14027399365) (lf 16845537300) (lf 14027399365) (lf 14027399365)) (node (lf 8523735119) (lf 6936768495413189017636) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476787339) (lf 918829990421299246) (lf 11476787339) (lf 11476787339)) (node (lf 8781442908838841073806) (lf 9372080992216517935150) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123709085556937) (lf 124809335210040) (lf 123709085556937) (lf 123709085556937)) (lf 16980582645)) (node (node (lf 46732801122323) (lf 1144027564110495822) (lf 46732801122323) (lf 46732801122323)) (node (lf 66524279119913) (lf 1144026463994593356) (lf 66524279119913) (lf 66524279119913)) (node (lf 16913244364) (lf 114358605185036) (lf 16913244364) (lf 16913244364)) (lf 9335178535360133824700)) (node (node (lf 18143888187405) (lf 5637505052) (lf 18143888187405) (lf 18143888187405)) (node (lf 17114325167) (lf 1144037459110920282) (lf 17114325167) (lf 17114325167)) (node (lf 108203214755541699262988326) (lf 7010609506107596963860) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3375413))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 125351037141036) (lf 11342766245) (lf 11342766245)) (node (lf 927853687049044106) (lf 1022421579353014298) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906709713) (lf 990893084902883376) (lf 15906709713) (lf 15906709713))) (node (node (lf 1171471) (lf 963869285229969460) (lf 1171471) (lf 1171471)) (node (lf 1532083) (lf 9298167918430513791028) (lf 1532083) (lf 1532083)) (node (lf 12544308436063486623812) (lf 1044959921273897028) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 16712130775)) (node (node (lf 10256777027746147745798) (lf 1026938371845161046) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 94905178115550791936065562) (lf 1026933971449757774) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1040475) (lf 7010483402019495477262) (lf 1040475) (lf 1040475)) (lf 3211529)) (node (node (lf 270351) (lf 98962086723612) (lf 270351) (lf 270351)) (node (lf 97322144410151951708749891) (lf 9372063007504822370404) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15638257833) (lf 96767089967126) (lf 15638257833) (lf 15638257833)) (lf 3522881))) (node (node (node (lf 1368199) (lf 98964972404764) (lf 1368199) (lf 1368199)) (node (lf 11745452195) (lf 810743596478529582) (lf 11745452195) (lf 11745452195)) (node (lf 8707854109071898132620) (lf 124809335013408) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974899) (lf 127555697705016) (lf 974899) (lf 974899))) (node (node (lf 2214731789) (lf 1026922978548154426) (lf 2214731789) (lf 2214731789)) (node (lf 134702859493557) (lf 1116994970223018042) (lf 134702859493557) (lf 134702859493557)) (node (lf 972895731106496662) (lf 16846094424) (lf 972895731106496662) (lf 972895731106496662)) (lf 136905775456473)) (node (node (lf 10805780631) (lf 138547525812314) (lf 10805780631) (lf 10805780631)) (node (lf 33539064504349) (lf 1035945568885194836) (lf 33539064504349) (lf 33539064504349)) (node (lf 1013430876934635680) (lf 990896381156114446) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3277077)) (node (node (lf 6509830173) (lf 1008919572671741980) (lf 6509830173) (lf 6509830173)) (node (lf 918844288368394372) (lf 1022425976460066828) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 109412288176133264657432618) (lf 7010591495007622332442) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3244369))) (node (node (node (lf 1253521) (lf 102263641554988) (lf 1253521) (lf 1253521)) (node (lf 1433647) (lf 1026916379263664174) (lf 1433647) (lf 1433647)) (node (lf 936862535504150670) (lf 1022425978204897318) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2056371) (lf 118761215164496) (lf 2056371) (lf 2056371))) (node (node (lf 7674638256168252850316) (lf 1144026463994478597) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16577454265) (lf 7896134317226884448332) (lf 16577454265) (lf 16577454265)) (node (lf 123709622509721) (lf 990876589812301836) (lf 123709622509721) (lf 123709622509721)) (lf 1007675)) (node (node (lf 3959644171) (lf 1144039658738401380) (lf 3959644171) (lf 3959644171)) (node (lf 12685099188) (lf 1008923970718351446) (lf 12685099188) (lf 12685099188)) (node (lf 107598678076773038304280612) (lf 84672327663636) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227941)) (node (node (lf 55528894275619) (lf 126450683035676) (lf 55528894275619) (lf 55528894275619)) (node (lf 8486466157489772093574) (lf 1044959917650018318) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8389501029) (lf 990893083829141536) (lf 8389501029) (lf 8389501029)) (lf 3490139)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 102260621656108) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638077641) (lf 1022420479572934678) (lf 15638077641) (lf 15638077641)) (node (lf 2089199) (lf 8560118002699601379364) (lf 2089199) (lf 2089199))) (node (node (lf 7453250302387237781643) (lf 963865986829303854) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288719405) (lf 9371864822732938641460) (lf 3288719405) (lf 3288719405)) (node (lf 14027432081) (lf 1022424880169648188) (lf 14027432081) (lf 14027432081)) (lf 16980549813)) (node (node (lf 46732801187861) (lf 125353251864660) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622761) (lf 9372062994310682837068) (lf 12416622761) (lf 12416622761)) (node (lf 8523620443) (lf 6936642382528994508814) (lf 8523620443) (lf 8523620443)) (lf 1148555360443678910)) (node (node (lf 10478020867438799962132) (lf 125351036813340) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4228259873) (lf 1144039658134208602) (lf 4228259873) (lf 4228259873)) (node (lf 9076870067985174806694) (lf 990896381558767636) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359035))) (node (node (node (lf 303109) (lf 3473789) (lf 303109) (lf 303109)) (node (lf 11879653541) (lf 123151745499180) (lf 11879653541) (lf 11879653541)) (node (lf 12249124497688531386436) (lf 1044959918455324698) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 130857723298000) (lf 990899681972748336) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 81605370723237347941498886) (lf 1035926879268028468) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1482805) (lf 9371981916323250487348) (lf 1482805) (lf 1482805)) (node (lf 5973401683) (lf 1022431477910601798) (lf 5973401683) (lf 5973401683)) (lf 2089207)) (node (node (lf 1253401) (lf 1135024762768031830) (lf 1253401) (lf 1253401)) (node (lf 103916399583387) (lf 1144027563506221134) (lf 103916399583387) (lf 103916399583387)) (node (lf 1040463) (lf 6936714440123032567822) (lf 1040463) (lf 1040463)) (lf 3326217)) (node (node (lf 221207) (lf 102260219002908) (lf 221207) (lf 221207)) (node (lf 13624729795) (lf 9372081032898448162936) (lf 13624729795) (lf 13624729795)) (node (lf 136904835899593) (lf 990896381692985366) (lf 136904835899593) (lf 136904835899593)) (lf 3227973))) (node (node (node (lf 598033) (lf 117656804573212) (lf 598033) (lf 598033)) (node (lf 12550758539) (lf 837765194242801710) (lf 12550758539) (lf 12550758539)) (node (lf 5436465223) (lf 1022413883442593828) (lf 5436465223) (lf 5436465223)) (node (lf 111830139851395718072385586) (lf 990899682778054716) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5436088337) (lf 1135009369739460666) (lf 5436088337) (lf 5436088337)) (node (lf 134702859460757) (lf 8486466146488078221370) (lf 134702859460757) (lf 134702859460757)) (node (lf 1108003719927611542) (lf 16846225512) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 136905641107641)) (node (node (lf 12416393365) (lf 1135030260326170720) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860061) (lf 125351037190228) (lf 68723570860061) (lf 68723570860061)) (node (lf 1013430876934635680) (lf 107761669537806) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3293463)) (node (node (lf 15033704592) (lf 6040485916) (lf 15033704592) (lf 15033704592)) (node (lf 1026932878649892996) (lf 1044959917515800588) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1941707) (lf 7674701303260138422298) (lf 1941707) (lf 1941707)) (lf 3424597))) (node (node (node (lf 1646745) (lf 8926216236) (lf 1646745) (lf 1646745)) (node (lf 34637770711055) (lf 8412679163596036030510) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071970524325265550) (lf 16845684774) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 9224480056518695862450)) (node (node (lf 10134659219) (lf 963883578881130574) (lf 10134659219) (lf 10134659219)) (node (lf 12819161239) (lf 963882476215369804) (lf 12819161239) (lf 12819161239)) (node (lf 136904298930329) (lf 990879888347234316) (lf 136904298930329) (lf 136904298930329)) (lf 2072701)) (node (node (lf 102264984453258) (lf 1144040757645852677) (lf 102264984453258) (lf 102264984453258)) (node (lf 1564735) (lf 1135024762163773526) (lf 1564735) (lf 1564735)) (node (lf 134705812644005) (lf 7969714097152671875092) (lf 134705812644005) (lf 134705812644005)) (lf 3227943)) (node (node (lf 88253503491431971867082756) (lf 1135030259721961500) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416071) (lf 1022405086275698708) (lf 5436416071) (lf 5436416071)) (node (lf 8389500973) (lf 990895282852429856) (lf 8389500973) (lf 8389500973)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3539315) (lf 1204359) (lf 1204359)) (node (lf 3825541159) (lf 112156226453548) (lf 3825541159) (lf 3825541159)) (node (lf 6107537483) (lf 124809334931478) (lf 6107537483) (lf 6107537483)) (node (lf 16040911055) (lf 8560172045895129923620) (lf 16040911055) (lf 16040911055))) (node (node (lf 42334217707533) (lf 1116988374025961518) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702673) (lf 963869282075836468) (lf 11879702673) (lf 11879702673)) (node (lf 1728595) (lf 124809335242812) (lf 1728595) (lf 1728595)) (lf 8523817079)) (node (node (lf 83418980840616371656237060) (lf 138547391594580) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16711622809) (lf 1008919572671791182) (lf 16711622809) (lf 16711622809)) (node (lf 8523620431) (lf 6936651389728249266190) (lf 8523620431) (lf 8523620431)) (lf 3227907)) (node (node (lf 2214813719) (lf 95663149137948) (lf 2214813719) (lf 2214813719)) (node (lf 3825606689) (lf 1135043453861691482) (lf 3825606689) (lf 3825606689)) (node (lf 57731273498665) (lf 114359142055956) (lf 57731273498665) (lf 57731273498665)) (lf 3506491))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (node (lf 15637815465) (lf 139646433181740) (lf 15637815465) (lf 15637815465)) (node (lf 121510062301381) (lf 1022408385615937568) (lf 121510062301381) (lf 121510062301381)) (node (lf 130857454665904) (lf 14765391920) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 7600842263877932630150) (lf 1144013269854748677) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339638464533) (lf 918836584605384762) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839052823) (lf 16845946950) (lf 5839052823) (lf 5839052823)) (lf 2039929)) (node (node (lf 5972893719) (lf 123154228576346) (lf 5972893719) (lf 5972893719)) (node (lf 9224218816401005428890) (lf 9298185947122674466894) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510223393) (lf 6936804512115580141582) (lf 6510223393) (lf 6510223393)) (lf 3260685)) (node (node (lf 4228046863) (lf 1144016568389681180) (lf 4228046863) (lf 4228046863)) (node (lf 1613893) (lf 1022401787203895308) (lf 1613893) (lf 1613893)) (node (lf 909421) (lf 14765178902) (lf 909421) (lf 909421)) (lf 3293511))) (node (node (node (lf 1187975) (lf 136348368306204) (lf 1187975) (lf 1187975)) (node (lf 33538393350157) (lf 9371864819434403758126) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302181903) (lf 1022424878559035428) (lf 5302181903) (lf 5302181903)) (node (lf 2007251) (lf 114361826410556) (lf 2007251) (lf 2007251))) (node (node (lf 11879456911) (lf 112159112200268) (lf 11879456911) (lf 11879456911)) (node (lf 9002857885867424759956) (lf 1116994970223067194) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526963769429) (lf 6051198665889813790732) (lf 66526963769429) (lf 66526963769429)) (lf 1121531563521802424)) (node (node (lf 14564139161) (lf 1144037459715145824) (lf 14564139161) (lf 14564139161)) (node (lf 4094009373) (lf 139646433181780) (lf 4094009373) (lf 4094009373)) (node (lf 811043) (lf 14765113358) (lf 811043) (lf 811043)) (lf 3440925)) (node (node (lf 2885984291) (lf 136347495596060) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 1022401787338113038) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958091) (lf 114359544709146) (lf 1958091) (lf 1958091)) (lf 3211609))) (node (node (node (lf 1812045835) (lf 126452763508780) (lf 1812045835) (lf 1812045835)) (node (lf 97318524510351) (lf 1116988373153300526) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535523155985) (lf 1022431476434206768) (lf 44535523155985) (lf 44535523155985)) (lf 8121131093)) (node (node (lf 10403111059) (lf 113255738097671) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974287270054) (lf 8486466156383682871372) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1117012018962432152) (lf 90169349013516) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 1711436586065690684)) (node (node (lf 102264984453258) (lf 1135043454465704056) (lf 102264984453258) (lf 102264984453258)) (node (lf 516143) (lf 8486529212276024311894) (lf 516143) (lf 516143)) (node (lf 9003074085041039229092) (lf 6125057704176870785044) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3457325)) (node (node (lf 1026913085091496068) (lf 1135032458745249820) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7047028805) (lf 1022420479438716948) (lf 7047028805) (lf 7047028805)) (node (lf 1941709) (lf 7305793446681575456800) (lf 1941709) (lf 1941709)) (lf 3457381))))) (node (node (node (node (node (lf 548871) (lf 3457383) (lf 548871) (lf 548871)) (node (lf 10846892702916925472774) (lf 95663551791148) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14027399367) (lf 124809334915092) (lf 14027399367) (lf 14027399367)) (node (lf 8523735143) (lf 118757993938976) (lf 8523735143) (lf 8523735143))) (node (node (lf 11476770955) (lf 139647037456428) (lf 11476770955) (lf 11476770955)) (node (lf 105015105904783) (lf 9371972905825460846638) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027448525) (lf 15235153968) (lf 14027448525) (lf 14027448525)) (lf 7852564565)) (node (node (lf 7748434236364146507923) (lf 1135020364721520718) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 1035940071327088716) (lf 1515577) (lf 1515577)) (node (lf 138553499295948) (lf 990896381021896716) (lf 138553499295948) (lf 138553499295948)) (lf 1139548161054703804)) (node (node (lf 15944730714125) (lf 1144052852877934716) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325103) (lf 1035951066443415642) (lf 12819325103) (lf 12819325103)) (node (lf 57731273252903) (lf 90169885884436) (lf 57731273252903) (lf 57731273252903)) (lf 3522863))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 3825606697) (lf 117653516222508) (lf 3825606697) (lf 3825606697)) (node (lf 13758980235) (lf 1022408385213284378) (lf 13758980235) (lf 13758980235)) (node (lf 16040927441) (lf 103365233573926) (lf 16040927441) (lf 16040927441))) (node (node (lf 918813498284261508) (lf 918833288956182580) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11289668610479358230546) (lf 1008905279020679220) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 117661905731730) (lf 15235268670) (lf 117661905731730) (lf 117661905731730)) (lf 7986798679)) (node (node (lf 98966046916740) (lf 117656670388310) (lf 98966046916740) (lf 98966046916740)) (node (lf 94905178124558541550665770) (lf 9298122896727891165262) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 745559) (lf 990876589946519566) (lf 745559) (lf 745559)) (lf 3547567)) (node (node (lf 4228128791) (lf 918833285130780700) (lf 4228128791) (lf 4228128791)) (node (lf 1441184869865881632) (lf 9372063005305799114848) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 15638257893) (lf 7969714098252183502870) (lf 15638257893) (lf 15638257893)) (lf 3440961))) (node (node (node (lf 581639) (lf 138547391594503) (lf 581639) (lf 581639)) (node (lf 3959791659) (lf 1144040757645852716) (lf 3959791659) (lf 3959791659)) (node (lf 8707854109071898132676) (lf 1022425977802244128) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958515) (lf 7674737348549831868472) (lf 958515) (lf 958515))) (node (node (lf 2214731791) (lf 102263507550266) (lf 2214731791) (lf 2214731791)) (node (lf 93091568025198314593222676) (lf 9371873833230728282170) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 118211661586583) (lf 124809335472216) (lf 118211661586583) (lf 118211661586583)) (lf 13872496543863466164280)) (node (node (lf 5972959257) (lf 126450683035655) (lf 5972959257) (lf 5972959257)) (node (lf 4094124061) (lf 117653784674388) (lf 4094124061) (lf 4094124061)) (node (lf 123709890896033) (lf 990895281644470286) (lf 123709890896033) (lf 123709890896033)) (lf 3178773)) (node (node (lf 1318945) (lf 113255335444508) (lf 1318945) (lf 1318945)) (node (lf 55531042086981) (lf 1022420478901846028) (lf 55531042086981) (lf 55531042086981)) (node (lf 909355) (lf 90170288537626) (lf 909355) (lf 909355)) (lf 3490125))) (node (node (node (lf 1253509) (lf 95666437472300) (lf 1253509) (lf 1253509)) (node (lf 90673421238059478307651596) (lf 963865983540953134) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 113813078204559) (lf 16845668388) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023603) (lf 7674737355146901635140) (lf 2023603) (lf 2023603))) (node (node (lf 11879587985) (lf 1035940073407561804) (lf 11879587985) (lf 11879587985)) (node (lf 12416606359) (lf 9371981919621785370682) (lf 12416606359) (lf 12416606359)) (node (lf 103972048137830297584074776) (lf 82472767504396) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 1024123)) (node (node (lf 50031738724379) (lf 1144039658134208517) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570810909) (lf 1144040757645852756) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876069) (lf 5903651739295679725588) (lf 1876069) (lf 1876069)) (lf 3359011)) (node (node (lf 8338730055520019054755) (lf 1144031961552699420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7896134315035445444742) (lf 1022425976594284558) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056363) (lf 91270202834976) (lf 2056363) (lf 2056363)) (lf 3391835)))) (node (node (node (node (lf 548883) (lf 3457387) (lf 548883) (lf 548883)) (node (lf 11745419427) (lf 1008905279020367916) (lf 11745419427) (lf 11745419427)) (node (lf 14564270277) (lf 1022401787874983958) (lf 14564270277) (lf 14564270277)) (node (lf 8523735087) (lf 7010555471708161441828) (lf 8523735087) (lf 8523735087))) (node (node (lf 13624270987) (lf 927837189676056622) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715651726) (lf 8412553066105004310580) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027432137) (lf 12348842040) (lf 14027432137) (lf 14027432137)) (lf 16712114405)) (node (node (lf 29139004497941) (lf 117656670355540) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639529) (lf 9371954907919625748556) (lf 8120639529) (lf 8120639529)) (node (lf 138553499295948) (lf 14765096972) (lf 138553499295948) (lf 138553499295948)) (lf 2089087)) (node (node (lf 33537319477269) (lf 117653515894812) (lf 33537319477269) (lf 33537319477269)) (node (lf 139650796044462) (lf 1035953265466703962) (lf 139650796044462) (lf 139650796044462)) (node (lf 128108608413863) (lf 990895282047123476) (lf 128108608413863) (lf 128108608413863)) (lf 3424565))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 11879653543) (lf 139646433132588) (lf 11879653543) (lf 11879653543)) (node (lf 1679437) (lf 1022425977399590938) (lf 1679437) (lf 1679437)) (node (lf 15906709681) (lf 101166881374256) (lf 15906709681) (lf 15906709681))) (node (node (lf 5301739535) (lf 98964972716084) (lf 5301739535) (lf 5301739535)) (node (lf 1466531) (lf 9371954894725486215220) (lf 1466531) (lf 1466531)) (node (lf 12544308436063486623764) (lf 15235317828) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2040055)) (node (node (lf 14429659287) (lf 1035945571099918422) (lf 14429659287) (lf 14429659287)) (node (lf 105016045559979) (lf 1035941170838716494) (lf 105016045559979) (lf 105016045559979)) (node (lf 8523538511) (lf 990879888481452046) (lf 8523538511) (lf 8523538511)) (lf 3227913)) (node (node (lf 516129) (lf 1026919677798285340) (lf 516129) (lf 516129)) (node (lf 13356277955) (lf 9372081021903331885156) (lf 13356277955) (lf 13356277955)) (node (lf 16712016101) (lf 101165136543766) (lf 16712016101) (lf 16712016101)) (lf 3547567))) (node (node (node (lf 1630343) (lf 98965106622492) (lf 1630343) (lf 1630343)) (node (lf 12550791339) (lf 9371756733043346669614) (lf 12550791339) (lf 12550791339)) (node (lf 8707854107422429315212) (lf 1044959918857977888) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811091) (lf 7969849227131725791292) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 1035930177937129530) (lf 3288473613) (lf 3288473613)) (node (lf 101716973625493) (lf 1144016568389894202) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108004270019068054) (lf 1859804) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 136905775456441)) (node (node (lf 12416393367) (lf 139646903238746) (lf 12416393367) (lf 12416393367)) (node (lf 68723570860085) (lf 1117010363385823316) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709823844512) (lf 104463134605326) (lf 123709823844512) (lf 123709823844512)) (lf 3162391)) (node (node (lf 10805772432) (lf 1026933971449659420) (lf 10805772432) (lf 10805772432)) (node (lf 8412634141899923931268) (lf 1022431474018287628) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958125) (lf 101165404979226) (lf 1958125) (lf 1958125)) (lf 3260753))) (node (node (node (lf 1384593) (lf 112159112134700) (lf 1384593) (lf 1384593)) (node (lf 34637904994343) (lf 1035923578652622894) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781587041621250719886) (lf 1022435873809694758) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1859795) (lf 14765654096) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 1144026464464650316) (lf 1543675923) (lf 1543675923)) (node (lf 12416508055) (lf 927853679464792140) (lf 12416508055) (lf 12416508055)) (node (lf 136903762043081) (lf 84671790792716) (lf 136903762043081) (lf 136903762043081)) (lf 2072827)) (node (node (lf 6107389979) (lf 1117019160351539302) (lf 6107389979) (lf 6107389979)) (node (lf 138551150198964) (lf 1026938369496268886) (lf 138551150198964) (lf 138551150198964)) (node (lf 107598678076771388835266596) (lf 6493974571253223391252) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309861)) (node (node (lf 55528357437477) (lf 136347495645212) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466157489704943750) (lf 15234875406) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315693645) (lf 101165807632416) (lf 7315693645) (lf 7315693645)) (lf 3539291)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 1026922976333217836) (lf 1384489) (lf 1384489)) (node (lf 15638143177) (lf 1022425977131155478) (lf 15638143177) (lf 15638143177)) (node (lf 1958095) (lf 101166076067876) (lf 1958095) (lf 1958095))) (node (node (lf 1155085) (lf 95666437832750) (lf 1155085) (lf 1155085)) (node (lf 3288702993) (lf 927840485325258804) (lf 3288702993) (lf 3288702993)) (node (lf 15101206729) (lf 1130512370738184252) (lf 15101206729) (lf 15101206729)) (lf 16443547829)) (node (node (lf 83417800140907063963435012) (lf 126452763508820) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416622745) (lf 9372081008709192351820) (lf 12416622745) (lf 12416622745)) (node (lf 794715) (lf 990873291411587086) (lf 794715) (lf 794715)) (lf 140204511772862)) (node (node (lf 10478020867438799962124) (lf 138546786959388) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4094107697) (lf 1117019159478976602) (lf 4094107697) (lf 4094107697)) (node (lf 1908841) (lf 104463537258516) (lf 1908841) (lf 1908841)) (lf 3391803))) (node (node (node (lf 565253) (lf 3506557) (lf 565253) (lf 565253)) (node (lf 12416524453) (lf 125351037190188) (lf 12416524453) (lf 12416524453)) (node (lf 12249124496039062568972) (lf 15234973722) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 130857723297968) (lf 107763951239216) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 96216999387275) (lf 1116991672560844852) (lf 96216999387275) (lf 96216999387275)) (node (lf 29140480991253) (lf 9372062981116543303732) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973401671) (lf 1022435875957178438) (lf 5973401671) (lf 5973401671)) (lf 16577781975)) (node (node (lf 1677910037) (lf 1135024762902249558) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150620029098) (lf 9150593980134220103758) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 90169483231246) (lf 1843297) (lf 1843297)) (lf 3178765)) (node (node (lf 4228079631) (lf 102260621656092) (lf 4228079631) (lf 4228079631)) (node (lf 14161600707) (lf 1022395190134030348) (lf 14161600707) (lf 14161600707)) (node (lf 16712016073) (lf 104463671476246) (lf 16712016073) (lf 16712016073)) (lf 3342661))) (node (node (node (lf 598057) (lf 8926216220) (lf 598057) (lf 598057)) (node (lf 837765199679471754) (lf 9297996778346138517550) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535523106831) (lf 1022418281489170468) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023669) (lf 107764756545596) (lf 2023669) (lf 2023669))) (node (node (lf 5436219409) (lf 1144016568860000314) (lf 5436219409) (lf 5436219409)) (node (lf 134702322458773) (lf 1008908577555562554) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777753) (lf 990869992742436876) (lf 1777753) (lf 1777753)) (lf 136904835801273)) (node (node (lf 14563877013) (lf 1135030260460388448) (lf 14563877013) (lf 14563877013)) (node (lf 4094074925) (lf 126450683035732) (lf 4094074925) (lf 4094074925)) (node (lf 827491) (lf 108861181181966) (lf 827491) (lf 827491)) (lf 3326231)) (node (node (lf 123156108083344) (lf 123151745450012) (lf 123156108083344) (lf 123156108083344)) (node (lf 1630279) (lf 15234859020) (lf 1630279) (lf 1630279)) (node (lf 1941675) (lf 990896381961420826) (lf 1941675) (lf 1941675)) (lf 3473749))) (node (node (node (lf 1646761) (lf 6040158215) (lf 1646761) (lf 1646761)) (node (lf 91277957943850287122169894) (lf 1008901980485795886) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1712209) (lf 1022420481317765168) (lf 1712209) (lf 1712209)) (lf 2007157)) (node (node (lf 10403094675) (lf 963883579015348302) (lf 10403094675) (lf 10403094675)) (node (lf 16577454231) (lf 112156226519116) (lf 16577454231) (lf 16577454231)) (node (lf 1117015867454570696) (lf 87970325725196) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 1711436586065756268)) (node (node (lf 10403070090) (lf 1144040758115811430) (lf 10403070090) (lf 10403070090)) (node (lf 4228341807) (lf 1144031961552732246) (lf 4228341807) (lf 4228341807)) (node (lf 128108474179749) (lf 990879888884105236) (lf 128108474179749) (lf 128108474179749)) (lf 3309863)) (node (node (lf 88255274414891845003001860) (lf 1144037459110920220) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286983) (lf 1022407285298987028) (lf 5973286983) (lf 5973286983)) (node (lf 7315497005) (lf 103364830920736) (lf 7315497005) (lf 7315497005)) (lf 3375461)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 7046766631) (lf 1008918473160097836) (lf 7046766631) (lf 7046766631)) (node (lf 6107553867) (lf 15234940950) (lf 6107553867) (lf 6107553867)) (node (lf 16040911023) (lf 107763145932836) (lf 16040911023) (lf 16040911023))) (node (node (lf 42334217805837) (lf 1135002772535476270) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318457376912) (lf 98962086985780) (lf 97318457376912) (lf 97318457376912)) (node (lf 5839167571) (lf 1044959920737026108) (lf 5839167571) (lf 5839167571)) (lf 8121147495)) (node (node (lf 99516071190675) (lf 139646433132549) (lf 99516071190675) (lf 99516071190675)) (node (lf 136901614280873) (lf 1144027563506171982) (lf 136901614280873) (lf 136901614280873)) (node (lf 794703) (lf 990874390923231246) (lf 794703) (lf 794703)) (lf 3260675)) (node (node (lf 2214813711) (lf 963865983540641820) (lf 2214813711) (lf 2214813711)) (node (lf 11806195463340117327904) (lf 1144050653250650202) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 66527500755017) (lf 14765162516) (lf 66527500755017) (lf 66527500755017)) (lf 3522875))) (node (node (node (lf 1613957) (lf 3408255) (lf 1613957) (lf 1613957)) (node (lf 15637881001) (lf 1135030259721961516) (lf 15637881001) (lf 15637881001)) (node (lf 114912724033677) (lf 1022413883174158368) (lf 114912724033677) (lf 114912724033677)) (node (lf 129757943038128) (lf 127555160834096) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 927837190414786694) (lf 1144013270325116980) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 33538661720085) (lf 9371864826031473524794) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441748167) (lf 1022435876628267088) (lf 119311441748167) (lf 119311441748167)) (lf 66528440295513)) (node (node (lf 2214797333) (lf 123154362794074) (lf 2214797333) (lf 2214797333)) (node (lf 9224227823600260169882) (lf 9371972923417646891086) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287299617) (lf 7010591488410552565774) (lf 53332287299617) (lf 53332287299617)) (lf 3293453)) (node (node (lf 188431) (lf 963882476215304220) (lf 188431) (lf 188431)) (node (lf 55530505150531) (lf 1022405085738827788) (lf 55530505150531) (lf 55530505150531)) (node (lf 893003) (lf 6493974574551758274586) (lf 893003) (lf 893003)) (lf 3342663))) (node (node (node (lf 1253511) (lf 138547391594524) (lf 1253511) (lf 1253511)) (node (lf 33538124849165) (lf 927837186387722286) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364581849158054887438) (lf 1130511269615927332) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2007219) (lf 118759872987196) (lf 2007219) (lf 2007219))) (node (node (lf 14026940559) (lf 963882479369502796) (lf 14026940559) (lf 14026940559)) (node (lf 9002839869819446395028) (lf 1144016568389943354) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426865737) (lf 7969660049559096819724) (lf 66526426865737) (lf 66526426865737)) (lf 9187586568371679461560)) (node (node (lf 7969822190145161576596) (lf 1035953267547095140) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8389107757) (lf 1026943867054456916) (lf 8389107757) (lf 8389107757)) (node (lf 1876195) (lf 127552879132686) (lf 1876195) (lf 1876195)) (lf 3473693)) (node (node (lf 3422855203) (lf 139646433132572) (lf 3422855203) (lf 3422855203)) (node (lf 98531217821732469624815622) (lf 1022405085873045518) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958059) (lf 118757591285786) (lf 1958059) (lf 1958059)) (lf 3227993))) (node (node (node (lf 2885787659) (lf 136348368306220) (lf 2885787659) (lf 2885787659)) (node (lf 105015240155303) (lf 1144009971320176686) (lf 105015240155303) (lf 105015240155303)) (node (lf 101553310987325458780586000) (lf 1022435874480783408) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8121131061)) (node (node (lf 12013723795) (lf 113258758094926) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974287270038) (lf 9150548943038434689100) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9150593986187843141784) (lf 96766418878476) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 14020088513050675347516)) (node (node (lf 102264984453258) (lf 1144050653250650117) (lf 102264984453258) (lf 102264984453258)) (node (lf 8523341871) (lf 9371972927815693402198) (lf 8523341871) (lf 8523341871)) (node (lf 8707908163813707907236) (lf 6936714443421567451156) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3506477)) (node (node (lf 8412526037914533249156) (lf 1144039658134208540) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973352521) (lf 1022424877485293588) (lf 5973352521) (lf 5973352521)) (node (lf 16980484325) (lf 7674728328156437577760) (lf 16980484325) (lf 16980484325)) (lf 3506533))))) (node (node (node (node (node (lf 155659) (lf 3359083) (lf 155659) (lf 155659)) (node (lf 88859811084653856798556166) (lf 1144009971319816236) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270279) (lf 1044959918052671508) (lf 14564270279) (lf 14564270279)) (node (lf 7449927759) (lf 14765260832) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624254603) (lf 810743599364210734) (lf 13624254603) (lf 13624254603)) (node (lf 105015105872015) (lf 9371981913024715604014) (lf 105015105872015) (lf 105015105872015)) (node (lf 15101206735) (lf 16845766704) (lf 15101206735) (lf 15101206735)) (lf 7852564533)) (node (node (lf 1220629) (lf 1144027563976278094) (lf 1220629) (lf 1220629)) (node (lf 3825639465) (lf 1117004865827717196) (lf 3825639465) (lf 3825639465)) (node (lf 15034196172) (lf 104463000387596) (lf 15034196172) (lf 15034196172)) (lf 1139548161054572732)) (node (node (lf 33537051025429) (lf 98959536521244) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325179) (lf 1117015860944044122) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563847118798918) (lf 96766955749396) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309873))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 7046832169) (lf 6040485932) (lf 7046832169) (lf 7046832169)) (node (lf 13893198019) (lf 1022413882771505178) (lf 13893198019) (lf 13893198019)) (node (lf 16040927409) (lf 104464745218086) (lf 16040927409) (lf 16040927409))) (node (node (lf 112159649513604) (lf 98964972666932) (lf 112159649513604) (lf 112159649513604)) (node (lf 1482931) (lf 1116991671688183860) (lf 1482931) (lf 1482931)) (node (lf 48933972369429) (lf 16845881406) (lf 48933972369429) (lf 48933972369429)) (lf 17114800375)) (node (node (lf 98966248267908) (lf 1008923973335646294) (lf 98966248267908) (lf 98966248267908)) (node (lf 94905178124558541550665754) (lf 9371909873022863589454) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8523571279) (lf 84671925010446) (lf 8523571279) (lf 8523571279)) (lf 3383707)) (node (node (lf 270359) (lf 98961684070428) (lf 270359) (lf 270359)) (node (lf 1597507) (lf 9372081019704308629600) (lf 1597507) (lf 1597507)) (node (lf 136904835916005) (lf 990879889018322966) (lf 136904835916005) (lf 136904835916005)) (lf 3473729))) (node (node (node (lf 1171591) (lf 8925839388) (lf 1171591) (lf 1171591)) (node (lf 3020251147) (lf 1144050653250650156) (lf 3020251147) (lf 3020251147)) (node (lf 8117504253868195217548) (lf 1022431475360464928) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974947) (lf 108863999754296) (lf 974947) (lf 974947))) (node (node (lf 3288473615) (lf 102263507599418) (lf 3288473615) (lf 3288473615)) (node (lf 103916265447589) (lf 102260621869114) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116066455) (lf 1044959922616074328) (lf 135804116066455) (lf 135804116066455)) (lf 13872496543863466033208)) (node (node (lf 5973155865) (lf 136348368306266) (lf 5973155865) (lf 5973155865)) (node (lf 8389107771) (lf 1008923970718318676) (lf 8389107771) (lf 8389107771)) (node (lf 123709622460577) (lf 103363622961166) (lf 123709622460577) (lf 123709622460577)) (lf 3195157)) (node (node (lf 270365) (lf 963883575726948380) (lf 270365) (lf 270365)) (node (lf 97926090784102505085681668) (lf 1022424876948422668) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 811051) (lf 91269800181786) (lf 811051) (lf 811051)) (lf 3457359))) (node (node (node (lf 1384581) (lf 98964972404780) (lf 1384581) (lf 1384581)) (node (lf 90673421238057828838834188) (lf 95663552102446) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 131405532684431) (lf 1130506871703568422) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056419) (lf 14765555780) (lf 2056419) (lf 2056419))) (node (node (lf 14027071633) (lf 1117004866700378188) (lf 14027071633) (lf 14027071633)) (node (lf 12819308711) (lf 9372080998813587701818) (lf 12819308711) (lf 12819308711)) (node (lf 103972048137830297449857048) (lf 6789095450437302304780) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 1040507)) (node (node (lf 3959644179) (lf 1144039658604183652) (lf 3959644179) (lf 3959644179)) (node (lf 68723570745373) (lf 1144050653250650196) (lf 68723570745373) (lf 68723570745373)) (node (lf 57731139018789) (lf 6789095454835348815892) (lf 57731139018789) (lf 57731139018789)) (lf 3424547)) (node (node (lf 1351717) (lf 123151745499164) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 1022431474152505358) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1663147) (lf 96767761055776) (lf 1663147) (lf 1663147)) (lf 3440987)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506539) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 1135006070465789996) (lf 15503515811) (lf 15503515811)) (node (lf 15638012101) (lf 1022405086409916438) (lf 15638012101) (lf 15638012101)) (node (lf 7449731119) (lf 96768029491236) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476885643) (lf 95666437783598) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 9297996781644673400884) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101206733) (lf 15235219512) (lf 15101206733) (lf 15101206733)) (lf 16712114357)) (node (node (lf 46731190542357) (lf 8926216276) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639513) (lf 9371972922318135263308) (lf 8120639513) (lf 8120639513)) (node (lf 6510305367) (lf 5682263785514463297550) (lf 6510305367) (lf 6510305367)) (lf 14093884496544902529086)) (node (node (lf 33537319477261) (lf 6040158236) (lf 33537319477261) (lf 33537319477261)) (node (lf 4228325425) (lf 1117018059967332442) (lf 4228325425) (lf 4228325425)) (node (lf 9076870068535266394310) (lf 103364025614356) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473717))) (node (node (node (lf 106501) (lf 3416479) (lf 106501) (lf 106501)) (node (lf 12416524455) (lf 117653784674348) (lf 12416524455) (lf 12416524455)) (node (lf 42336231399437) (lf 1022431474957811738) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906513073) (lf 103365904662576) (lf 15906513073) (lf 15906513073))) (node (node (lf 43433863536651) (lf 1026919680013271092) (lf 43433863536651) (lf 43433863536651)) (node (lf 1466515) (lf 9298185932829023305780) (lf 1466515) (lf 1466515)) (node (lf 12544308434414017740820) (lf 13154345028) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 17114783975)) (node (node (lf 14429642899) (lf 1117010364258517078) (lf 14429642899) (lf 14429642899)) (node (lf 105016045559963) (lf 1117005965339344974) (lf 105016045559963) (lf 105016045559963)) (node (lf 712783) (lf 87970459942926) (lf 712783) (lf 712783)) (lf 3260681)) (node (node (lf 1812127759) (lf 1135006070465789980) (lf 1812127759) (lf 1812127759)) (node (lf 13624713411) (lf 9372063008604333998182) (lf 13624713411) (lf 13624713411)) (node (lf 15638241481) (lf 990895282181341206) (lf 15638241481) (lf 15638241481)) (lf 3490115))) (node (node (node (lf 204817) (lf 102263507337244) (lf 204817) (lf 204817)) (node (lf 11745452171) (lf 7600896323561772761134) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898083468) (lf 15235022880) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811059) (lf 990896384243122236) (lf 811059) (lf 811059))) (node (node (lf 5435957261) (lf 1116994971095728186) (lf 5435957261) (lf 5435957261)) (node (lf 134702591025301) (lf 963872580879171642) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076770979996205891734) (lf 2056412) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 136905641238745)) (node (node (lf 14563877015) (lf 139647037456474) (lf 14563877015) (lf 14563877015)) (node (lf 33539064438813) (lf 1144031961552699476) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709823778976) (lf 7305793436785970806798) (lf 123709823778976) (lf 123709823778976)) (lf 3211543)) (node (node (lf 123156108083344) (lf 1144027563506122780) (lf 123156108083344) (lf 123156108083344)) (node (lf 1026930679425286276) (lf 1022435872064864268) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941731) (lf 103364428267546) (lf 1941731) (lf 1941731)) (lf 3342673))) (node (node (node (lf 1646737) (lf 113258623778860) (lf 1646737) (lf 1646737)) (node (lf 26941189316623) (lf 1144009971320127534) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071971074416656526) (lf 1044959919260631078) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1859763) (lf 14765719640) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 1144026463994478599) (lf 1812111379) (lf 1812111379)) (node (lf 12819259543) (lf 8265069198701746569292) (lf 12819259543) (lf 12819259543)) (node (lf 136903762043033) (lf 6051252709085342334988) (lf 136903762043033) (lf 136903762043033)) (lf 2089211)) (node (node (lf 50031738707987) (lf 1135033558861054054) (lf 50031738707987) (lf 50031738707987)) (node (lf 16912982202) (lf 1035945568885227606) (lf 16912982202) (lf 16912982202)) (node (lf 130307766132933) (lf 6789122476433113088020) (lf 130307766132933) (lf 130307766132933)) (lf 3162407)) (node (node (lf 55528894308389) (lf 138546787336220) (lf 55528894308389) (lf 55528894308389)) (node (lf 1646665) (lf 16845488142) (lf 1646665) (lf 1646665)) (node (lf 7315693613) (lf 7674692299359418548256) (lf 7315693613) (lf 7315693613)) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 1597573) (lf 1597573)) (node (lf 2751782949) (lf 1135009369000722476) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 1022431474689376278) (lf 1663051) (lf 1663051)) (node (lf 1958063) (lf 103365099356196) (lf 1958063) (lf 1958063))) (node (node (lf 42333143932939) (lf 1026916381478387758) (lf 42333143932939) (lf 42333143932939)) (node (lf 11215841098488869093392) (lf 9150512901047276126260) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101206673) (lf 1022431477239513148) (lf 15101206673) (lf 15101206673)) (lf 1135043461982748852)) (node (node (lf 83418980732527781374738436) (lf 136348368306260) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16711622837) (lf 963883575726997582) (lf 16711622837) (lf 16711622837)) (node (lf 8523620439) (lf 8559955861018387841038) (lf 8523620439) (lf 8523620439)) (lf 1148555360443678910)) (node (node (lf 10478020865789331144716) (lf 139646432804892) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094107681) (lf 1135033558256894042) (lf 4094107681) (lf 4094107681)) (node (lf 66527500755045) (lf 990906277163565076) (lf 66527500755045) (lf 66527500755045)) (lf 3440955))) (node (node (node (lf 1155205) (lf 3539325) (lf 1155205) (lf 1155205)) (node (lf 15637749925) (lf 126450683035692) (lf 15637749925) (lf 15637749925)) (node (lf 121510062301387) (lf 16845586458) (lf 121510062301387) (lf 121510062301387)) (node (lf 1071986469257216176) (lf 114361021104176) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 783705509597364358) (lf 1116991671687872519) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 33538930286629) (lf 9372080995515052818484) (lf 33538930286629) (lf 33538930286629)) (node (lf 5973401623) (lf 1044959921408114758) (lf 5973401623) (lf 5973401623)) (lf 2023655)) (node (node (lf 2214797335) (lf 1144031962022789206) (lf 2214797335) (lf 2214797335)) (node (lf 9224227824150620029082) (lf 9298167932724164952142) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510288977) (lf 91268994875406) (lf 6510288977) (lf 6510288977)) (lf 3195149)) (node (node (lf 221199) (lf 1026922976333217820) (lf 221199) (lf 221199)) (node (lf 14161633475) (lf 1022398488668962828) (lf 14161633475) (lf 14161633475)) (node (lf 16712016041) (lf 107762206408726) (lf 16712016041) (lf 16712016041)) (lf 3162439))) (node (node (node (lf 79791760605869320014184452) (lf 123154228576284) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 24741897609229) (lf 9371783754641110941742) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 1022420480512458788) (lf 7449747535) (lf 7449747535)) (node (lf 2056437) (lf 108864268189756) (lf 2056437) (lf 2056437))) (node (node (lf 9731956877) (lf 1144016568994218042) (lf 9731956877) (lf 9731956877)) (node (lf 6936804533563976614036) (lf 1026922976333479994) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348821) (lf 5682263784414951669772) (lf 53332287348821) (lf 53332287348821)) (lf 1121531563521933528)) (node (node (lf 12416458905) (lf 1144037459580928096) (lf 12416458905) (lf 12416458905)) (node (lf 4094074909) (lf 136347495645268) (lf 4094074909) (lf 4094074909)) (node (lf 843875) (lf 114358739402766) (lf 843875) (lf 843875)) (lf 3375389)) (node (node (lf 123156108083344) (lf 125351037141020) (lf 123156108083344) (lf 123156108083344)) (node (lf 56630687948871) (lf 16845471756) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958115) (lf 104463939911706) (lf 1958115) (lf 1958115)) (lf 3490133))) (node (node (node (lf 7379454317793767374980) (lf 123154228576300) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957943850287122169870) (lf 1026916379263713326) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523156041) (lf 1022424879364341808) (lf 44535523156041) (lf 44535523156041)) (lf 8389599349)) (node (node (lf 12013707411) (lf 113255738097669) (lf 12013707411) (lf 12013707411)) (node (lf 16577257623) (lf 1144026463994544204) (lf 16577257623) (lf 16577257623)) (node (lf 1008925627905540248) (lf 6936714439023520940044) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 14020088513050675347516)) (node (node (lf 12483518610) (lf 1144040757645852679) (lf 12483518610) (lf 12483518610)) (node (lf 516155) (lf 9298167937122211463254) (lf 516155) (lf 516155)) (node (lf 134705543946405) (lf 8560009907512451268628) (lf 134705543946405) (lf 134705543946405)) (lf 3375405)) (node (node (lf 125906229436579) (lf 1035953265466703900) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436416069) (lf 1022413882368851988) (lf 5436416069) (lf 5436416069)) (node (lf 1941733) (lf 990896382364074016) (lf 1941733) (lf 1941733)) (lf 3391845)))) (node (node (node (node (lf 1204363) (lf 3375481) (lf 1204363) (lf 1204363)) (node (lf 3288670245) (lf 1144026463994478636) (lf 3288670245) (lf 3288670245)) (node (lf 6107521035) (lf 16845553686) (lf 6107521035) (lf 6107521035)) (node (lf 17114718415) (lf 8560262117887677497380) (lf 17114718415) (lf 17114718415))) (node (node (lf 80999653353768227677749252) (lf 1144009971790233646) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 1144013269855010868) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 1130531062436134972) (lf 6107603027) (lf 6107603027)) (lf 8121147479)) (node (node (lf 810731505810817156) (lf 139646903238740) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 136901614280857) (lf 963883575995449422) (lf 136901614280857) (lf 136901614280857)) (node (lf 1040481) (lf 82472901722126) (lf 1040481) (lf 1040481)) (lf 3416479)) (node (node (lf 4228128795) (lf 95663551791132) (lf 4228128795) (lf 4228128795)) (node (lf 1441185969646010416) (lf 1144052852273938522) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 66527500754985) (lf 6936669408524805292054) (lf 66527500754985) (lf 66527500754985)) (lf 3350935))) (node (node (node (lf 122887) (lf 3441023) (lf 122887) (lf 122887)) (node (lf 1400875) (lf 1144037459110920236) (lf 1400875) (lf 1400875)) (node (lf 121510062301325) (lf 1022418281220735008) (lf 121510062301325) (lf 121510062301325)) (node (lf 974965) (lf 990895284463042616) (lf 974965) (lf 974965))) (node (node (lf 927837190347636870) (lf 1144013269854748679) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 93091568025198314593337380) (lf 927843783860142138) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441748119) (lf 1044959922079203408) (lf 119311441748119) (lf 119311441748119)) (lf 66528440295481)) (node (node (lf 3825410069) (lf 125353251864666) (lf 3825410069) (lf 3825410069)) (node (lf 1548349) (lf 9371981930616901648462) (lf 1548349) (lf 1548349)) (node (lf 1585320401054597152) (lf 7305739393590442262542) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3326221)) (node (node (lf 516119) (lf 112156226453532) (lf 516119) (lf 516119)) (node (lf 55531042021443) (lf 1022407284762116108) (lf 55531042021443) (lf 55531042021443)) (node (lf 892971) (lf 7010483408616565243930) (lf 892971) (lf 892971)) (lf 3375437))) (node (node (node (lf 1384583) (lf 139646903238684) (lf 1384583) (lf 1384583)) (node (lf 59926403915789) (lf 927837186790375470) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858300559) (lf 1022431475628900388) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056439) (lf 14765490236) (lf 2056439) (lf 2056439))) (node (node (lf 10805715085) (lf 112159112249420) (lf 10805715085) (lf 10805715085)) (node (lf 9002857884217955877012) (lf 9371954898024021098554) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426865689) (lf 990873291277369356) (lf 66526426865689) (lf 66526426865689)) (lf 1121531562716496056)) (node (node (lf 1269787) (lf 1117018060839911524) (lf 1269787) (lf 1269787)) (node (lf 8389107741) (lf 1135030259721961556) (lf 8389107741) (lf 8389107741)) (node (lf 1892579) (lf 5903633724897170210836) (lf 1892579) (lf 1892579)) (lf 3490077)) (node (node (lf 87650737709102135901454371) (lf 117653784674332) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 118211393151171) (lf 1022408384407977998) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859787) (lf 14765211674) (lf 1859787) (lf 1859787)) (lf 3277145))) (node (node (node (lf 5033287691) (lf 138547391594540) (lf 5033287691) (lf 5033287691)) (node (lf 97318524477583) (lf 9298167915131978907694) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396644407632502259728) (lf 124809335144496) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 8389566565)) (node (node (lf 14161207443) (lf 1008919575154917454) (lf 14161207443) (lf 14161207443)) (node (lf 1107986675349635222) (lf 9298122895628379537484) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1117015867454455960) (lf 101164465455116) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 1711436585663037500)) (node (node (lf 18143888236565) (lf 1144050653720461432) (lf 18143888236565) (lf 18143888236565)) (node (lf 1040447) (lf 9298276023513268551766) (lf 1040447) (lf 1040447)) (node (lf 9003074083391570215076) (lf 7231862348601457147924) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522861)) (node (node (lf 1026919682161262724) (lf 1144040757645852700) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7047094345) (lf 1130511268542185492) (lf 7047094345) (lf 7047094345)) (node (lf 15906676941) (lf 990899680899006496) (lf 15906676941) (lf 15906676941)) (lf 3539301))))) (node (node (node (node (node (lf 548875) (lf 3391851) (lf 548875) (lf 548875)) (node (lf 10847144904496058220550) (lf 837768490630152236) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15638012103) (lf 15234924564) (lf 15638012103) (lf 15638012103)) (node (lf 7449927727) (lf 6789194542823244169252) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403045515) (lf 837765197128482862) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959783715651750) (lf 9372062977818008420398) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448465) (lf 1022420481854636088) (lf 14027448465) (lf 14027448465)) (lf 7852433461)) (node (node (lf 29139004465171) (lf 1144027563506122759) (lf 29139004465171) (lf 29139004465171)) (node (lf 8120639541) (lf 1135019264605634636) (lf 8120639541) (lf 8120639541)) (node (lf 16913268957) (lf 107761535320076) (lf 16913268957) (lf 16913268957)) (lf 1139548160517701820)) (node (node (lf 33537051025421) (lf 102258474057756) (lf 33537051025421) (lf 33537051025421)) (node (lf 140200551866543) (lf 1135030259721961562) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563847118798886) (lf 101165002326036) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195187))) (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 7046897705) (lf 123151745450028) (lf 7046897705) (lf 7046897705)) (node (lf 13893197963) (lf 1022420479841370138) (lf 13893197963) (lf 13893197963)) (node (lf 16040730801) (lf 108862791794726) (lf 16040730801) (lf 16040730801))) (node (node (lf 112159850864772) (lf 98961684070407) (lf 112159850864772) (lf 112159850864772)) (node (lf 12550840499) (lf 1144013269855060020) (lf 12550840499) (lf 12550840499)) (node (lf 48933972254741) (lf 1022425980218163268) (lf 48933972254741) (lf 48933972254741)) (lf 16712130791)) (node (node (lf 1237015) (lf 1026938371710943318) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 1008919572671840334) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 745551) (lf 6051252710184853962766) (lf 745551) (lf 745551)) (lf 3178761)) (node (node (lf 4228128783) (lf 963869282075574300) (lf 4228128783) (lf 4228128783)) (node (lf 4765294659) (lf 9371981942711529554020) (lf 4765294659) (lf 4765294659)) (node (lf 16712016103) (lf 87970996813846) (lf 16712016103) (lf 16712016103)) (lf 3506497))) (node (node (node (lf 1237127) (lf 95666437472284) (lf 1237127) (lf 1237127)) (node (lf 3959808043) (lf 1144052852273938476) (lf 3959808043) (lf 3959808043)) (node (lf 8707800064226900869260) (lf 1022435873407041568) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974931) (lf 118759604551736) (lf 974931) (lf 974931))) (node (node (lf 5435957263) (lf 1008908580038639674) (lf 5435957263) (lf 5435957263)) (node (lf 103916265447573) (lf 1008908577555513402) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108004270019068102) (lf 15235481688) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 13872496542763149099064)) (node (node (lf 10268893333) (lf 138547391594586) (lf 10268893333) (lf 10268893333)) (node (lf 33539064504365) (lf 1026938369496236116) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709823844560) (lf 7231979438893234110478) (lf 123709823844560) (lf 123709823844560)) (lf 3227925)) (node (node (lf 794657) (lf 113255738097692) (lf 794657) (lf 794657)) (node (lf 97926681115943860034904068) (lf 1130511268005314572) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 614443) (lf 96767358402586) (lf 614443) (lf 614443)) (lf 3211601))) (node (node (node (lf 1646725) (lf 102263507337260) (lf 1646725) (lf 1646725)) (node (lf 90673421238059478307602444) (lf 1008901980485746734) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1071971074416656582) (lf 1022424878693253158) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2056403) (lf 114362497499206) (lf 2056403) (lf 2056403))) (node (node (lf 14027202705) (lf 1135019265209892940) (lf 14027202705) (lf 14027202705)) (node (lf 12819308695) (lf 927853679062138956) (lf 12819308695) (lf 12819308695)) (node (lf 136904298930391) (lf 7010456379322219577356) (lf 136904298930391) (lf 136904298930391)) (lf 1007707)) (node (node (lf 6107127827) (lf 1144039658134208519) (lf 6107127827) (lf 6107127827)) (node (lf 139100906021045) (lf 1144052852273938516) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678076773038304280644) (lf 990876590349172756) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195173)) (node (node (lf 55528357404707) (lf 125351037190172) (lf 55528357404707) (lf 55528357404707)) (node (lf 8486466154191170060422) (lf 124809334865934) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9224444023323630321834) (lf 7010591498306157215776) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3473755)))) (node (node (node (node (lf 1138821) (lf 3539307) (lf 1138821) (lf 1138821)) (node (lf 15503581351) (lf 1144013269854748716) (lf 15503581351) (lf 15503581351)) (node (lf 14564335817) (lf 1022413882503069718) (lf 14564335817) (lf 14564335817)) (node (lf 1958119) (lf 6936804524210208047140) (lf 1958119) (lf 1958119))) (node (node (lf 13624369291) (lf 963865986695086126) (lf 13624369291) (lf 13624369291)) (node (lf 1450033) (lf 918833286070501428) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 16845832248) (lf 123709085556881) (lf 123709085556881)) (lf 16980549861)) (node (node (lf 46732801155093) (lf 123154362794068) (lf 46732801155093) (lf 46732801155093)) (node (lf 11511308765289616048152) (lf 9371981929517390020684) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510305359) (lf 5903624714399380570126) (lf 6510305359) (lf 6510305359)) (lf 140204511772910)) (node (node (lf 33537050976269) (lf 123151745122332) (lf 33537050976269) (lf 33537050976269)) (node (lf 4228325409) (lf 1135032458745249882) (lf 4228325409) (lf 4228325409)) (node (lf 9076870068535266394278) (lf 7231979442191768993812) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309881))) (node (node (node (lf 172037) (lf 3441021) (lf 172037) (lf 172037)) (node (lf 15637749927) (lf 1144031961552699436) (lf 15637749927) (lf 15637749927)) (node (lf 44535388872717) (lf 124809334964250) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638077617) (lf 104465416306736) (lf 15638077617) (lf 15638077617))) (node (node (lf 5301985295) (lf 1026919677798285319) (lf 5301985295) (lf 5301985295)) (node (lf 12550824099) (lf 9371972909123995729972) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 16845930564) (lf 1761367) (lf 1761367)) (lf 17114783959)) (node (node (lf 963853893275631750) (lf 1117010364392734806) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916399648923) (lf 1135020364117262414) (lf 103916399648923) (lf 103916399648923)) (node (lf 1040471) (lf 6493992582353198022670) (lf 1040471) (lf 1040471)) (lf 3293449)) (node (node (lf 4228079639) (lf 1144013269854748700) (lf 4228079639) (lf 4228079639)) (node (lf 14161584323) (lf 9372081023002843512934) (lf 14161584323) (lf 14161584323)) (node (lf 15638241449) (lf 103364159832086) (lf 15638241449) (lf 15638241449)) (lf 3195205))) (node (node (node (lf 335889) (lf 117656670355484) (lf 335889) (lf 335889)) (node (lf 12550758563) (lf 7896044228741662457902) (lf 12550758563) (lf 12550758563)) (node (lf 1695823) (lf 16845635616) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 104466221613116) (lf 679987) (lf 679987))) (node (node (lf 3288604689) (lf 1135009369605242938) (lf 3288604689) (lf 3288604689)) (node (lf 134702859460773) (lf 8412679170193105797178) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108004270018969750) (lf 15571116136) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 136905641238713)) (node (node (lf 10805780629) (lf 1026943869269082208) (lf 10805780629) (lf 10805780629)) (node (lf 68723570860077) (lf 123151745499220) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709555343520) (lf 7674728318260832927758) (lf 123709555343520) (lf 123709555343520)) (lf 3227927)) (node (node (lf 15033704600) (lf 117653516222492) (lf 15033704600) (lf 15033704600)) (node (lf 1026932878448541828) (lf 124809334849548) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2056429) (lf 7231979445490303877146) (lf 2056429) (lf 2056429)) (lf 3375445))) (node (node (node (lf 1384601) (lf 8926167084) (lf 1384601) (lf 1384601)) (node (lf 34637904994319) (lf 963865983809404974) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071971074416623758) (lf 15235072038) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1728691) (lf 15571058792) (lf 1728691) (lf 1728691))) (node (node (lf 3422773267) (lf 1144026464598868044) (lf 3422773267) (lf 3422773267)) (node (lf 12013854871) (lf 9371873843126332932172) (lf 12013854871) (lf 12013854871)) (node (lf 136904298930377) (lf 6493974566855176880140) (lf 136904298930377) (lf 136904298930377)) (lf 2056379)) (node (node (lf 50031738707979) (lf 1135033558995271782) (lf 50031738707979) (lf 50031738707979)) (node (lf 16912982196) (lf 1117010363385856086) (lf 16912982196) (lf 16912982196)) (node (lf 134705812644037) (lf 7231844334202947633172) (lf 134705812644037) (lf 134705812644037)) (lf 3211559)) (node (node (lf 55528894341157) (lf 139646433181724) (lf 55528894341157) (lf 55528894341157)) (node (lf 4899528773) (lf 1022401787740766228) (lf 4899528773) (lf 4899528773)) (node (lf 8389501005) (lf 7969840204539308245024) (lf 8389501005) (lf 8389501005)) (lf 3490145)))) (node (node (node (node (lf 1138823) (lf 3424627) (lf 1138823) (lf 1138823)) (node (lf 3288670247) (lf 1144016568389681196) (lf 3288670247) (lf 3288670247)) (node (lf 5302231115) (lf 1022435872735952918) (lf 5302231115) (lf 5302231115)) (node (lf 17114718439) (lf 7231979450987862016036) (lf 17114718439) (lf 17114718439))) (node (node (lf 42333143965709) (lf 1035923580733145134) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702697) (lf 9371873829932193398836) (lf 11879702697) (lf 11879702697)) (node (lf 8265082710607389065360) (lf 1022435875286089788) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2023543)) (node (node (lf 83418980840614172431630340) (lf 136347495596039) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16711622825) (lf 113255738146894) (lf 16711622825) (lf 16711622825)) (node (lf 794711) (lf 81373390077966) (lf 794711) (lf 794711)) (lf 3162371)) (node (node (lf 10478020867438799912972) (lf 927837185984806940) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4094042145) (lf 1144040757645852762) (lf 4094042145) (lf 4094042145)) (node (lf 57731273498697) (lf 8560226080294565445652) (lf 57731273498697) (lf 57731273498697)) (lf 3473723))) (node (node (node (lf 1220741) (lf 3359103) (lf 1220741) (lf 1220741)) (node (lf 12416589993) (lf 136347495645228) (lf 12416589993) (lf 12416589993)) (node (lf 121509793849485) (lf 1022407286104293408) (lf 121509793849485) (lf 121509793849485)) (node (lf 130857723101360) (lf 118759067680816) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 927820697673220230) (lf 1135006071070359604) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 33538930286613) (lf 7896125300132025040954) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106488855) (lf 15235334214) (lf 48934106488855) (lf 48934106488855)) (lf 2023639)) (node (node (lf 3825410071) (lf 1144031961552699399) (lf 3825410071) (lf 3825410071)) (node (lf 9224227824150619963546) (lf 9371954909019137376334) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510288929) (lf 96766553096206) (lf 6510288929) (lf 6510288929)) (lf 3244301)) (node (node (lf 516123) (lf 1135009369000722460) (lf 516123) (lf 516123)) (node (lf 8338874188302428700867) (lf 1022399588180606988) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9150634525732254580904) (lf 114359276273686) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3211591))) (node (node (node (lf 1106053) (lf 125353251864604) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 7896125293534955274286) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465167) (lf 1130506871569350692) (lf 5436465167) (lf 5436465167)) (node (lf 2007267) (lf 7969930291925018607676) (lf 2007267) (lf 2007267))) (node (node (lf 10805715087) (lf 927853682350473292) (lf 10805715087) (lf 10805715087)) (node (lf 9002857885867424759972) (lf 1035930175722438714) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426882133) (lf 5903624713299868942348) (lf 66526426882133) (lf 66526426882133)) (lf 1121531563521933496)) (node (node (lf 14563942553) (lf 1144037459110920199) (lf 14563942553) (lf 14563942553)) (node (lf 8389107765) (lf 138546787336276) (lf 8389107765) (lf 8389107765)) (node (lf 811075) (lf 118756785979406) (lf 811075) (lf 811075)) (lf 3391773)) (node (node (lf 2617548835) (lf 126450682986524) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 1022399588314824718) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056431) (lf 107762474844186) (lf 2056431) (lf 2056431)) (lf 3178841))) (node (node (node (lf 1006739467) (lf 125353251864620) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122137102) (lf 1035923578652672046) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53331750412365) (lf 1022425978875985968) (lf 53331750412365) (lf 53331750412365)) (lf 8121131109)) (node (node (lf 14161191059) (lf 113258623877198) (lf 14161191059) (lf 14161191059)) (node (lf 855785096216887446) (lf 963882476483821644) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1117015867454570648) (lf 7231862344203410636812) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 1711436586065756220)) (node (node (lf 12483518602) (lf 1144040758250029158) (lf 12483518602) (lf 12483518602)) (node (lf 8523341883) (lf 9371954913417183887446) (lf 8523341883) (lf 8523341883)) (node (lf 9003074085041039229124) (lf 87970862596116) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3440941)) (node (node (lf 810740302977712260) (lf 1117018059967332380) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5973286981) (lf 1022418280415428628) (lf 5973286981) (lf 5973286981)) (node (lf 2072813) (lf 104464342564896) (lf 2072813) (lf 2072813)) (lf 3424613)))) (node (node (node (node (lf 1335435) (lf 3408249) (lf 1335435) (lf 1335435)) (node (lf 3825541157) (lf 113255738097708) (lf 3825541157) (lf 3825541157)) (node (lf 13893214411) (lf 1022405086678351898) (lf 13893214411) (lf 13893214411)) (node (lf 17114718383) (lf 96768163708966) (lf 17114718383) (lf 17114718383))) (node (node (lf 81000833945388945089052676) (lf 1144009971924451374) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959857203) (lf 963869282344288308) (lf 3959857203) (lf 3959857203)) (node (lf 14430134467) (lf 15235252284) (lf 14430134467) (lf 14430134467)) (lf 8523800679)) (node (node (lf 83572884127876) (lf 139646433132551) (lf 83572884127876) (lf 83572884127876)) (node (lf 1116994424494424216) (lf 8265105228598277226574) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 6107619407) (lf 6936669404126758780942) (lf 6107619407) (lf 6107619407)) (lf 3449251)) (node (node (lf 270363) (lf 1144009971319816220) (lf 270363) (lf 270363)) (node (lf 1441185969646010400) (lf 9371972933313251541088) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 66527500738633) (lf 990876590483390486) (lf 66527500738633) (lf 66527500738633)) (lf 3375425))) (node (node (node (lf 188423) (lf 3473791) (lf 188423) (lf 188423)) (node (lf 3154485291) (lf 1117018059967332396) (lf 3154485291) (lf 3154485291)) (node (lf 121509793800333) (lf 1022420480244023328) (lf 121509793800333) (lf 121509793800333)) (node (lf 958563) (lf 103366441533496) (lf 958563) (lf 958563))) (node (node (lf 1187857) (lf 1144013270459334708) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 8412643141396086767674) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415303) (lf 15235416144) (lf 135804250415303) (lf 135804250415303)) (lf 66527500640313)) (node (node (lf 5972893717) (lf 126450683035653) (lf 5972893717) (lf 5972893717)) (node (lf 4094124085) (lf 9372062995410194464846) (lf 4094124085) (lf 4094124085)) (node (lf 123709890961617) (lf 7674674275065304383502) (lf 123709890961617) (lf 123709890961617)) (lf 3162383)) (node (node (lf 516111) (lf 1008918473160097820) (lf 516111) (lf 516111)) (node (lf 55530505183301) (lf 1022408384273760268) (lf 55530505183301) (lf 55530505183301)) (node (lf 909411) (lf 990879889286758426) (lf 909411) (lf 909411)) (lf 3440973))) (node (node (node (lf 1646727) (lf 139646432673799) (lf 1646727) (lf 1646727)) (node (lf 90671650296583557193433100) (lf 8412643134799017001006) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912858267791) (lf 1044959919126413348) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023651) (lf 127555966140476) (lf 2023651) (lf 2023651))) (node (node (lf 11879456909) (lf 1008918475643289676) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424645268) (lf 9298185936127558189114) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103971162662587912732344344) (lf 8559955859918876213260) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1121530463204868280)) (node (node (lf 3959660571) (lf 1117018059967332359) (lf 3959660571) (lf 3959660571)) (node (lf 33538661785629) (lf 1144037459110920276) (lf 33538661785629) (lf 33538661785629)) (node (lf 1859779) (lf 7969669061156398088212) (lf 1859779) (lf 1859779)) (lf 3522845)) (node (node (lf 11208532131) (lf 1008923970718318620) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044291) (lf 1022413881966198798) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859755) (lf 6936714450018637217824) (lf 1859755) (lf 1859755)) (lf 3293529))) (node (node (node (lf 9597722763) (lf 138547525812268) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155279) (lf 9371954891426951331886) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396644407632368042000) (lf 1044959919931719728) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 8389566549)) (node (node (lf 12013756563) (lf 1026933973664432206) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974287171734) (lf 9371909871923351961676) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 12765696388194831515674) (lf 990895281510252556) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 139104664395965)) (node (node (lf 18143888236557) (lf 1144050653250650119) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216705583) (lf 9372062999808240975958) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892455) (lf 7305649324896429572116) (lf 1892455) (lf 1892455)) (lf 3359023)) (node (node (lf 1026919682362613892) (lf 1144050653250650140) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 7047159881) (lf 1022431474555158548) (lf 7047159881) (lf 7047159881)) (node (lf 16980484301) (lf 7674737335355692335136) (lf 16980484301) (lf 16980484301)) (lf 3359079))))))
set_option maxRecDepth 524288 in
private def p24730 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24ce2eb89530c6e21fc2da8f4b0bc624cc1b88c65063201d4529c0db05161bb43778c9315ca0dec5294c9386ee0dcc5444c6586e219a432e8c57808e0124180493390fe16d47a58c57063224ca506c35506b2283262bc5d712a618dc243887f0da6329417386670cba132c54649338da61bb4333865d00ea3af4023894913061334290893296eb1a1440bc823102e194259ac81b0fb52b7e412873e951b1bb45468b9d1682147c5c04a8d951a3cac5b84a8d8a4214ac597495390fe21a44a985b50cba195436c83150ac61bbc1b581ff15be285454681ef06a6315a56fc6ef06d63d1c506833f1941254e79e8f4b10fe16d4376895313062e7431785e10bae13c4273807517020364236851f1681254e43f862f0b6a3d2c2f085d712a613c42738ade96471f1c39ac8270e692b7e56f85210a4a24cc591807501b211b256fc94916e201d429580d908da2cba4a9c87f0c5e16d47a585e10bae254c5c389490a3214545978b7108da13b406c807492a721fc31785b51e9617842eb8f4312a613b42908b7492a7254c03a80d90a4a11b459a4a13829a0bea4bbc15712df038c03a48d186e20be2465c04700920bf243fc8691e96199432e85d70caa18cc31886d71e8a08dc07388cb11a201d4761804b0b1e21fc4b748cb9196234601c803b19a2318c2b28cae9197039c32a865d0dae08dc1478f4500ea3b0c2eb86650cba163c025867d0bd2195436b83030dda1b84377887f119625dc1a28377073a1fbc37a487f99a231c42c18cb890d33d2c332865d0bae195479a8adf142616ac31986310aee1b5c11b80e7007601d4761887f0dde32841ad834510d121fe2eb86650cba163c02586ef12de2344632834110fd319664e8c650b06324a7a5c65d0bae19542d986311e93103c36a4f2d81ca01d2509cf350dde3cb4650835b068a284a7a3c34119412b7e79a865d0dde19547a28ca115be1b646478157072a313a56fc5ab063a3d1c56f833f15593d1e18e85ab15170d5c1a28a8a9e8b197432a86d502b21b5a7a1c5331e793d062418f3f8a06333279ec50719991cb602a872d0fb93cee02a847f1e6f3cdc3954f398fb63cde40d87c89e6b1bbc1b6476990361da2799c96512d201d2798c0db00e93cbe0ac80749e5b2e3c3778adf13f2058c61a81778dde05d60bb801d02e93cae2928b229e53090c1a783269e4f0c0417c80f9029604ba1c3c6ed0c3e0e1a3cdc79b0f561faa792c6ed0d5a185c3884f2382b208dc790c0e700e93ace37481631d653c7e3d5879a9007204c4014ed38b923b4c3cb4f1d852209d278dc3e10b193c6641b87910e1b1b94386864906453c5e75388289d631ba41ba816b1e2e0c942e38eb09e2f0dd473e4f1581b202da789c28f07413c4611b831e9e1f120c2354f0d86b63c2e14883a09e13164c3184f078e5a01523c7c7ed0f1d162e2c585b68e4b1c943ba4f058bf218c2781c6150c6d202e40585c89e031844387482b8d5e1c3a38ec71d10553bfe12585e68fc320e43f04efd87c20742745c6e30be20d6c14886f907421fbe415882d0f411c8639087ee89ef1bbc74544f389e601c427b4efb84720a6a738c6ef070a39c277cc6ef0d5e3bde1c28712899f1bbc1c287148993133c33084c89deb109c21280289de71b943798ef18f063bbe372869f0c061c32776c55d0c320f8435985908dfb17bc33f86fc870f0e1c3884eeb87121c42774c55d0ac20842402c725100a1722773c6fb1dcb1724414883910091fa639087e88fc720b43f14ee3884610840144ee1804a05ca1dac08f076a04040144edf900220f276ec55f0ac200a276dc6ef05520cea3e0c8130f813b66372870c9daf156c34785fb0af13b566fb8d93031234123c1cecf106d1c8e39187829003208c4004ed39026202a768c7e11d9f20e4414478190261e02396c8110e593b36156867101fa0bea765c3ab07c90b7e01c822903be07ea16ac2d50cb60b7a07bc0e303a903d607b80f50ce13b2615383329d8f1adc09740a18c2a029c05085f9010a09342f34ec5854a0bea6ffc0370d1a04920e8c6b503a137ee01b815100e937e60ef81f88763012c1d8841f07c50fc66fc83f107de37ea6fccdff07ea37e2761c049045a01d208ec0f302393b06079815102393afe0aa81ca9d7b012c20380749d770cb40b84eb9806a02823b3c8270ecd3ade0aa81d28f6b20943da4eb5891201d2759c3291d63193c27f4eaf81be028a38fc1ef06be1c7a756c6eb0bf61a3c3814eab882201d23dfc0f102451c7e1e186830136154c2b587f70e3e1ddc3df8e8f0b8e10ca754c06909e920363e185c90e422032753c8390f2139d61488e749d1f17cc7474e898aa61a142f68e889d4b0a9c16e4ea38ab615da750c6b70ce13a7e372838102be0d3412183269d3b21041d087a98e461ea274dc40b0da93a6615486709d2f1be42de83229d2b1a042f883610de93a4e37782a906653a1e19286431d0d3a4641d8793905a1e4a747c09b04c93a3614f83229d170aa412583329d1307bc2b54e87864e16f437a4e858dca182c11f870d100f172441d882d100d3a0e33a85ef0de93a0633d83070d8939fe1d584010d160f3273ec6e702d60c9a73dc2910c160dec1ce870d1cf31e7c73bc839106d39d60e48359074139ce1ac809b032507462ae861b041e16420e7c1cf00d20742738c6b10e29) (q (ReplayFast.packedGroup 6 0x15a413086e18fee208c3bb45998b2e1b842cc873e8dc301840078057007202d43708d2690d322dc421c68d0cd11dfe14888688e67176c31b4599913600ec2f08961006a24641e188e70b321dfc2234599883e1cca2cbc5970cd222dc01d85e10b3225823bfc4830e6702bc4814669806e00e415286688dc3071442d46d190721dfa334c31505b5165e01d85e10da22582056c0ad00721ccc630451984f209fc19d40ad848a02b2182c613090a18c2122c06300c2072a056c0ad0e660c142cb85190d1a22dc48c86730ca600ec2f089610aa60fa430a86330c620a3c43e85ed06a60914130877710461fdc2b583c311ce12343348eeb130102b639983050b2e246401d85e112c200d401c889b0dc202b403b890319ee184c1e186310906239a370c89b0e661b8443e473f807200ec70d4733807617844b085190da31a3445b859983de21f2182c8d712da146434688b7123200ec2f08961006e00e42cc81ed1b0238642538e1d0da20c14708472b8c2a092c1c1828c8e230184032829a8dc309a4030800f00ae00e40328291053618cc69786130171165e2cb88d712da146434688b7123200ec2f08961006e015c00a803900ce216c08887111afa1b841e183e511ce184c24186308e23216c01b803b038a35bc2b28d748df71844388459791ae25b428c868d116e2464329803b0bc2258401a8057002600e403283e9042209a430a86330c62319413e871110fa26041a981ef0b2e1ccc69986fb0186030467646fb8d1a22dc48c803b0bc22584421872b0df51cce01b803902220dbc6bd46fb807617844b08843007202c4227837d0df6385c24683c311cd1cae01b8035005600e401d87410e7e206c412872b0e6601540878cd91afa0f0c04f4597807200ec2cb83c11c31235e28c865307d2183c2c6863111ae12141f08f0112a224c428a898091af146432988c1041e183c318858d123200ec2f0896100c2003c02b801500ce0fa448180b907c6235c24b8f010cd2260246bc20f113600ec24684e711ce1b741e182e51e4a26041bd80af1a8d2306307858e9123392470985651c8114661f4851913021a94780487f9d4e1e7a434c23f04e5146628c89030c2618c424289510a22251a28cc5190a56254449887db8d52139c36a46fb80c2019c33484968dc300dc01c8d811afe160c6bc45e18ab61782334c9510906146448145e18d1616ac2bb43e98dda21a443f83e90dc21784334848d1121178601a803b0bc2111c3ed88e68dc30fa401a803b10fe169c2c988690dda1b842f086ef0bd219f446b84470df61f6c47188c106ee3bca37dc67d0bd2154c46988eb123a0d141e186fb1812159a46bc86907d200d401c887f0c5e19a424188f311ba235a479c03500721bb446e888091af21b429288709123251c44889808cd3169c37688d70cd2251c4c08891090a149448148918a222542334c5eb0b26154c37686e10dde19f4334889091bf204c3fc48dd990a318c12b8bd491af23ac46e851111be121429288d69123230c43788d9123a244c486834f0486180c20c8ee68cd319f42f48037006a00e401d85530dc219a432a83c30ace2f1c5fe8c5b0fee208c41786fb067a096c15d82dd10c91f6e6608caf085e2f5232ec6ed0dde09fc1c545d78c061612272c81b0e560152229c47d1e6e01521f4c3e90caa19747a5887f0b6a175c448863710d224cc4798c1d0b4e164c3708669189e114c36984e500ea054c64987db191d324e33e85e90aa60b6c16c81e5067a15a437a8c098fee208c41747db8dde0dac1ca8ca089cb036414c8bed0dda1bbc0d3838b1949114e66086550cba307462780d10d721b6466483fb028614ec23e87c910361f6c27284e3095e114c1f38025075632bc2538c0902a2047a229c4b319710fa632a865d1e9621fc2da85d7112218dc4798c1d0b4e1ae42278cc1189e034464986d91992050c29d8cd107d2114c06c8c7099a3330466483fb089e199c32e84af09c61f6c40d87c908fe334422984cd01b23abe0a5807499a310ac1f28ecb004232bc2178eaf17a9324e6608c9309da01d406c845717d9324e660844f07d2114465c4c6584f6084260ec97712de1b623a5c8250e952a36278807492df05544b748f38bae1784022804b08d631943698a8d11e6114e6608cb908a62fb2479c667008e012c32e84cd11e6332425b8cb8951b011c60e489190fe3d2c546865d0caa324c36c862f0b6a2244638c31900e922466648c850cce19742f185d7008e0114024804b183a2fb463882891972133413684b71121327664e81150fb31f643a2c8270e892a3624a8a8c993b0fdc2724c938c5e1b4c64e80e5191e324c6424c9d8da618bc2da8c8f190a319403a815719270e646274c658092011c32e866905f9284e509850d0a1e14445924a1394262cdc28f8b76942714842928b1e92a72c9c2958b68926721fc2d385b51e9619a432e85d712a618dc49988cb14252a362488f3e9427197432a86d918ca284c37686ef192601d406d8a8d0715324e2768c9c951b178c2eb82890cba195436c8c65142617842eb82f1151a11c464983dd19392a3632e86670dde2a3426883e5004200940bd8bed036a30d264ecf411519324e243807509da0f9c2384c6589e2294e24a80749427197432a86d9194a19a432e837118ca294c509807494a70dc42f185d714a5) (ReplayFast.packedGroup 6 0xf9a1f5c04b07d50f9602583e487c7012c1f147138dda1c4a387c6ed0e1d1c56376871483f300e40fc433b8dde0cea382c6eb0e09029601a80a4814700d405141e38ac2078a091c0370245047e01b811e8173011405c40bd808a02f22c8c55d0b211efe01b87be825f011c09740bb808a02ea05ac045016902de02280b6814f00d40534121806e0482092c037024915e62ad85788b1f15742c7458d8aba16320fbc03903ed07fe01c81fe83f700e40fd41fd807207f21e5c03b07950f2601d83c8879f00ec1e743cd80760f321e8c03b07a10cce3778332866b1bbc19a43378dde0cda19cc6ef06713a563718e948af7156c2bd457d8ab615f2384c6eb0e111c1e37587068e071bac38147018dd61c0222ec04508b917862fa85e09d1b01247744e7f807639fa38bc7170019022e05a80890116179a724c05502261d143944e2d9c7638dc35f8e2a87670f9c2af83b30ce1387633881031c3909462ef8251049e19c4712c49f094200a270ec5df1c3919a609f80330cd138762ee80911db9386e6f98e3f073238b270cc6030b0d117606d845d1c21385e32b865f0da9384604580b69c1f092c1c1828a9bbf011402482889b771a2c2d586d49b2317b40f782609b0314742948b869aff1aa4309855d0b4e3c6a36fc6df1afb012c2644d7b9a9609b47124cc9863233222bbc68b1d3615da6bccd8702fa372a36fc6a90992132c1d983e48dbb1b7432986de9aeb340c6c881891be935be0ab81d4876f101420583b6951b13bc5464ce982fa06246744d6b829a052c36c4d4789da133267bc61319db107c2364cc9862e01d2652c6ab0b6a0c5c36b4c979b7e36940d68d2a98c7005c00c8172978f184c24186369267184c243863691c739dc3f948dd86fe182c3c8c6e312651c963928790906f19f42f486f58dc61bd237dc55d1949091635286fa815b238c01d85e1015a210c45640ad815a237464b86e30bd219f437a88291072210c41b80ad18c6091446e8c9711c622841b583771c9e1aac5e34c63848a238c1f4884318c5325e1ad834510cd318e30a88bb0d4a3baa46ec8430d5602b41f4824511c60e1c631824b19ee1b8c01d85e1115a19f42f486f5105220e441b8bc7055223725e3c3711dde22c42ae8bc698c7210c45d43878d4a0e1a471c2b1015a0d5c63188e306d6327a631c0ad056209141f488e306d60d5c30a803b0bc21aac7758c63192e259446483771c9d325e1ab8039192e385472781ef06ee219a64ec78d0ef3204c3bc4c6386ae1a0401d85e106e22f1c63183570d0200e42f48c970ff238540f78878992f00e464e888098c725946318876978f18542d3858f04f62ff24a8ce151b1a0ae471f48e3848a092c15883e911c5246601a803b091a1132122c0ad007617841f48bc7048a246432f884312a2332248cc0ad0d0209145e3865f0aba00ec2f083e906ae325c44a88970bd22464780889c99a3071c6264c97978e091415880ad06ae0dac2ea8061006e00ec0328c9117f2334414d863318e61b4c1488c97094e21ba122cbc70cbe157405683e9048a33b2697c1c517e22eec0c18c1e99ef0cf41ad8cf710c933b601d85e110863bdc4568885116222ec2f4867d06f633b2668c03700722fe462a82b9190d091605683570d022f1c32f855d007617841f48ef7048a33441bd8895112e17a44794cd18072318401b8c07057232341ab8c9f00c2003c02b8ca3065a0b9c05a8c33183606b45f5424590ba09140e28c4c978f02b41f48bc719a1349e18182d492a3240c37188ad110a22842f4867d0c160d144a84cf7806e00e43468ea499a30184032884319a222c414d8bfc99a33344421888506f600ec2f088ad0cfa17a4676c7f906ba212266ccdbb1ad6060c6774cd18d56210c664cf011175330673c839e8def1b8c37b4cb9848e3a32657cd77030633ca652c5a70d4e23025e3c2450d5602b4340803b0bc2018403283e9178e22541ab8f0112ca0dec14d887717fa318e2f887f912b5316e0e28d7719e6060c6e04bc78d5602b434082b100c201941f485e905362ff45e3836b18b617a42a9803918c60d8464ec1ef1c29318e009800f04a61b8c440886710c621e43088345048e0a7c1b986070bce0c8c20a8ed2978f0184032829b0bd21a0477b8bc718b7316c1b081ef18c5323e30984850c6d318e01c8de11c1a0a441c887f9112d316e340886310f20d5c1bd87f897fb169c5eac60f0c652f1e0308065053600e444e8881052207bc7064951848e24ce37a89319d9e3c623e2c8130f8924663fc890386f60ddc44348f386fa1fe23ffc8350f520e723fcc6e31de21bd2334c4a7193912ee25d8670815b02b401d85e112c221f432b80390cd222dc0f7835306de315239fc1ef0e7d1b3e14f82bc8b33150407b40ad848a02b22cbc7f910261e32056c5970b32185405685a712da00ec2f0896100c2003c02b83e90ffe0a3c31b86cf04960e0c2f3828b08ba02da367c87d0072233c1a086cf0cd20dac70a46cf8d1a1b3c1b58ddf0732383a3ffc87d0bda164c2a987ff0cd222dc34283530ad21fdc411877704c208f412188cf11c70aa41c188dd86de0cca3ffc6ab0bda164c2a9865b0ce61a343678569116e1fcc3fb83531072208c3ff877704c2170c12188cf070e0e0c4c082f90d3e08042c348d786da0b7239fc6850aa617b4148823f06a6))) (q (q (ReplayFast.packedGroup 6 0xb4066871a8f3b18a431185e683ff1db41e3856303fd15b620685f90ad91e1e2fa85b68f0b14fc31b47538d2615f2237c7870ea511a6234846e852b1ca43c282948e7b0f143ce873c99db1874676500d8b961764224500b8d6220b2804c533039d401e753879f073d198e078811e8b1f1ac438942ff8d6a186c107858e85ef0bfc33182f68adb15b41e550058f921d3e3a7812881ff03fc338500381d60452800c2a50ce13ffe079811e9ffb15cc1e64ffb88720f227fcc08101453fde0468172816301dc0584ff580fe035405b470d9cee3a9c3864ff38cda197c17e47978dd23fc43e68797107e1c327f8c6450c9a3a4676c8e9106453fbe11881fa9fdb08cc0fc4e578d560be22bfc1d703e6081c2b1857f0b6d37be72b85391bdd3fae2dc8ed89fd330242b34fe782a20b1c18f47918c16091c3c8465d81b209fc32e808a9fcb1dac3944fe384fe02d27f0c1c913f53f7e5d18595173d3d7671284ca9dbf1a047ae45d78d3e3bbc76f85d684eb091c13a4825880220927eec69f1dde3d0c3dd883c9fb7301415d8c5e9fb30cfc1a98355130d3f5e13f80d905353f561ad834506ae281a7e9c03b006a111a7e8c355073d3a8637782a91d413f3e0a981249f9b026c0cb4fb985523ee21c9c3931bd53f2e3c186f69f9303740534fc781ae02ea7e2c619041a16427e1c08102e53f063488367054e1c0c2e983389f7f19d437b4f2b8cfe3caa7d1c2a9070a3e8c7384fbd85520e1419a4f8f8bd63e3a7ddc29f067e0c927dcc38304960cea7dbc41908653ed608884ac9f671f843aa4fb18202128c01081729f5f1a2436a4f958d563e527d6c20f06013eae1ae8f9c9f5303e40974fa786f23a2a794c3151e5120460b5837510213e960e781751b813e8e2ed833a90230d144084f958d1a3e527d0c6190d660f842c64f9f83de1a142b44f29854a3ca27cec67f0ded202634887028c3f1ac430f88089f371a2436c4f998d36205a7cbc2ab04213e5618a86d89f271a4c3384f9183de0af27c7c3c30ad50cbe19786709f1b37dc1968dc08e471c8c2e44f8b84a20ce27b4c6191ed13e2603f80289ea31a047a84f8789ae12a27c2c0af0c1a09d27c1c29107393e0615382d89eff0cb40ba4f7d86823dee12183269ef3126c2544f77854e19c27bac5e90cfa1bca7b9c08901793dc60418eb89edf055403a4f6d90663dae3ae81929ed30f842334f67875e0f227b2c6ad0c2e1c3a722c5f106b61bd26d5ce45096e36aa7b1c5931ec3134c3604f5f8f061bd27aec11106c612b437a8f5b8fa220ca7acc0db05153d5e37a8f1706493d561e184a908621f043e94f258a023c927a9c1991b653b1e07c8ec69ea30d8c37a4f4f878a1e7402a45b18bf61a3c38045778b6215da7a6c08701693d2e3448c9308261b627a3c71d103d3d160ac84fc9e8719dc2ca86c29e8305440904f3f84960cca79ec08701793cde2ca88398bd620e279aced10de93cae2f886f49e531a3416c4f2782521d2c38d4f258bfe1c0278dc0871da53c6604380b682e303e40b84f158a821b72780c481083e119a77bc6a50e1d3bce2b38ef189523bae3e887fa9dd317bc3794ee7838a380a759cf17064d3a5e06d80ba9d0f17fc3814e7b8c3a20aa70cc0e50399351e69681a31a3932e611881fe99271a2436b4c658f661f924b7c67909b21b0241cc3c30acd20b630e870e904f036405d44698bb211a2412c3ab07cd208e38b871a9043135c360481b8dc6324a40cc6e31d2d022e022808a902b1064759481398ae3c9a050c035014120463718e86901f1b9473d45778ab615da405c5551c3120263768eea8a331bbc28c47f78dd232e22ebc5550bad1fd60248c648fe308dc4b747ed8d52351a3eac6e91e5116262aa8588864f1ba419345678aa6159a089c02f022516162aa858483e700c40f941f1806207c21e2c03307890276016809c813f00b404f4129807e04a208bc02f022d02c601e80b0840b010410242078082081a101c041040504660178118878f00cc1e342098082082208ac02f02290f6602183d887b7010c1ed43d780860f5a2c3c5550b0d1d5e41687568f9720b43fa476390721d8a397c8390e5d1d8641c8760801b2044006473990221ce23d8c8110f951c6640d87188f57206c3d8477190361dc23a7c81b0e9d1d1e40d87468efb1eac3be475f8f561d7a1d4c7f107511f463f887d48f871fc43e1475d8fe21d723e6c8131015077641181dc8f77208c410478b90461e2a3d9c8230fa11ebe41187f68f3b1e743d947ad8f3a1f323c3c79d0f751e163f687848ee71fb43b9476b8fda1daa151c82705451db641387ae8e2f209438b4765904a1db2328c8190ca11d8e40a86508b93203c2e44731901217221d4c7ad07510a8e3c382a283bb1d940ee472f8ec6077202ac73100a91ca639780548e4f1ca402a471b8e4e0152006c71b00191c6638c800c86471ba419143258dd20c92194c6e906511bce37186f28df31b8c37c4e838dc63a0a27fc6e709fd15a62a985688ad7154c2b5471f8be61c7a708c0451c210ede2af83b6848b1bb41224ed3808a3c52460c55d118133de2418cf6978f17e45e349198bf224621f4c6eb07d13b3e3768f0090571bb44154ec7808e3b1a765c0df1d713b260258eca9d831bbc7644df9845237e274dc0371d81047601b811c8423012410843e78096) (ReplayFast.packedGroup 6 0x169417f45718bf615c2222c445089217f426250e381ae3c62870c65b05f5437e06e90dd81023ae286dceb90899400e09990029e0f3c1c3ee84e2876311a441290bf0762186423650d9879242fc1d6846681ff040407f50d780ee030404f50d58bfa15e2869c1d704054346207807487c7100c22f83e2a10f038484341cd8a820732867c45f016d43362a0815709f911be094846f07b5432e00e8eb8a167056485950c9881a0f32863c40707cd43160ac86d3082613e2861c0dd0145430606e8eb89f270a947c950bf875610041e450bd819a10bc04f50bb80f2027a85cc23b00e942de2d585f50c6542d607d812e85db0bb4179867081ab01fc06a80a285d303c409742e185d20b8433850b384760c7a84cc0f3213142c6008801900e942be007801700e937fe6ff811e81eb03d408f4dff9bfe03d2856c23b0b6d42ae1638f40a1530b1c74d50a7810602142f3474f81d61d3a852c57307953ff62068ffca11b00bc84643d9874e160c1ec50a3829a3ea2850c03501ba01d23b6c3ef074e0f5c1e2876d0f6d427e30e8714a13b0cfc1b987f688cb19d437a44638bea0c12140c46308ca179a13cc2790502179a133c0ed0572044a12fc25f0b7a099a84dc773040d1f6608a87d909bd42660a9811e9d5301b475450978422007c05a41f3842a075c0f94eab81ce3aaa7fdc4091ff50b36166895e984f309c0c681811771425618a895e98a714dc6624bf7810e3b7215ac2b518a6321c15d8bf6a127030c5f25091862a07ea847cbf1027e311a600c14302763002846cf070e920452613cc2702fe2f0a845c07901393fbe2ad85611fdd42260a984fc97f3047c16c40c581a603145f24663828e198a5f9c0e3056f053c0ea42b5856e2fe415a8bf2856f0adc15c8c54a10f10f4051508586720e2a5f7d085031606045f7508597f205f4613508382a23ffa5e5c0c901a22f2a83fd07f178606245fc507f831641fa840c01700b2028a83bc65f0cd6131c2ea85dd08ce2fc46228c43188e31f483b42cb859607ea5eec041007a2f7283fc18d176941f60be80ed0cd141ee0358069063d41e60388073063d41de22884b3162941d62a18700959305240e549d993b22d540b18ac8a0e7053c0925071864a06443ae8798a0df03cc091506d881230f2835c55b0aba08ec2db8071063d07ee2ad856103f53d2675387889de715946204ecd808600fc6094e7f8296356a5a4c55b0aba2d242ca8b469ab7197c33584ca9aaf333c6a0ccc70d7e3232699c5eb07863bca644ccab094e331a63ecc41094e311a61ec55b0abe0f325f6c0e10c6d212e0e48c4c909321244258074979f331c65f853b1899284e20483ca9197197c33688ca8aeb00dc2ba495f82a204924a9cbcf0312300a48bc55b0abe102c1e648b5989232241cc8c7c915f16cc31848a78cbe195c2088f4883f708cc0fd487f8e16284c4a9472d987a30dc15c8bf08b1731346468399190515d607980811db915c6347870885df21fc1d042d3807e0b4c68e42df8e5a137a145c5cb0ba60a2a169c0411a6a010c6a982ef05d6350416f868d0d260e3c6ab8571080e10046ad82d31aa115c6349868d008234d40218d53098a35442c58d5b05a71afc2ba89171a66129c1698d16871f053426082f5880a13e216fc0411a6a0bac6a082ef0086354c3df8d17071e355c0a684c1080a13e473f868b0d9a354416f82f51ab50e3e3df8d17008234d41758d4105de010c6a98571094e3544200838e8ae3010469a88a7057234cc16f85710d16356c35f8916871f1efc68b82ef0086354c73f83ab098a15bc1c78d5a8b1708bc2c545758d7e15944af44c587560f321c7c2ef008234d41758d410d7e245c45a84a705723544699857507990bd669982b90aca22ba177c38f1a5a05240208d350086354c5f68beb05e20bd417782eb1d9a130c097438f808234d417882eb1a960e3c6a044c389861314338506985521ad417d50678afa08d4751411d82a60472832c0df01ce111a831c0d71e99418631686270bcd417e0718d6ea0bb0f0c81d505b883e120c7b4505981ce18c2823c6fb17fa415c1159046a0af183c2d38630a0ab17dc77cc367101118ee35582fa8c7318ec2e58638933f17e42468630933b1844738499b829204ba267cef91336267482a899f20ae147c2675057a0aa1ac44cf4ef9a0aa3be44cf49978b0a1b041e984d3098d133e4cb861d099d4156294899ca0a70f8435984c6a0a31aac74c504f841a00a2826c16b1bb93a663778e98a0973c7c4208ed8a093084417c5037860640da816c5ed060e07bc81647078bee1c1a823c0e70535129676c85c306450afe3c587bb102e0afc25286c48d9f0c1c36750458b46183c3185043933a14a44cf90418d623b3a415c611105540fe40287749ecf3d9c1e483ab098d40f646f87e6a077159c21890398f861fea81bc6ab192540d63528ece8ddb1bb43589000a067090c1915031838a0df474e8ed8a05f0a9c75282d702a2047a816c5690d861f2e3e5881ea057055c70c50299cee3b62813c6ab062a3b12812c68106961bd2811c67f0de540862da80ad00e9407e0728545039903ee07e80fb0ce1407603f80d51d71406e30d8286a033035c0e5501781d6045a80ac5cb0bb2111a226c44d0ba21112220c441086e179a809c2af049e0ce2808c14f023d08162c18204a01f)) (q (ReplayFast.packedGroup 6 0x5d40af8dbe9a4f12ac36381051a4d471620583d0901b2034877500786e60cfc18390072139470e34785fb0af91d4e121834106ea1d4a89ec03b007215f22bcd13d0af13d9e2068f66a383035c0454f45a0f23d128b6c15f2305458624d9160904717c47228291047e45b44184293825a128408141eb83d60ef41e08293061a208a7ccc5551f3146fe2ca8b0e8d771ecc33f86e30aa620e41e188170d7612a28dec6b704a146ee80e846a97f3195c2ad8bf8a373052c78851b7847e0a448ab51b5a14e02928b3c8290fc2452c24e882f0f6620c43e091671f6d46ce0af81c5032546c608891949d630d1475851af82c613fa8d6c16b02be27ba36dc6ab0d1a0c5436d433786760cdc153836ea35707144ca51a9878643ba8d3c11111754696310846ca3470fdc7834277808200f413b51a18cfe3ac675886f6a33f18343e6519d8dea3ac67588828a33707941304eb19d4e1f841a28eb0a33301240258590a32f0b9c2655195838a05840c8519386f20e728c8c19f2295463e0ef8210a31b0cf480f518b86ba412a8c4c0ed0225461e0178033095946160af91849ffb0ebc7fe46a38aaa1a8a8c2c3751f75078e15581e28f3705ac8a5879b1f753bae775856aa3070dcc123832687230d0c12191570686026c7be83910325460681c8fb6a2ff0d0c1b9824722fb058c8b9879b064d39f612383731cf9208633c88208fc71f8c3c984ff0b8e0c9a899c67922653e1e24d8f868d9f0cfc367517b8fc23a9c7585179810205e28bbc3cd089945d610782f8a2e7058c8a551718d6a083c17e48218d3a20828b7c371073945b63bc82629f6705848a58fb3032945ae83d895f1d7e35ca8b4c7e102c2452a6c5ce3d12be362a3bdc75d0ef5459e0c184ac8d471a8c40b516584020c0c17c47318f5e1cc28b0c4d709550afe33c82bea2bf102c1e450ff827e3c1a240c41f21fe120273ec15f22c11d4e24e816b0832447473e45798ea6457c2bc516386860d044c95161864e3a9c3cf9158a2bf10341e4515d8eae1e828add07b1d7d45661bc81c50741455e04d85f304c537c60378069053533fe6c58cff031237c28aac5f30f99454e11b829aa2a3063c6f8514f834a06a468c4481890211b28a6c081088d40f634183c3207a452e24e9144a29305840e28d629adb07146b65147838a27ea8a2c41909fd40f681e856aa287037c05351418b96176422143ad875a0f3a89fcd431be206846d6513d83ea00a227bc38309ed01ce833807307913b860108ee0a27710542f3513980aa1eb423d513780da44d603881caa2671a7426b86c487bf012c1ef8028a263038486e512f8cc60b6a896c14d025d44ae07181caa037083c80d4fad8d6a3eb2894c0ff02e5449e24e84fe96ff2e6c59f851f16fd0a1e1438ed305190abe157801f0675449627c814d02b20bda039d06700e610340fb8578a0cf15f483381f6a05f17e4309841f19ee119c80e84c5088d172620c85c90f9a3c7c3f388149fdb020405247098a021c225fcc2a717f203cc7528fed05b12fe6153902f03f201bc1198bf8a247083c35a82ff05f2164c18186c28493092c76041e38492082c0f14f57906e20a47538e770cfa17a47ab83270c92170c76c51178bd219f42b450338bda0a44131817f07413fae34c86750f421e7c38e8e771fd61bd275ac20d03c5123e2478eb48e47106c3918f84a05b007c809502186a60a4411f8d909d1f17ac2a981ef047e0d7c40287751d1d407e73885db223d3fc641485c3222d007e00f802302e533d604d835f19e93d7e7af8ed894a7124c5294f93853e0d1c819457f842a15fa5aec34316b91d3e099874e9f1716cc8104f798dde3e2a403c6e5100d3d0e342902c84a31bbc12843b380960eca796c67f1ef116fe2df8ff08037102400d472f808e3cb2133c13d04cd0f661fc83d88437156c7c9414f829e407a102c21b0409156634d8f4283bb15640ee45578ab21cba1d4c55707510ba60a382e8a14b103485250458bea41127e2c6b51f8902c606080b0a24308c40fc480b8d3e202a3fac22b0fe9173e0a78ffe85a700f416944c5880213121f4c5cf07d13b262008ec89bf300e46fc48078aaa201c777511f870a3a4a88ec79922371fa427f46cf8cf61b3a3ecc13f0fb1446678f88350ded445e7538322a22b0e14122504b838a0e7a5aec37702c6412c1934ac79d222d7c3088a270bda2d6c2f88b5d169e3ab430f8a67222a39c4563511593a60cf451385ed16b6156c2f88b5d0dd616ec2de832102c60dcc1b483270f321fa427f84990d623e4a748c529169d16e62dc85bd1d21444e21e86369e5f08dc7975111846207da166c151059943561e490d50799443e07080a68e1317fc38442cd859a03d2886c6211e99442e039806d0c2a0a6a884c68b0af1413e024904ea20f184c31a83c58ba211b2001c0330f56139400183c4a20b037c86e510381b23d32880c0e1087a3fe287fc2830bcd43f611a857303f2009c7fe4eab875a0f2200dc03b01c210ec03a801b0795023e11c8eaa811b023c04685e6a1f7184c20f90f98bf2179a87bc5ef083210c2796c1491e593dde3778f76a1eb17e420f8cf721e709e4878c0d9011543be20b8430a1db1a2479250eb8cb2198436c50e98abe1574335865f098e439e20183e48a5b14b4592852716e514b62968523166143960a781ca8b4b) (ReplayFast.packedGroup 6 0x3c9224dc49d09362dca89ec5fb227945f604d8a2088ef0f0c23b50ef8b4615ea406c417101911de23b90eea2e7143c5a05161886211cc2a750c386860d1450046b38d66430a8aec3ab0795455633b85eb0ad1446e2978b70815302a414451198bee323a878c1632289430e1f084d09ed73dac3cc509f891a18e283cc2d50cc6132a759c3511a06057c75945798bea1a4c2bc505b8b723d7a829c10505a9413630990f49ca3183c728502f87be16427e8c67922c13ef611b8dfa9b1f04446c74e518bea39421a7c2471c990c8e121834f17423c5c1914fbb882e455279bc6791e6d3de6241902e9ec702048614f4983de3e7c2cb82c09d470a7c12181ef06523d241604e97a1e211aa728c5a30c65393630684171009106e20d919e9c7b05840ca4df58bea3a8a6f4c29f0949202e2ca880a9b173e847b1905291bb0d3c12185f111b9340e1a886f697430d3c795420b8696082a580c0d7016d2bb672d8e5f0d7e38fa569c0db1e992a8e88791430c6d29f62e6870094e717dc3804a1b9e2e1f522dfc3070d3216fa3f1c5f30fc515e689e857893e3102423349bf8d3215c24c7c039006e0b723f1c609082e1e5a379c69120011a567538f928ae30dec5fc40bd8de615c434c87e3017a28c434a8aa3060e16fc5398505154628c458089e5013604447dc906f1fda337234ac6950fc602f41b3898e8d2b1a54379c5290ae11a5634a80bd0a061f8c33c8b871dd220c43bc8de913ca28c404d91b71a1629cc7f68fb88d2b39442b8c9bf0fc615c419e869517121bcc1b389f3155628f404d81111f651bce4df8695171219e45d28ee910521f848a5816113e51a564ce87e28ae31bcc50d8695017a14145558307017a1ae474b85708de71a543488fba8d2b26fc3f180bd0a0627c453e869515a602f433c84f71f7a05743794ad3817a140c4f88b8715460d5c6c54a7d974a2b4c5554695817a140c3f183850d2a39324f8c9bf13e21f8c1538371066a057412480bd0cf22bb4379d14b0fd220cc379837914f92bb61bc8a7293e302f428189f1174a39741ad8a3c93e32bb405e8503137e1f8c33c8fbd070a0574726914b0fd23fb40e788331a0637d4379818d13e12bb63f180bd0a062e245c383851bd239324dfc0bd161626fc1b880bd16021ac4293909f15d926fe05e8b0b017a1f8c28289bf070a073c0e28df495a70d5c72e4a1ba03e1f8a4c7c6911ef11f8e3f18ad31c791f8e7e8833d1c7a286c1bb8699209a28c44c7849d02c645f43f185c3174141363a980bd0a0a471c4f24fdf8b463e827e8ce3d209a14a415f8aa30d222d762fb870294370ddc34c80bd160212744df8a1b02c6090c7be8b5d0f32170488d4e51817a14a45804e3d817a41045858b8915ba27cc8b98a3c8f370dd43cd4571961615c471e8b9f20f20f0c1e88e509f9710243184fbb817a3de628287049dcf0f0c8b34edd9b3639b42538e649d2f0d544f94de986b628c2252c6e509492fe63058ed8974320ec76c4aa99fbe2e8205ec0bd15522da6297852916d12aa682086b9017a13cc5bb84d7039e3b9c4f948fd85520e0c77f8c571db91e561838fd08ca340a4414456f86ba1bda05ec56f06fa02f48208529154627941838355038a0e7c3cf8e771bd116fe1a9880e817b2aa48ec80bc8adf2aa405e90410b7e2aac18389f3022219444f981cf0ade07147dc906f1aed19465c485bf13e62aac0888aab13e60d540e2919522ba0e7a2dfcb8912aa256415486eb0d6e1a441b382511ef2007c5fc90fb11f90afe1bb86990dca0afa252c5bf0ca2205c78f883d09490afe183829f067e1e5415f85bf8b8a16fa3cac33f060e0ddc3ca87a31f76067c1cf4aa9a0822aa456983751d2d2b4e2948ad29d2f410429489e502be28c47be8f1f108237a67778a3b20b62e0a666c1c502be36f2554c175039e2b748eb89f2947728ec2988529164d28ee5c488fd8a4e2cda105d1190fed02f682088fd017a1ae435b8507209a073c8f48e050552082c20f8de9038a4732105c507039e38146658ccd0bf23bfc51d84830c26082c5e34a3b9d2e47c2105c5f90c6208e414d806d00b2419461e820a941735140d48df28d2b1a54554835314751a561ab835b141515be1bc837d14fd082e37785f90bce18c431b825104720a6c34a856f20c902f6820904d017903fe305837b06ba3f2c76c40bd8a0e333466588fd23d2073c70291f3083e108c07f80bd23dd03fe21182a50d6e0e0c7dc84f7041605cc16480fea3e7333466585f91dfe47c42418e979d2e47ba8f8c5f9089240748f7c1a91ab13bfe30a8efea3db396c72984a71b1947ae2f8835b1ebd47a6569852915b9479e26584c9093e0f928f2c3991c71478e115829a8417108c20f85d90bca1adc62b828705f6082c0968ee2a1eb43d45e348fd8bf200ec01a91d112aa24e429288fca3c32f1c13f8cf6a3bf1ea48ac51dd82ea07140b08dc0a3b738146cd81891a1547662ff8ef8a3af07140af8dc0a09b141c19091c702ea41344f2516b9a8a06ec6d74de9839e1ae455189e5060e04440e2916b1bd1362e55189e5060e04446c551d586ea0c9a379ce450de617bc50d51d39a9236c40d08df4a3a3120c8e7c41f088d39f61a18e7ca39b149c4e451cb841e0a1a8e3c321038a471a8e4c2d7059a0b728b9c16322e61f9c3f587790ebe3c7c1c851c7839e)))) (q (q (ReplayFast.packedGroup 6 0x25ec1dc8b9b0a1e2cfc241841f23ed25ee34691cd0ce60cdc4fb883111be02a42f485670b2624c458885f913222a1c30a86310906146c59f49318d1a47345b280a9066e27dc3398a6917351e4628485468b8f171c8ff4591878617a47db91670dea061c0c7914b18ca28fa19bc3370a521e422b7c3e10d663da47e2812d1de90cde3c883370d1a2b645c289310d1a27ac24286130d1a2d544fb80a90ce6195c32a856f106220a446f8e770b2229e412590fb160a20e42c9837d0a5e3bbc5b78fa1172516464a286590ca60dec2b88eef0d422e4c5b78f690d660f842138425025a413c2c84791a39a1a345cd868d239a02a44fb85e90ce61e4437a835d13fd1e468e6868d13ee2d9424e897f12f602a42f48673106220bc46f87c10f66149c522835b0f222c4420c83c301fe3e3c51f8431086612a4110813f07fa03342294791a39a1a3432b8527167e184c32a90f4866f473405489f70bd21a34339834514e20cdc8ce8b9a866f27dc1a280a90bd21a3433983770f220cdc2948a78866f27dc054834506ee3d5c190868d13b21a3419b8529126314c459644818a522cb219bc61513ee02a41a288371062237c1bb85e90ce61fe434686570caa2a0417f8efd0b2603fc2b38337126217e42404931960a148457d43378d1a196c7d68931066e0ba41648e4b094e3622540c529172529c68e6868d174614a45c24a699eea20bc3d988310f8212741e190f70a6a12a24fbc68d0d222e644fb852316f927de348868d13ee20ac5d84a5f87723ad251fc49d078612b22bfc7730ed615fa514c3c323023e3a4fbc68d0d2214a45cc49d58136341a3b0d1f9107503fe41c8c090de902a634680a90d2603fc5d487610c3e2a024c8c1c71f4d1d8634980a90d1a27dc34980a90d1a28fc1488b3906b6297c4c840ff8d261a340548529171902a6054869301fe29a459c8761145227541b284650522297e8ef883494370d148c18f1708c91d8634980a9167217c451440ff81521a4c07f861f16c1161e41787bb1062200c34d86730cb6194c2c391650d8503fe34980a90a522d42054c991105239dc41787bb0ec202a434c80ff0d26286c292852114be2afc2b88a70957f19cc32c8d8a943726444148e770ec202a434c86931435297e2b88a5e943715c453a49918d262ce433989908ec302a459c86930ec219cc2b7852913cd264637b835d1c8a26424fac38309ee0b2449847618ec202a434c80ff0ce6196c41787bb0706448a3b0c0a90d261d842948ad48ec31a4c59c80ff01521d8433989cb868a1bda3b0c2ff0b261a64339865b105e20a43dd8e77224620841b88ed90b8618243b08efd159e3acc4f04761957e3acc4e540a981523d9407f40a98d2627d407f80a913f507068a58ed123a102a63498371167219cc32d856f06ba071441488350ec21ea41d0918b051e0c0c50d861b041e45c41c1812715c2057c75981c1047a02a250dc1c5143527d607f8b390d2619cc4fd856f038a20d43d489f5060624c450dca831f4e29024fac1c506ba462c1d1837906ea0a3c5418ae10496406a498c65b0ca645d2408ca1b17410cde7d6838f03a1064631585e681ff064459c86930ce60cdc34c860b01fe0dec8f5899081ff064419b8699167219cc07f47d58c16091c1bf83511262340a19bd1cd0d2606444fd8b390d260de40e28e8b14810646349881103222a0c3498653105a297c2938a748323187c34981911022258c4b38ba7167219cc4fd856f10661d7419b8ae10ade20d43d488330eba20a4753882f0f760d741ba81c52366057c8c583a10faa0c2c18680cb13e90cde34989fb12ca194c32d8c570d22195c1258f3f066e290416482cf02ba0bec0f180f9038a39cc5868ee315a317e477f41918ce61a4c59c881107060dc41c4896712c62b844fd83510ade07140af8eb3105e20cc41a82430f761d743d491b30322462c1d0813d0616032c5d389f58d360a542cd84db0d8120469018b8b06e22ce43498673070620444fa8ac11a0620a473b920493eb2b44777481186e226d44fa8eef10761e4c38e881113cd2e2e9018b390d2619cc32d837d0a52481c56a8f3f067a1bdc4148e771dde2e2a903cb390d2614a4902883b0e3a340c4f352058d3219cc7778ed90b863acc4fa52038d2614a453a47838f063e725c7c0d701692ce6348869316722eac2948b8e96731a443498653105a2ce42938b8e95c71a2c57152018b5618e28ffc25508652b8e30886a50aed2b5e0e28dc095a31e0c2b74ac195ae149c294852315822b8c73d8ad082e3021c0b851fd88ce42de20283e69e471c7477445778bea16ac85b8dbb0aee18c479186d6a3f705840ba8ddca173104485c467b860e19ec36151f98e3a3dd28fbc507088547d61be89b8a3e71a2438051f19c6e36142538e32a3df20e41e19180a2c3134c2539160a3d3107c2418442a3b3120c3098f04a36f445c6048f748fcb17e43f247cd88321f3277fc6ef1dfd340e33f8d028de71bac379515186b246da157c18922a1093e12782aea2c70d148b14f8f8d063e3a8e8c67f1dd13ad62fc91d090731a0c41c42ab85563ad27cfc5ed1f3d16362c985950b1a2eba8ebc5f90c651f2e2f685951f3e1f2c2ac51cd8ca63b3a8e3c48d0892113480684212192267a3f2c48d0c6d17163f287eb102e3c7c2e28328a33f120c23351958d22) (q (ReplayFast.packedGroup 6 0x191c181905309550b3e28980bc80631a440b280310513195c32a90fb1682149c5ce403185a20cf432b865521f617e40778165066e02a433985e9106e20c4417883311be200c3dd875d0ace0ee417f848d055600c42f384470c02183c30a80931fea0edc34d85850d820f4c26984a705122cc453d80af1a2d0a261448e3d13990a2632c8653098e0a22155c94b0a4e2412018c67301520cdc0b280ef0bd20cf441b883111be159c17f848d0cae195487d85d7055620bc3dd86c10d8624c425384dd09a610dc21085330782445c018880305a20b3c164865b0cb2194c29684cb098e011c23b83d3076e0f942c4858500da101c02086051c22345466f8d970182114a2ebc673015203bc2fc85e9067a20dc41888df0ace0ee417f848d0a66195c32a90fb1232110c05485e901de19cc19e88371062237c2b383b9089a3fd441787bb05a210ac19b82ab0bd2159c1e0911700621b0436184dd094e24c46ca8d13007a031c79d42ab8bb20cdc07780a9067a20dc41787bb104220a43f082d1059e0b240b2865b0ca6191c34d83b72332175c20a8b2516620aac27f8ee302ba0a4a2ebc6530bb2466432d828908ef0aac771829301f205d41969068876f2cf42938b9685ff03bc19b80a9067a20dc41787bb09b202f44b7869b0cae195487d8165076e19542fc86570c1e179c21180a9066e0cf441b883111be03bc339882f0f761b1c2f48567077220cc39086910a0e11dc31b847305fd11de765844d0c5e39ba1dbcb3d0a1e2e5a17fd1e50a7909562ed85f901063b2c889424d8cae195487d8eb5178e020c76541c1932220e2077c24d0a4e02a41db8673066e059417f824d0bae0a8415880ef0b262c6c7d085231699044e38b80970e3503be2f486e30b42167c2c98553093a0f0c8e889f7038220c44178ee711be1f043d98f8f0d7643dc7db8a3f0952461c07780cd00f204fc23b8113126e1d247d08739120e027422a82551f75175e2d085950b3e0ac4587897512e22d8c23bc3c3093a17a48e881c1106220bc77388df0f821ecc35d90f71f6e28fc25480ef019a04fc724424d81520cdc2ca8165172e11dc1db82a105fe164c0b28337015209347d089f716e5093623b82ff076e0a840b2824d166111de0b28b58876f02a417f85e9066e16542c98165076e11dc5ac8b970c1e175c811447781520cdc0b2859308ee16545b1860f133e47645af850f163511de05483370b2a05943b086130c1e11da3b0c3370b260edc17f80a91eea175e41987210bf2267c31880bd09b211cc29e458da0ca16321dbc593076e0cdc0b291d90ec202f42eb81c913dd1d865af81c913b5175e05e81c90a1e27322d4ce330aca38321dbc3b70b26183c4cf458d8cae195422390a71d710ede05483370b2a05945cb83b708ef149c59e43b78b264762191cacb143629b217fc33702ca1a445b382ff017a02a42ca8baf0b262e748b98fa10a1a2e0217fc1650d220cdc0548595175e183c2c98b67133e2c4c32982ff0c6217444608639086611b45a08693064613141db443381b209f48f142ff815205943488337091a2c4c2f58485168211cc3498653064613142c98595175e2d9c2a9843323521ef423b82ff151208fc7264477878632b2219c1650d22291a1dbc0a90b260f0c21581650d2209345008639148e450c4ea43238b2a2ebc307858c849b0cdc05485e91eea20c43e08477017a46a423983c30d2210ac349865904990a26227852c849b142473283ad079e0f440368071076e072c2a841d18a26146c598412b9e8e1192059c2ff0b520744203820f0c1e04ac0968075205e0a64059824d05110a860b28f6516123d940b288eb11de2bd419b852715de144c29180bd14c62bfa0f5c149099505a64718eee82cb14a419b869901521a4433986590ca605946c08947129214bc298837d16e22cbc53185d71729059605485e9066e200434c86730a620df43b086030c1610cc47a88f914ba2cac50f89f505fe0d6c7228abd0b263fac418882f10220c8c46f87bb02ca05a40cf82a1222e159c36181eb074110ce3b0860b0c020cdc400851d017a14bc33980a90bd2194c219919915023bf417f8a2d0b26270c1ad80ff15ed10ce3b086030b820cdc400851d06fa14c433980a90bd224fc4a18a3506b639144e18feb10622c0c46f87c1078603fc7c784330862167c2d080cd04ae202c2294a8194de224c5314761866e0df405486990ec23b62535c48515d527de26b89f694c71964242856e93ef0f0c8e88f5b1e5926661b88586932330248e84801866e1a6405489f7150220041ae89990ec215c2400c991150202a44fb85e9066e1a643398837105e20a43dd8e770ae229942908a63157e29ac3fc83711001264654080a913ee17a419b86990ce614c44c84a81950214a4567c531162d2a061be83370d3202a433986590ca629e477e8a810baf16542eb8eef07a620f426387bb1ec12a062948b5294f314a4538c52f1685296e0e28e7293ef1a442948b5693b3184c23349c38d263de24c8ca5b0c160dec7af835d138525fe13280cb04c124c62d0821f222d238e4718f3690170c341ce44d989b202f2400c7bb10020cdc054865b0ca6202c8b285588d1b141c7024337866e14748e6868d126229124bdd03908ed24c64fb868d239a2d9405485e9204647343468931162217e419b85330d22) (ReplayFast.packedGroup 6 0x157c0ed48019fc22e7a3f7c1c9186d1f7e5a68b1b0a3e2d623e2c0dd21c91ef6336865705b6156c2ae8ccf18c2323460382b90ce51dbe2ad856122411d8664f8c8d072a31323a4c541039d1c9614f8685048607bc6c88c9d05791b1e07c8bf68d8318140b246bb8ab6157c62586d3219231f2349d1a710b91a4620882c88ce72acc5578595156119564ff89fb0b2a27f2324cab5140204445b346418c2a383a302c0bd16bd175e071915289fb103c52984fc8b97103c79845c19bc233cc12b8de48b7302f40b2453b9c0a39b429d8e6a8b1b0dbc19a4589804e08341f243c58b960f122c3c037006a00e46c18cf9031237822c2c037007221c449e890d115607bc0888d8286cb0d841b2884889bb103486c44c58b6616d403a44799ab236e40d08e0488ef355422c8e6688eb184c0258045083e3c3a22dc23f1e3910de1ad85f106f62fe441d871d0df1106e344905087bf011c02584d087a7144c28e8b9a876f0d3404d8f6b06a30d347bd434fa13a1c94810433786aa46c2193c603048617cc403432390521f848a242ff883e46920b2c16517090b4620183e682cb0b440b242d5819a43fa168c52720162cca167c5530bd23b9441b42c98aba156c2db42a3846a07e2150d0a71d9509363058f0d01061e7c31e902883c73db474a41958bde3d420b2c52917450516040802881df193c3238641068a0ddc2dc905b1fe21bd2059d0c313720d7457240af806200e401b82da815700c48e440a9883e467a049c6111e09020e72287ef1e1900c68e6816500622d640b2803114561a445b380a901062bd40778673015602bc536823f012502be0b2803101de0cdc3488b670152276c1ae88371062237c88b81e501062bd4490891d0cb6195c32a865309ee27d47dc81e30706092c1648b6305f6161c07c86011dc643e2055c1650d2200c45b389db145603bc339833701520d7441b882f0f7620a475387e10bd2196c565824302c60c9c194832306e2193c324912309fe2d8c2e08586812717a437185531c8a0d6c41188310126237c20d856714be2c6a041c1650d2200c45b3867301063c8c40f408382ca00c40418b4d0a462d62041c2a101520594348803116ce17a4490891d01de0cdc2a98673054620c441488df0ef2200c8aa856703ca0efc0ca8b1b01561b04363869b06062d8c0578a6d01060b3c56540af8cb6194c0f180b322e102ae0b2803105420a8c4188803066e03bc05488df22aa1a445b385e90ce6159c1df81951636105c0f287c5028a14cc490891d0cb2194c26980ab0ab22d8c26582d1015e093453640ab89a612bc0b28031123e246c19b830b061a0b7c05582d182ca00c4490891d0cb2194c26384cb07a6116c306860514da2d8c126c1e3016506560778673066e12bc299803102ca02a432c8653049a2d8c34d85590d820c2c18684d309be131c3ef83d30ee606520a2c4af054214cc01880ef02ca0cdc05486730cb2194c1688b1b049a2d8c34d85590d82134c1fd8145098e137c1e987df0fba1dcc3d8847d009e0a8c41888df100645540cac589032a434a168c03102ca12bc1508533123e246c07783370ce611d423c82d10d821b0c0a2830b05bd0b4605481650d2200c45b385e901de19cc15188311066237c3bc875d0ace10bc1678acb068a46cc4ed42cf8062059419b869b16c627d44ed8a2b22a229b2151c1650d2200c45b386731dd10a860b2803105132d7c2898b5884ab0c0c2ac424d82ca00c4490891d14c5076e20383e4832b181c2c241678bd625ec41c40838dd20d3a018c0830dc600c40778165066e02a415886730cb2194c7ba8831105e20a446f88030f761f8441c911710420a845848aff161e127434d85591f321b0449881db09a6131c1e985850b121704303820309fe1dbc0b581670545020e01880ef02ca02a43488b1310721fcc3f08b9d22960584500403181de059405486910ce6020c5ce85e9032a05943488083173a00c42f285db0bf203bc19b80a90ce60ee412682d1091a163431b424d87722e742f285db067a20dc41787bb10422dcc12680bd12de1a6c5cb81d109063ad41f091ba849b17942fc848d04a9020e01885e50bf203bc19b80a90ce6020c167848d051209341dc825588860954223428982ca1a442938b40849b17a40cacfe91ee9020e04180310bca176c0ca84830bf21a4c32b8655049a18dc2628e96832b1a44125836c81071a4c2938f79093a00c42f285f901de059419b80a90d2219cc5a085e905a23dd42468831105e20cc46f87b30f761d7488b8567104207941dc8b25088e024c04189cd02c20a2434d8b3d1a4e273448286590ca6134c25384cb098e065409683df06a240b45614289866e19cc32c86530d821b0c269830320f100c62fc80ef02ca0cdc05486730cb6196432b86550ca643ec018828905aa2cc47ba8831105e20a440187bb0fc2208459282ff224e10542e085e70c1e0edc34d899685ff05740b5833915850b5614481650062196c16a83390a4e27bc56d835102be373216ac0a9051217a43398691066e0594077803105fe12342fc865b02ea3dd41998831106a0dc446f87a9222e159c29381e50772252c4f7843701e60b54181918a886f318c00f81731dc64532144c69102ca0a2217fc0bd05a2144c5ce42d189b202f42f49023106220bc46f87b30f76445c4b786c703ca))) (q (q (ReplayFast.packedGroup 6 0x4ac01a83030ab607ec18a83190b66095c14780df19923ccc45f888311aa238c3924257856a04ac01a85d50bbe173431b88e301c231cc66484650522377c44f41fb84761754336855b0b9a158432b906b0d220b748908636825715842ad82b50256095c0fd831103f20ad4095825703f60c440f385dd0ab617342ae88111fce235c2db8691081a111c4838a4715ca2c4c1a08bc3192210bc64a4907993e238e1a2835b142d235e5e88c5f1936096c5238345142d2046095825703f619b432b88d68ed710342db46c18bba17342238cbf17a632ac12c88e28b3f2f3c36040ff8bd203fa12ccc89180d07ee15a81e703f641ac1b582590ed5095e09582b5062a424412b4465856a0c540f385cd11060dac52388d104b33f5464d425784ae0dac5238fd5193d095e1b5876b06b6327a095c2b503ce04ac232825904ae0c544a1890684af01b42ad855d20f642b45e891ab00d63a3463683030ab615840fc8c5f04ae096c63f8c9b01b20b1c5f48c05031228044fd84cf04e21ffa12cc465056a0c0c0f3855b0aba241c8a988110b3e0a4412c8a828b3f17542ad85cd0aba31fc11d859f0b6d09662f68a89150a2a1c1ad825890230ad48a981e70ab6424418a83191292227444f8a83149613144084949856a0c6418b81e70ab60a444a48c7f0b663cca4a4c2b5062a079c2e6873f052222fc4688c7e9287177c336855b06de0ce474d907f13f6133c39f89ae920f46ac0954465825646ac27b833d056a0c0c2ae836f062a25242f681c5140227f44ff825988ca3d1c2ac412b856a197c336812b07063ee427b8c572152096475f82b503ce17742ad85cd0aba312c5dd8bf1047623442db840d08261044620844718fa3114471c42f15e9234618c8f8a84b317542e682990c82036c31b412b856a079c2ad855d0ac204ac12c806d00d607e446890ad062a0dbc4718bbb187e096c61b48e38baa17342eb80e50c6d23462ea85cd1896175c072863484b3454c12c836f058a3afc35fcbbb1876095c61b42599d7e2eec61f8259187504ae4ca812b06ba291a095c6bf056a177c336812b1d260ce41739063182206ec5f046bf987e04ae15a830303ce156c2ae836f1482290c52383150bd219f4522869b02561b0a15ac6bf056a162a3decc0b17b2068460f45a1845e084215ac5a111f21ef432b866d05ae1efc15a89af156a0d7464f47bd91f216843368657225e0dba3b5c55b148e2ad4572834111c6315235fc6bf11f2052489546bf9196197c2ea866d0b9a18dc07286bf15920bf235fc5cd0baa18cc31b84110cbe156c2ae86570d7e08bc0ab86d90b6d1afe2ea855b0b9a157431b8633082203941178f8b0b6d19ce3da83d68b4317542ad85cd0ac21dbc15186328b3f104431b459b8a8a40aa1d9c65f0cae1b620f3c65f0cae164c1d986d703cd0e8e628856518e9081e2ae855f09820f9a0f3c59312de241c2ad81e7175219d42ae8ba70b3a166c1d9865f0cda0a3c520835b1c8a20d43d483a30456081c17c86bf22dd0e8e2ad81e707662ea4483856103f219cc1b789070766156c0f38ba90ac207e42ae8ba70b3616742cf8675148239142d088f90cda195c16d83a3028e1afc4a481cb188d167e2ad865f0cda167a2d0c55b03ce2ea42ae8593076623e45d3859d0b36241c32f866d09a6053410385a11e66167e14c8a4106b63a34468859e8b4317542e6840f0c61167e2ae855b174e2a0c303828f0cea259c4b18a41053617c4722823f017e250c418830d060e1de43c0872904c21dfc3b581f2840f0a3c2ae855b174e1a6c33a896712c6197c33682970456290454182f90be20d6c7228823047e181c1b88831105e020c3bc87810f760324130877f0d8a3a040f9830d1fc9079e1d989070cbe19b42ae85e90cfa25ec14789c312e225d45d6859f0b421dbc339833d08ca20c441a87790f521ef414b822b12d22a1417c8823047e0dc413087ff074215940f386bf061a03243948773040e319c48b8c6a8f7b15744e18bad0b260ecc4b9897b119623e43b785d50b9a18c43de8d4101ce051c86846738cda156c2ae865705ae19cc1838357190d270e4bd855b0ac244844ea855d120e0ecc336855b0cae270c16b8c5506ae19ca4e1c3b312f6270c1b749d5876625ec2ca81e5138615742ad867303de29124e1c8f90cda195c897497392e616544be4997a37e2c424c8c257178925ee2c9896f8b9a175431943b38b2617542e683b30c6525a652285951485100e74a9025142d0ece1d985930b9a1754318876f18c215948368caa8767164c2e685d50c6208dc2ad855d0ac22e9c1d98cb70b0631bc17282eb042209f46518c1b03722faa1d9c55b12d2259407382370cbe19b4332855d0cae100c7998f2f1cfe0eca1d1c55b051e20d43d483a306ba27ea1d1c3a31293156c8a349438ab60a3c14c8a83148239141ad88350f52464a49fcb630b2a2d923ffc7ff106d24c62ea85cd0c62229c0738cc8920f164c32f85d50ab617342ae86571756260c4c08baf0b2a2ec43188633194a1b5c45380e718e123e632f866d0aba158417d87f51fe523d67798c3691df317c12b8bd091c72eac0f78a46918332c4653842f179121c68768a2b078628721a5c29f06960af240fcbf5094e31d2408c1ef18bd202e6308c8304ae2f4a403cc61191a0ae460348038ab6157c86441db8aba) (ReplayFast.packedGroup 6 0x30bc0be8c0291c7197c32b8b490daa2d2a46bcc2f0302326246ac3fb08f63ce426f48d1819e03245e048cb8086010463448c186fa1fe245fc0d12125227e115865f0cda0c02441c5d50b9a095c31b416782ce24aa401ccab0baa1734401906d0c6121c607281ca90c3037443047f98bd219f43fc486182ae072a25cc1bb183112ce25c84b3096a304a25cccb30972305a425c1491f51051602380f90289207e22b84591961200632f866b099b011c02584cc8fdf01147c447df8b9a195c09587028ed710f488743a3808a0e8a168c55d0abe0b4239fc4df09b2138a0a2c5610abe00d40a2422b845609f4746472d8bd640ea360c27f1e991afe06e8ebe8d77035c75f469180fe3b2a2cfce9d1ddd0f2e1e5819903362f5a2ccc06f03950f5606b90e4879730340d68bda874700dc2b0855f010e03cc014431982ae1662103cc431872160c625416782ce333a0fdcbc5179a129c5da416798de160c65b412b858e257a090cccf1956159463040ff8d0603fa07bc81f18f502ce603907d1865006e2b0855b003602cc32b8ca503f2173432f85d50bba19b40fd80f7119623e47a586d70db205341038c3d0c5e0c642628c1d20ca037c06c829908d644bc00d865f1e9630f432b86d9040e05342b0855b194a07e42ae812b174e2abc59d8b0d11820f545bd84e7025a0484400872c8257197c32b86d70b261b642ad855d079604ac5588a91152e23041ea8aa109ce2a740b383a28797197c32b86d70b261b6450e8a210796139c5158167147904ae39f81ef0256296218cc5dd0cda156c2e68035015e259444088bb1fa607bc09588ea81ef07ec2b0855b003602cc32b8ca503f21734380865f0baa177433283150632167c34886311c2e229c073853f1e6642bc858829b01ee1aec35f88fd117621740f787ee8d7f0c6400d85cd0baa18c4453855b0cae32940738f330b3e0c54181828f0e060cf435f893111a61c9445d46bf917e1c9446a46bb803617342ea86310cae1c0470b853f12aa25644984691816607ec18a895f016616cc61e862f0cae329418c86550da61b0232ac0df215e3ae22cfc319062a195c00d8ca50cbe156c4408883148224c431785b30da60f3c60e8c3d179e037c51e8871024a26545e28bfb031231020fdc01b016617342ea86330c6e15842ad8657194a07e4380865f03f63c9424a8785014e1b6418c880b079f220444184c483f7006c05985cd0baa18cc2c986370ab6195c38181fb01ca036c2c5831506d2190466883a3947a2e7c555873f14fd07ee05985cd0baa18cc2d98657194a073c2c58315063242bc8588eb91e8207ec4aa8959098907ee2e685d50c66162c32b85930ac2156c65281f9180e071c35d86bf1455079e20982568167079c00d855b0b9a15742af865703f63c9438083cf074602cc3178485092614fc65483e521d2331465a84b30fbe2dec1e18afe8167006c0fd83a30b9a195c2af855b1e4a0f3c05980a70e061754318823904ae104c3608fe708cb198c47c43cb8aba290c50e8a2f14420f5446043a38baa173432b836b20ea18da0fdc1cf03f60dae2ea85cd0c6618dc2c5823b0d2107ee0f381fb0c5e333a0fdc5d50b9a07ec318825784720b220fdc1cf0baa173431884130b3d079e2ad855d12f61dbc32a836b0746079c0e781fb039241b447a41e78036095c2ae855b0caa157c32b8f25127e450c1e781e70786026c5e243a38b9a006c32b897b06d61c0412b855d0ab6195432f866b0abe2e9c1d18f25090a124c29f914303ce0f9459d84c701362f241ea8b7a874715742ad8655039e212c0fd436b8b260ad62ea85cd0c61095e2ad855d12d229020fdc55b0aba2aa20f3c55b0aba265c58640b38baa156c2e6855d0ac201b403581f90b6e02cc0f3863501c2125424880e503f6290440086be83f7156c2af806d0796158403581f90aba25a44cb83a303f62ef404d865483f715944c841e780da15742ad806b0b6e17542e69058825731745de842f18b102ce036855d0ab601ac2db85d50b9a4164036855d0ab601ac2db85d50b9a18d463f849501ca02cc6258a3d03922652059c55b0ac201ac07081f911dd006e00d81e7199d006e0fd801b02560ad42ad855d047616dc12b8413016609645b340b3930615d47f3866d0bbe0ce40598c9e83f7006c4c1812b056a17542e681fb11a2037c5f641fb80360ad418a8ab5212204ac0f385d50b9a07ec7ed8465193507ee00d82b5062a2ad418c8317130604ac0f385d50b9a15d40fd90ab06d6007431a876b01c242c23b5c06d0916028a0fdc5df0cda326c19c833f15c9006e15a81e70256006c84a855b0aba1dac11d85b71fce017c0fd8c9e8ed717542e6876b046e18ca3b5cfe719360d7443081fb8bbe19b42ba83390165006e15a81fb0036095c3b585d50b9a3f2a3b5cc3d03f5095e2ad855d04761daa00dc1fb02560ad42ad855f062e0c5418c801b10220dac8648256902317542e6863688cb18cc1b5c0df220a20441b541fb83f6095c09582b512de037c88291531f720db212bc1e70baa19b42ad85cd0ac2195c64d835706ba26bc16e91210c6507ee0fd82b5025617542e682570b661b4c232863701be4414408cfb922a5119615a812b006a038466482591241095e0fd82b5047604ac2ea855b0b9a15742db869100da43747dc91530c6d07ee1b682b50476)) (q (ReplayFast.packedGroup 6 0x17a441888290ef23a9c0bd8903057e221c4428f9310c50afe0bd89030c160afc12383450e190afe01d85e111922284810886681df05ec0778899119a1f5442c40ef857e03bc1ec42bf857e1e0c1ab834511410afe0bd8887057e2212077c69902f6240c33f833d1fd61e0c44382bf01de1294442829d015e0c0c8c588468f071a640bd89030f062fe210dc21b055205ec42783d9015e0cf41818f9d105220d473b87a90ff2226443d837b1f051fe634c817b0ae21fe2427c0350076213c1bd886b106220a446f8e7717f23bbc34c896b0a621a84480892d1d6a3e847ef88e50b2620e44ae486b8cfe39147ce835710c9213e0bd8899110a0c1c1ab87f98ff214c444547f98d3219fc0bd803500763ad444485ef23a220bc3dd86c32266164c4478fa111e6225a10dc17b006a00ec2f088430bd220a473b821b112a2214298888b1d6a22243cd88628bd3474433f86f11c8a1fe4056421b9086086c2b888550d4222a210dc03b0bc21c2c42a85710c8e1a8410d892711b617a41e18edf109d215642a869f0ae121562948531128235fc47b4813807200ec87747f98bf221aa3cdc3c30f351fbe43e83a310ed17f601c803b0bfa15f23dcc5f723e51e6e74a8c091d111db601d85e112c11c562fa857a895b0acc25646c786de33d21edc30307b51b0601f8f268d2307bc8db45b99f720aa477e820f0d6a204a2c1c55316e912de6968da7035a3702237c1c7038a2152225c35f02c63a8a200c36d07b10f6e15280ae82f7018c030806500ce05ea1d3c97d123a018c03288bb063e1a4c183885d00c6018401b81cb1ad90ade2a988050eea364212ac6831a65086e01a803b1d6a248c10d85210a3e241210dc9350a4a23c2102c3c31d1105ee10280750c3e42bc858821b056e05ec294891d0a52187c4c0867f02e63ee475888d282f7187c1028075216242bc10d82b70a52144c4aa820500ea0e8c85890af04aa05ec10d82b70076187c29488d3123a25940b583751b9e0f0c6e9850111d50e8e347913c856f187c4a582b706420e040bd88530396333215bc8c504ab05cc7dc421b840a01d401d861f06e20e0c15b83a3118a252c29785310a3a248c47b89391dfa250434f86030436251c1a287f91db224f441d871d1f7e17844a2421b8d6e0dc4375890d074e251415f8eef115620f4152821b015e1eec12a893c874f139c1d343d980620a944c743a3856e081403a852907450e9e34491970db10e8e30f85230a4e24d448286b7123a187c1c188d3074622ec3cd91e111d50e8e00d8031054a1bcc4c7833d07b10ade1c1820500ea187c32c86670cde19ac15b83a311a6144c2938955120a188448e83a71176263c19e83d91e4a22043a988ea87b346844c043a78f3643d447543a3840a01d429482b78cb20e0c01c803b0c3e23144a5852f0a62248c47b8efd12820adc49e833f8bea15f215bc69f121a0dc4341833f06060adc18a8fdd12890ade34f890d0d06126415b433f8cde126405782b791560cfc6f442058c3e011402582b7040a2424234894d0a2612144ac42058c3e081415bc2b70a5214c447d42b78096011423485290a3a121449d42058a4e253207bc40122b9033e1be837514a903167e7803101e902fe2dc89d280ff17ac82e404f88b2115c7314009809e00241d181cf009d00260278009017e3afa028c80307720962004c8f9001240740628bdf018e31e2027c07f017e013c0288c45018e034c5ed8c3b0d82227a028c009009e01fc8808c48809f002403f8c1f009e01341e5404f809e01fc004801d210e3122027c07f00123114063901d17b5013601a85610abe1fba004cbd30196033c10283d91ab60b440048c77181e032c63d84b700fe30ec05f82b7019603045ef80bf10060ee45fa80f7139e060c04b8c250eda113c78c400991f2033c5e980c100fe02fc004822b1d6e2f6a004c8f907b218bc1028d5b05a2033c03f804d00a2013c05f880308963adc6238c39040e310c1d384b707b611bc3dc80092135112e47c80cf00fe02fc75b8c0c87b3033c5e980cb019a01fc05f8c4518f23adc47c4205819e02fc6b7807f1899033e5e9807f019e08142a2853f189108160668cbe819f197c33584cb17a601fc06782050896160c1ec8c0d0a8630622c1cc470a86330a225c803077217742e6844b0a8631321ecc5330196030403f804d00a2200c2ad855d07462f6c61d8c430c5e08ac1d384b7040e0f6c57c8b790f6a0f0c3eb84de8747150c6654205819e2f4c06080cd0baa177460a8be508ce02fc0d88f191859033e5e980c1019a200c2ae855f05a2431c60a8be5197632f425a81b1185a0e8c5ff84a711c501fe064807f019e06945db40cf819201fc0678bcb0c5e2f440618bb304562efc1028bc90b061a4402286c707b11a46401855b0aba00e44ad856517790f66064807f033e2ee203fc0cf00fe1a4445f407f818601fc5f5420588be0dfa03fc07f220205140d28c1880ff01fc06782051da50dfe2ae855f21cd0816067862f040a067c61842058ac2033c2ad912100fe113c22f80bf033e08ac401865f0baa177c336855d1846308461583d903ae3f8c2c187b90e2a0cec6148ac10ee6006c1bf820491a30e9c1eb40cf819e23440d28c0f028a067c61248fd81b21b0247ac0ed211908b62ea85df0aba158411682111d860b940738f5891df) (ReplayFast.packedGroup 6 0x440098039007601f44b085f5043615f410886530cb60bf4415812e80fb015c0078979060e05ec44d806500c60c7c43e817b00720a440f787111c0d015e007802b02f600ec2f080571302226c4b0824510fa0d3c1c288ce80af003c0159035123a015c47585f90159015e015806500c60184033803b0bc23ccc3cd8880801f17dc007807d239a1c0a007c16b00ae018c03081fb03aa05ec38883670022003c44388c710ce21340e4829102f204620b5c05703f600441b3800f02f2018403181d508de37040b5815f10a507ee1b4806500c607ec18f807d02f6004c3588e7105520e1430b904883f70da403e8385048a01f208cc037006a336205cc6851f2101f6015888100ae05ec44e806300c200dc01a80390e220a446c28cfb10ba07540c485c080af1bac015817b001e005402b90ed00fa154c2fb825d003622744758119129617ac37381fb060a2414214860d017211cc406823d047e418410040b9a0ae02e20fdc07d00ae43b4015825d11d617ac4a5885d03f6018c030859323de026c1e740b9805605ec030800f002a00ec03380b9120a0f94027c04f1a9e11446a6425da06a015a0fdc057005640d448e407d80ae0e8c015806300c201940338f330d4a24f4416852711fd015e1d186f10056018c0308011002a0194033807d1e66257442b8057105623844888927094613e426b81fb01361fba0fdc3a3122200ac032806300c2019c7998037006a00ec0fd8cdb022222b4057c0310dd901f60bd807d113205ec015889d112619dc02b882b111222344478ecf093a135c3568d330b2a225a03ec02b00fa41044be407d82f61c4403e8291015e21ba129c6e70b9102be03e82910bee02bc38080310ca600ac1298ecf0d25094e01b8d9a815f02bc40185010aa60e8c375802b001e005403280670bee446421482010b2616dc7b2860f11d62474482894b0bce17ac41c860d082e1b9c11e8730840300ac3198611110102be28083a300ca019c100407d87460194033807d0a0202bc100c5f70232184431981f39eca16da08cc02b11d60f0c48e40af807638ca03ec063007601942fb80570e0200c418f8e311c520c1c45183c31149015e2808918805702bc15f8057040200ac34c807d116e0f6419e83db101d01f615f80af00561a642b888410f52080414883a300fa22b41ec833d22b2215a03ec201015e018c030806500ce01f419e835907b2212203ec2bf06f6182c057802b0d3215c441f878108b6154c2f68e8500fa08fc148827310821ea43bc86b9040205ec38883a104c609840618037007200ec0328067023238cc2d4842d1c76027c2bf873a823306246c2402b84020afc057837b047e015c1298571107e20ec42087790f261ea415b83a30056257445983d906ce0cf442c88cd20660d42015c057057e08041bd80af047e182c14882530ae220fc3c08273056e09dc22d88410f5205ec3888037006a00ac01c803b07320cf47068d851c6633ec640880f0742087c12e80c100ee04f40c48e85085a027c39b87470ed2139408c83c103e5094e100805704a60ade434897884a71a7c100817b0bee094c82388431161094e2fb83a30dd6080415f837b015e08fc305817b001e004c4ae896b116617b42ae860f07b20d9c19e88cd04a644ec3cb4201815e05ec38882bf05220dec11f860b00ae1b9401c83530b7e0b3c34f82010dd60e8c2fb836112ba25ac2f6834f03de157430782b7119a382470584150656179a1b0c5f7074605ec3888039208e38340f7895a840325e44b6876d0df6408410087750da21dfa167c2bf015e16fc1a9817b0e220a441bd8057101e15c441f88410ef21ea481083a1059e1db44bc42cf87460d8442b40af815e015c15f84a510fa0f642fb817b0fde219443d86770d321c4416744a5815e015c43e83998bee0d963448702815f015c057887c86c300dc0e183990b0e0ae46c240af815e21942fb83a3067a0afc0bd871106f60d8443d904710f23bbc41d87930fee219c422836522321614292886c86cb21140318061006e00d443a81d5039232bc7c64361857e05ec38880570fde02bc43286850bee1a64167c3070ae220f43dd82ce815f17dc19e82bf0c16015c0bd83670e221fbc4818867048e1c3440e82a5108602bc43d83030d3219dc167c6c30ab2164c5ea8878857f05ec294889281df04447e84057857e17bc077817b007200ec02b84a5059e17842fa857b1026229448a888d10de15f42c9891306c23a5434c860b13323d7a167c057057e05ec167888510c622540f7817b10c62214378803500721b1c42342cf81de21bc02b80ef1222018c030806500ce0d9411f860b057e1b94031806100ca019c41b82cf1062237c2bc809b085a3a244244579906e20c43bc82bf047e17bc077826503de229202bc2bf0856015c2f486f10801015e02b8011001e00542bc45e981de05ec44682a7015e0c0c018803700723a9419e82bf0bd221dc42b880f013618f441145e986f60a9c0578303006200dc01c8ea5067a03bc3ff829110dd129634088a4857f0afc077886e857f03bc15f803111b217f4488867d02f622341ad829106f623743ff88c306060a9c05742bf8be203bc0bd888d114a182c340836106f639147af8829057e1a8473b885512150afe0bd88a51d2a20a473b8915137e223210dc5f5102503be10d80ef1086))))) (q (q (q (ReplayFast.packedGroup 6 0x50e09d8142887710ec85246a581d604a20a1c13f0266368a09ac1350286357a062c745018919a62fc91e88b0b388410b8e2a88df0aa4237400b9fb226841a08984800b19a4253800500161612350ce6b1a1610bc732468b88ae11446a9400187ea0002247c68b091d1a1e3438fb48d3b00c42ae86b520010f8635383e08d27152c2a3867d82aa0394097467781e63f0a262c0450989199e00e80b48ae715cc6fc451583de36443708f8e824f049c64b81990342348a286c50d0a221454516450d9472143451746519b9e37442178ce68c87036403a45cb8b962da45bb85231711186620f861908d503de07b89f107a1185e3418687155d17f62948531138d165e2908525138902e605c85971d11159612d85650b5117a65088161130d094e1a6825280af2a7451580571595172e28e85170a262dca29cc5390a6e39a22e4c51d10fd094e12185f304a50c5e04d8fb285070a0c22e85e682f7044418b417982f205ec82645a9a08216a452045c786f615c442087a92095170633a89ca8b7b00c418a86d68b7312142a745a98a5228ca2d1c6891d0d03d63288faa815702ac018806f046603d412e459183ca0c0c139428d893a10641e18f8f050e1fec29a87c308610a1e1e18ef11f1d083e30d824b0706083c7dc82ad050e021c1464583853e160a2c3c5a31be90b1616281f68b0b42f4217873c8aff156c345867089470a941394403846209ca1f0c6890b4e2ff482b919919261b542078159006d0d460b18350845f08a48c7420d8dd6183c2fb85e6825b1ad430c91991dda0f847d0820d025a199c20184271ed211c4044879c825b3e84776822f041a0f8435a86192332128c26386b3025a05341d384c508e115f6412846a8af71b9c3e645798b5618c22bbc6a909ce36ea2b7c34506ee3b6441d87930e3a1bdc32188188ab33e541b444fd8cc605aa231c5ab08c5135e1608c9d04c908b633f849d230e1f4c3e0802d006617bc7db400f801e08b2262c00f0b9512c600784fc894b003c26244a3801e15ba24bc00f15c5123e007857688df003c8de445b801e123a225c00f14a510b6007872e8853003c7974417801e3d72201c00f1c49094600782508803003c70e43b5801e0ed21f7c00f19910f6e0078a8c87b3003c60e43cf801e25da1e0c00f0fe10e9e0078ef48053003c0144075801e01d21d1c4e70a8d0e16007840f1e410d8e6a381b9034e369a0f1c36303c50d86341859086971a0c534432b8cfe3aca18bc68508950bee2de85c685f3199c03242dd868e1c9216dc6791f0d0b663418a3e85af17ac8f742cf8bd628a2003c347000d0afe2f5903c856f036c86742b387de2342156c3830b710a4e1568292855700c47c0427780623dda139c03105ad098e01882dc84bb00c416c424582a2054c36e423d8dce1c8a10ec08d02e5086e2fc91c6802300c440d40078d0a3a8a001c3432365000621780030e6e027c00080070021082e1d790c8840308046fb81bf1a5908060d581a91a9504661ae811883f70d9c27b41f39b7206b46ac41d58336346a0e9c1991b7105060a181410d8905ee8ec8483083e184c2af855d1006431c1dc846b203a3ad20bcc00f23b22f1c11c84830c26107c67b846721ea03642038ebd0cae19ac32f82c909da35ac265416b80620b6a05bc45d017602dc24b80890c2a43e2097c00f217104661ab835b1309034601680cd0e5103161fa803301a2050439340c1805a030438d40ad862e395a047c00f0cc21b54875823b1edd01f617b8f9705f5019e34c869f172501960a980c480c70c5401882a91bf20b6a030c0e521c9015e5b081ef0d0a17b414f8243068e015c7cf8f490fe61ff4753877d065209940c189da80af0d1c1218b6103de17b42c98057069e29b4030878d0ef2098414785f70c2a18ca030c29f16c21a1436782bd206e2d9202bcb610bda2d9c190891f08060d1c121829f03de1a142f68831105e20a446f87790f163a9c744826112fe09941a582c106520fe41118183027a23d201dcd8d0312340201cc00f00ea3cbc11c86d6806f003c073808f1e5e1b5a01ac5f50b564422015c00f008e3aba00ac21d08ae09b405887410ee2434a009c67f1e6a449a008c033085e0fd47a7400f8026004400784008027004c0088031006e00e4752802b133a22042f8885d02f6227419e801511d645443bc88310df1005600a803500763ad200ac02b133a0aaa009c00f0026239c43e885b013605ec44d8291002a018c030803503960714677401582f61c42009c00f0056260400880310bfa17e4009806700ca07cc007802b130217e40bd86110e2218ca009c00f01590046008802b11761ac4008802b1d9e22ea008c02b00ae0e9c02b817b00ca018c18f807d002222641ab801312ba20dc4148ea7213a2674466401382f622643408013007200ec03285f5043615f410886530cb60be41b8838504162332008c06500ce00442b181f300220c1c01c803b1121004601c803b00221c54008830706ae00544a7817b112a018c03081d306f2071c6f3839f0f421e4c84e83851191005618383570d021b8c3088037007220ac4cf8e131916361c49388e105661a74741882f0f76205c2588e8080230c1c0328067105607cc01b8d87007639040318011002a019c10d84f907ce391c253812f1b56242a03ec06500c6015c18f800f02f6) (q (ReplayFast.packedGroup 6 0x3c0a32ec5f70cb91b4609a81431ae11a3610c82231c3d19a611982f68c3308cc0fb45398cd214e430c46698a72380a2d7c5af0b5a01d20f0c1e12241113622e862d0c4e43ca212c425089a441a212c61308da441c2d384248c67119c88684688c3b1aac25243e38d561e8436c42b7856e00841f146198a6a38020d9cdc11a5a06cc6fb444d880e11a20d0c1a10c3a474a222c4450899160e702818d1a1514ae702818b1b35146e32990e08a1703847fc407d8d5601f2252c0312001125e374858286370c7418d44918e021ca2245c491091601d2241ce050a6e39b2052c613090618645e34085a03a0294887808508d911c63688d2a87970dec6608570870f17542e688830c6102de06d80b68347056478841a1870e068c0d08d48870f36c40d38d1a865f184c23843198826103c31c40ff8bf2210a01cc03900b203fc6b7823c80730c6407f852b063213ac07f8c3d0baa17742e6865709da1aa4282803910450c6607f866b0d520f7c18c8ccb01fd0c6628580ff09d630f427686a90bba173432b83190073419401c43198baa1734319863709223e2a11ec047008a318c1e540ff81fe13b435484eb063208f4344905f0a3607543ce423d86320cbc07f828f0d5212945a7890f158e289c7488b5f0e26125c1c38e7b06e22d6c5338b190aa608fc11e44a586324454197833d09a612943348b87146219fc2f888f3170635fc2988b268cd3134c197852909491866879846a894b0cf45c48ba50a4e28f424e867f166e3cac41787b309520ee42f08b9f07862c2c2838668881707540cc432f863212943dc850501fe1aa434485f706ce1bbc30c9105003e318c19787bd076a444440d808d088e189420546198632129434486a901fe417c27684eb03aa066428dc4bd20a1129607f905f038e1a3218cc0ff06da1ee418c84ed0d5213ac34481d502ea0da430c8198864f10641934297852e0a6403a40ffa06a03fa144c5d10bb218da07fc4ed09d603fc42384eb09da03fc14487b90a0a2f1c28e8a3a851313ac27680ff051214745c3837d094a20a473b85311dde2c9c6bf8b82894b0cf47ce428989d613b429480ff85120cf425284d3104e2e745c481c71f3a20cc390853d0a3611cc5988613178e436428180ff1611209e269849d0a262e9433f8527166e2f1c41348478a3a3a42252c5f7109e12942898959108d12964a684a51661214e30a838a81ff17845c883c301fe37f42c98d6f01ae441a427c44f0a3628ea426c1c913a1208e2fb8822908f2cdc252c613094a18ca21ac4350c6d211657583c31651129649984a49087405431b4827961617bc37a882f0f6612a41dc83c30bc22e7a18dc31b00e9208e8eb86370922129240ec16b06dd204e4098d868843108422441d5808a0752210c42122ed206e35484ed006d20660da8d28902f35ec135826f1a6906e60de81bf1a3906be6c98d05030637520d6c1ad037206bc0d98d1c837334940dc8da0835b352c6d981ad1ba9204e0c48cfc901f107c70847bd82ee44a23cec7bd0f39203607c8fc28e87400c3a187ff8e9618323fcc7f91392149c4f247f98a26146c4e347f78fe227cc29489e48fe3144c3f7c51d13dd0006066800087c317dc1f0424d86f60932352c133202d183609986a482771b4c8594135827604d2106c55d041902a630980a8858b08cc16242f98cc20be201bc40f006d08f6306823c8fab313c0cf8c348fa73564702819b1bb91f360d48d228de70cbc0ba41d1947614740e840cf86f2033a30cc6a9097a1bca2cbc37523e914ae32b8a7c8a4b17742ea846c865f1bbc197451f8a3e165c4e3852b13b9147e4f189ef0a3e2732290cb7f0c3214942908b208c332cb42958b6e8afb157c2ae85dd0baa47f2226c619083e40342be844c8e831d046e081b11b4d1d060cf874082ff3814685817f1bb91ef60d481a51a391a2e7fa819888ef1a2c23b47a18cb60bf2069cd59037636e2063c0c701a634da3cecda7037634b23cdcd37037e38ba3c1c1570dda072a065c0cb019a38d201dc03b1be5004e20c80128eff06340c58ce08edb1c0c2844741834a368239ecddd1b36060c685473ba29e37ca398c15909e91cbe7008d0903123662394d163130e0d6c4db472582fa062c6e647238cae19b4335840087970f2c3de47158306061468047059fb20d6450343958d121c120f9c1f31bb909fe13f882687270e4c70d8de5072a38aa372c0df00711b863708dc11b4e06bc6fb46e18dc237540d18da08dc306747a944fb80be016c27d44b795e6149c5734199896e066469281a11b4106660cd81991a39075606c803883a738140e98ddc824f1b9409381d5192d1b1e3708e04874f007c6318173074e1b1a30ecda5037234aa213d01d0c3a11b4676842701491c4648b86fa8e030d0c1ae835914291b463688d128df717342ee84428df304644c9835313591bde152825c8ddb01b403484f88dcb049c6cf440b88160ebc86a46e199d2359c0bf8cdc8c8708e432140a3a1b6028a157c6e1055e35ca370ccff031a062c66e42af855e33c2368c18919a51b3e152816a8d8f021c236445988da1096234842507cd030622c8e428163030456f80b086c70d8c6a58df7034236ca362cc85190619c2321c0450c851ace30f900b1f8d1ac668781b51ac516f635585bc8d5b08c411b816a87270a3c70d83970725) (ReplayFast.packedGroup 6 0x14cc00285d50b9a02cc882863681671ae42998c4d100602cc663403d808600f45f140818cbe1994024822b05d61c8a01bcc01211d00164018cc707ee002435c8803198e32fc603800517a5007640183b904b2202c4c44009806e007408f800901c2002408f8081003a1dac84c80d48013007408f81530102103c004803909e9047e040811f031e06148808c991892062c601412f8c5e1b5a08fc01d001200e42ea8ef70b95038684c81868103038408f85bd0101038600e80090cbe19ac2ae855f01c200e4275818f030a051426883e5203a1492070c01d0012175477b80e10035047e00e80090da6104c08f815309ea007400485cd102600e442c850701a9047e00e85d51dee006c004811f031e00e4070411f803a175477b801b0826002432f866b0cae03841ef84ed0dca2042070c57d0b9102067e7801d806e197c32b86d9003a020418a8e9a81030ecc00e80810256061a040c01d010204ac06ac8d71891020600e81510cbe195c36a80e101aa0202070c43d01c2420409740d58b9a195c36882c70e05020632f86570daa00740a885cd0882204406f8f8a803b007401bc009039d007600488030cbe19ac00e80370e4a330c0a284cb1806312460c84a70a6e12d45a24037806e197c2ea86571dee1b5436c88a7047602046ad90e9090e00aa040c0090b9500de01b800910060ee42ee85cd088e141201bc01d0012197c335855d0abe1dac0a284cb006e431c70b40378cd6197c0a284cb179e200c1dc85d50bba41dc23384b31fea2c7c40f81a517ad007640183b90cbe195c69787130ed6407436a852503b60072004c0370102426433180090a820352004c6570cbe00dc04090990cc613bc2788009030e04ac205858a8103020401b865f0cae1b5436c823b02a2110422540d5983206c461740818102153a01bcccb0baa173401b853f0c6200dc2a086d302fa162a051c803077217742e684470a1100de01b85430103195c32f84ff0db100de2a7865f0b9a195c36a86d9114e18bc11d8c8f092a43a41bf802b0966197c32b86d50ac2156c15186d9047a0c6c0288c6114462d1c0f78a98803b071483b400990060ee400484f10102047c00e8135006e03742a280a2806f04d400484f10102195c32f909908823f3c27780d50e22038401b831b1169035633180d5033104d600480812132198c27385410a7e15f43454081810204d43468712826b020400484e710060ee406e85450df6028c06a801d17ce44b425c4081801213bc278865f0baa173432b808118c61b943c240818012175429f85cd0c62002432b80811e4a15040c286d30d7d020600485d50b9a450c3c240098822002422085748013104404088030772206c00480dd1ec6123405140098822206c33581450012197c26585330d72200c01981350a92038428582d109123b342598c631986468c109845b07de056a40dc65f0cae206c06e8ebf0db1206e20891010a9d1afe336855b0ac20a8c40e44118cbe195c36c86bf0a9e1044070843d10361422380cf9512bd06163808bef183e06145f8481ba1da029a208c65f0baa195c36a85510db2104411d862f01c21f948408dfb0e25061e613881b1776061c60f48598cbe195c84c90830db113fe0aa85d50b9a44ac31b434d869a13fa220c01900b6047a164c0df0882029a0c4c05f00ba0b220becc4d180e05f40c48c33220a2f4a2f3c2a51d8a179c17b48578c221e1a42ad0450f0d1ad61b38174832318940c845e78d6a463c0b544358bf210d42f3456d8bea17e42b68a130c711a3640183b91fda44c437d45858d1a16120d9c2e7033106760d981a7033a34920c7d07f177630fc0c78bf08e4b254c624463b85ee41a4108462ba0de476a046c6250c5602320c0c63b0e4a06046bb47878c721e1c31b48258c6e18e411ac60f0b6d07f611a8df503f9029675a841f104a0292427c6b705f9210e54e8b61145629b47478af48d8f2a945aa86c7146d209e1968368902f1aa42738f9a90271aa4344836500721b623bfc77f220a204c6f5477f9af237aa360d1010d811c9639281851b811b0601d877f19e6063c6bb4181830235a209bc1370d8109c640b8e2f1c3e09c469b47338ba61cca40ac613078a18da368c125024601a48654653867e16da25fced7079904e640a8dee826b04d409c44178992012c20b44bb8ca619642654143897e12ea09cc1430da204e46ae48239cf23b62096c55d0259046608c8a0c9037309c61f42df87f60b7a40ac5370a6a37b2382c3430e09110606f8f7108810f2e1838699079519361bd864d1cf22fe21f0c60f07c115e62fa85788f431e8451c47bd82fa344a363cb8d0e3e2c1231fc4850bee184c88c8efb0c61181e363832d1ae915562f98555047e181c31f40858c26407467b80848f43026c58444298aaa181c2bd432389de10a20cac3230329112624685f9089119361bd8f0a8c970d5455a4645819a44e227fc24322ae1dd43f08ea71029094e20c8253069a13fa08ed1db023a05fa31fd03f22a113fe31f84fe8b8b342c72e818f1b350eb6173839281ef0eb407b44ff8c96191432685c509fd186628287b8806b16ac01a86190db91ba672d84b51b5d171637485c48e53092c14d471391de3122380cbef187d18ee6c68df302fa3732295c52b1cb902c601e80b08bb30aa431d45d18ba21764318428b8516))) (q (q (ReplayFast.packedGroup 6 0x283a0f2c1e523850606360818084ff3d343ce408f8a62023a13cc3ef0db909de06d8f1884cf149c4e6400180020b220c8c00103210236000808c84b3000421a40a58002029212bc0012381050e000814284a7000432e423d8002113211dc0010c3908ae00084a4843b000420d421580021bca103c001216907f600091b483cf000414140ab800202aa0edc00115a102de00080b683ab000417c4065800201920e6c0010541067600090f2831f000477f4189800209da0c3c00104f10616000828082fb0004170416b800237fa0b3c00120c1056e00084c281f7000407d415180023a62057c001015d052e0008ea08117000404540a1800202820a2c001043904d60008670825f153c24685088257316c3318740824b2d444608b52824317e482b411fa2f62b2a081c28f038a0d741be8feb074103867dc84ce81b3174c2ed863081ab058c12940a38246049401280d4809f013c05140d580e20f22062c529137902fe2fa863481671a6c185859d0d85028e5c085231739023e2978b1c810301444f1852313dd0146294852f13b9013e294911a809b000436582cc803b007402688191b7901360cf81a91a41012e00082ec807b000482840378786013a002c3f5000900ae0fe81f6803b0dc40ce400b8e0a002a00dc6830519003e32c808e80131a0c1434005885e033485e8b2308fd0006665800100b6002402c81cd000a0002004c0010012006a002c801000a06240258049008e1574007401b800a06240258049008e197c335855b0aba0f7c27d84b3125e2494494892b0b2a314c1034009800a00040c4804b0092011c32f866b0aba0f7c004853f001f12cc0b34009800219ac32f83df00b6017c00284f90a9d000601b800900022fcc00e801b005600240008005056a1dac007803c803b00dc004800117e6001401b8009003a006c0158001000a00f66ab804d02c9006e0158037000200142ea85dd0c5e095c20384670cbe19ac26385d50e1e172400d402b80120004002865f0cd613cc84484050cc61342004c02b001205f4000803c809b313429b8cc6807b001466880be806f0024015c001039d003e165812e8003000400780e70056124c7de8464805700042e6865700561c0c01b800e8057003c000862f0b9a0c1429f90e90baa197c38780050056355c290402b8002150c29f800f0c5e1734182837f0baa267c8a190e90926039c11b8075005612cc01e83130cbe19b4413830104561e7201ecd2f00a2273a01bc62f0baa267c284400f8002150c004c00506d5000600080050baa173400481e70c6100262ea85cd0f09000600088112256001403883868003013400087df0011000602685cd0cae1c0c28080a3000220443b7817d0d6a003c40385d50b9a00f4318400181aa34bc2e686570e0620443b780370cda02cc1b4816b0102200c1dc8259000102ce69788110ede00142ef866d0aba15847e0833b01661fd45ee91b90189035632b88110cbe19ac33686650802173432b870301aa02cc1b440d58456197c33686ad1fae0c02059c0d90bbe19b419d85190c7e09fa051c50122862042026c0a30a9e03743e28ac9009a4414408404d8cd6197c26585d50e1e006c336855d0abe040c026852507d612cc29888030772096458a403d800a41aa000c803197e2f4c0598000803b08dc7f340098cc623e44084005801200740024009807a200402580470012035201ec005023e00762cd801d01c200f208fce17000a007432f86570cfa1b6201ec1cf0009007632f86570db213fc002400f9006156c4d589a50786268a002c005007a1d82002c5df007a19b4002800f21320ce416585cd0cae1c0c369800910060ee42ad8c9f02420072007c315007a1734002811f046e05640048803077217747f7800f026a419437d840f0256212209ac11f1fde00f400286d3228604be401855b193e333c5e9856518c104ae64f8c0705763182007c12b023e00140ac8fef007a173411b86d310060ee42ee9065026a111c207800f098a0a6c395812e826b173400286d30baa10f4318412f8b9a195c38188030772156c64f8c0718c2048454582bb155904ae01e85cd0cae1db208fc03d189a195c32f866b0cda327c1cb86c4807b332c00280390cbe195c01e81530256047c002865f0baa14fc387857d028900e62738038823f13d420986d6807b197c32b811f007a04bc09a403d807a197c32b811f0dad00f60028413029600f409a8803077217742e69105088e1414002865f0baa17742ae855f0cae139c278870f216e07541978144829717542e6876f0c6d00f6004811f000a04d42ae855f029600e485b803d018b200c6268cbf18c2301c6198c8d043e0314133414b826a0014209865f0cae13c40ea8c4d03522faa0a2c0090a3d04d62c5811f800a047c29f8039081e1cc208fc0050da60ad2070c5d50012197c273870f0afa147a01ec03d0456232a002c005076500764fc83451369001684a8ccb0b9a001400e8364800b0014283401d81c21dac004865f0ac2195c16286d50c5e0072070cbcf000a002440183b904b2274a002c3b3000a0024401865f0ab6173432b86d501c218bc0a58c8f091a356c1bf84b3137627841e189ce81c3002432f85cd0cae1b54453862f0476323c24a844b06fe00ac40080d589662142002c65f0cae001436c40b398c2085463740058e02) (ReplayFast.packedGroup 6 0x67c0d58d371b8e38bc07c82e7010e070c75d8392814b06ec69b40a1896a235202fc05f1a7a114469f405f88ae030202ec5f7031d016630a844b052e18da01bc035006e016481a85231541016681a805880b7049c196913e80b300dc01a8001007a00dc1ab822d006a14cc35c86fd032e118c291893705aa2dea01ec523058900de81a867f0dc600d400083e916e6126c5848aa70bde0d5c37a8831105e237c3d98037172e1a8c14e82cb17220f0c2568f8e806f2c242f7894d154e183c353848f17220f0c76f89ee806b139c01a86dd00b6055401b912b0c7100de27386a9006a1f6c32c84cd042900d601a8001105600dc58485a71606180c34f8af3137a00f402e8b06807b00d4000882b006e2c242d9803d09ce1ee440b80a3078244642988aea806f14a4000882b006a0164273850900be00da02cc001105600d42d9803d09ce1ee440b80a30782446401bc52715dd00d600085770b660f4401e85b50b4e20ac27383e9006e028434485f70f72205c0518155078241d48508733223218dc02c86df0c0218547ca866f05ce029420c86e7015a00d442189da815b05d4067865102c20ad201ac33b050200d2052c529006d0286000850909ce017c2d985b50b4e0e8c2a5842d0dbd017e242854680bb0df407a40378b6616d42738001006e1a2425d82f5085a1e4201bc0010aee16cc1e8803d0b6a169c41586a909ce0fa436c869300b2128424f805b0cfa0f64808800f0a12035c88c86df07ca0b9c7ca80370bfa2b3c2988a93108a0df46c7403797222cc401b8b5880b7139c17a40598d52139c09a82e3099500f627382e0800340d4000848d024217e41f4803d0a9e139c052808e807b40d401e86ab00ba16cc2da83e900b215040bc805b00ea003c0a484cb011d016e35583e900b215040bc9035000201742d5848d0242038c07f8ec90416131c0474059800201742d985ab091a17e4210403d807a012602d8059039500f623a86ab007a017c2738ecf011d00f6246805d0da6153a000c001091a153c01e80490032011402380010d56017427390c505fa0aa48bc8198807b0174876848d000216d4050854f09ce01a406f87e50c221854090803c81430f6c2a7400180ba16cc2da848d0242037405080010fca2f1c30880ad07b6003c03a83ef02920f8c2d085890fda023a056c0172181028606e83e901410006355805d0b6616d4000809387b2016c895400180ba189424683e90d9a00042a3405f808e01241f1405d891a427c2e882ff0892017424685d105fe1124876909f061616f41b786ab01be17e431886150bb6024c02f865b0536437c8f190850159017e36a83230dad017602d805d00be1952185d09f091a174417f84490aa213c4277830b00ba1952185d09f091a0bfc2a884ef0ba211242fc844301be0f6c118910906030f340108eca85ff0c0424682fe86034764246809309ce023a17fd09f0bf218c430a854f0bae3c5217cd1ad15b50bd6051854a817b059405e82cc85db35ac103414182820c341cf42e1808e35f216ac82f0f6620c43e088df093a17bc33f83c31f1e20e416c90f71f6e12a411083fd05a90b46032825c859b3a448208b5e858f0b341638afe859b2bdc805852715d10b161638aff059a1bc430f82c4859b0b1c4ce8afe85971aac2f0857f1b760ebc8af42c981461522041c37901050b1e2948af6858b2bf455b8a5706e6091c4dd832b15e1098641a87a910621de4130859107390aee7928501091a1f94347821b228218e430790c9081a00842db806b1d7107362fb86eb1e4a14043f2868f039a086a15ad1ad13710a4e35881a9033e343213cd041014614fc0318279056909fe8d689b902c22b6a13cc6ed0102023c13c829304fd09e6376862105fe3c0417a8153057605d477082788577407462d42b58de21422149c6ed071e44b43338468851b184c2364279901e3d3478c820f04f109fe13f8740850737dc0d28db284f342dc3194215892a124c13c407d8c261162031c0a3206a139c1f486f10a1205e4047403d87d21aac0b586390e6648042da86cd0da6081c03e838b0552018c01e8fb106de0ce2031c2a90d5600c418a8063040e0bf20fecfb10429023e296808f032f14a4296412f8bea16bc31840298052105c07882928147410409780a3032e0a0c0fe89ee850704bc05181970a020a0c294828c85470cf4404800a851b0a344e042838a5226e20cbc50123ba065c141815f02ea2b5a141c5f7157228441be81c5013633cc6fb88531545065e56d91ad161228e4091c1c50245028e0978197014607f62dc85fc814704bc0cb850103fa0a0c051853114d6153a051c19720aa17dc15181110a62153c2428a1f01361c7c594868f01450a8e82a85310a9e12145494283825e14a40cb41fd8a5214c42a78485162d065e280819703fa27ba039cee1003e01ca0fec5270a9e12144e64035932a26bc4f7815d003e452c01a87e713f6237c1024197a0aa17dc37581c505462c245ac8aa714721e841418111032e1d6c3bc915114f618547dc81fd20de335a151c2a30502149c2a7848515dd0a060b081c522961fac3af8e7305010a8e293854f090a2c6a150c9b9138227bc146c9db050f1d4c4ca412386ea0eda051c501221e028c011801f02460a1a051d06700e6028c770828799ae067c66a428386aa0d645044281866e)) (q (ReplayFast.packedGroup 6 0xbbc3438079021201ec4ab800d0fba148c39f407b803220e43fd87d105b21fcc3f0914b0786127434387c304aa10642f5856300f645842fb86eb02ba06d4056827f0c2603dc7dc82571aa101ee0e08648801b033401687b10e7211f404e845508a220141d48241001900665488a9d003220e43f987e103b100665488019153a01ec3f381d9a29605844d7407b8b26158c54e86170bd60f0c20c88b9117a237c3e08f8f08623edc11080cd07fa07c403d82fb03b21d9c3b487270e6e0bbc04e91690f9d07c654e83c30bd61f047db84190862033423988df1f1e14cc2b18617117222f42a9857b0c02115423e845303e21f1c55a873506c20bbc3e787b30fc220bc89386f504b6422a177c49d07860b6409f84a883e317dc31841d983b20bec0f84019953a0bbc5488aab0a1e2a5c24e85630c2e006412a84730b260d2c55a85f70c2618c2177ca91153a2aac2b186170786106426984d909aa04d455086a90a6a0d2c3968ab50b263eba05cc243053e0f0c102851501721fcc1c6869485cb1274121829f223a0ca2166c9a9131a16fc4f541e5a0aa06060c081e484bf144c29182cd006a2d320f2c99d13b604940b081c5153a0d542fb86eb0a26149c1668b1b2232184c242830502f228ac147859309ba07ec739809b0eb6237c3bc8f9f04be07945b042e39be244aa090c3f50241028629480a085c33f3c83980a285bf132c337884e817f16ac05f42d594a20b542918a4e85ab0b5452a8a510d5e20b42938a4c85ab14a452842cb8c0e0b160df8470856b149c55342978a3a03d2149c52f058d09863418eeb0951093617284a2845308a433441df8552054417e81df019508ae35b822a848f052470c421d838a057c8ea837505dd07ee0fd900b096d07ee57a81818a5204960928b55049a07ea092c9d1144a060430f8125158a29941488e7c83032d6451281810d32049419e8ac506ee27440e2864d14ca091c41d87931d3d060610e8b5703021c1a10ec125158a0d1472e818183022d5410e8b5904c20b5403185411f2a0a4c54d4261843a211c5ac421d830240d45aa41818302299415a818114ca04945628377048e20ec38e85c1043a2d5a123c6991db23bbc3048b53162e3bf453c421d93a220ec3c98125158a17dc3818031230a2a6a0c0c125158a0604166824d16b20874123424d90560b12123c125158a0dcc123860b0d3215bc3868b570eea14044e88af322a2289210ec34313a106060c08a9b006214cc5ae850683030494562884d200d04964e88181043a0e6412682a7043a04945328b5706ba2894148823f0be226745ac837b086e098431e86f4830304945328b5503022d6434c829716ae10dc512429796aa06045ac8699024a29942b888410f5220fc3bc837b049a00c410e8a251cea4544166870915e5060612682a7006208741658b430d5e060488f424d843a093480f8b58849b071454d8355043a049453283cb16aa093434f8b53052e0b561cc8b56849b04945328a9b06aa07143268a24843b0494532833d133a2d644e8824d043a2a6c5aa8699060e171a126c99d16b20494532836716ae28940e2824c843b26740fdcb590a3a0b3401a8a78824b0ad44e881c506fa083c5a9869f0c063ee400f812516ae07ec02e8a9b019608745aa88230f2904961078fb9003e13dc19e86ef024a29c42fa86b7031e032c149822b15350b2e25782c594e241045ac42b58c3e2d6214ec3210702057c0ba8dd485270d5c3408a7105262d4451285f111e62d4c2988fdf162d0a5e512835b05262d442d28a65049a07144e842938ac60494298852f162e04b45a140598bb6174c06d808a802f005c02c4029802e00a2097c017025d099e00b867c84a3005c245400f802e003a116c0170709085600b84b08417005c23741ff802e112a0cbc0172141060600b82508197005c1da4075802e0fba024c017079d011e00b8074808b060429540178092005a00cc5eb032d005e00c8017008a011c06541a99bee067c6ea4197893a10647aa4135954a14a4559852720162a52090c42f0c8903fe1be8375157503d607a89df0a46279207ac7f71cf61fe2078c1990cc60a4a009c5ef0025032e0b98198818f0fec80740ad8bfa099c4f74033815a00cc6f240c18a262a9a019c033039d0296078901081432a7c2978aa6806738e40198e370a820302019c0331b52134c05180c7095e198c0198da91096371c6c280a1014a33ea050c0331b52212c6e38183006636a44258dc701421acc04040c7806636a426980a30a8638d40a480c70b9e212c763880d19f6032c80c8d85027e00bc1fd84d3006636a429982d31a6e115c3cd82e705e2161478382df227238b48f8842b1ecd031e26980a31b8e00cc6d48149036a406469b40a5a03a02860da8d368067030401981b11b8d00ce71c80331c6603fc29985411c6e02942e78d851c6a035c80e906321c633ec310844f01960284215913521b102861fd84b501d604cc802847a80670ee42e7803323e2150471c40338b9e361409980ff1c6a03d429981210066407467d80cb1c7215040508e36806703fc71a85cf1b0a04cc09080f507ea00cc01f8533018e11ec89c87c90f8e084c3a387ab0d4a0f1c15881ed03fe3832090c44f21c6115c69b40f5885610bc07a40ff8a8638e207acf6319f503066f280ad815a06946d440ad8352) (ReplayFast.packedGroup 6 0x1adc16f40a18e16028200cc2ad003102de15184908163181c15740598bc6016202ac53f00a9029620f8444813f02fc42a4057a03a015c0bf40778e96031a02bc3d50e79014e0af85e8808b01ac2cc403b807601140528df2808b011403b916a808b407401d8d01019a396404f81ce807700ec03b873b2012011201dc0450a6602c472d8ca10a6a396401d83ed07e6044c05b403b8162396c02285351cb2036c72e85371be601dc37485331b5e030c6c68133005e00fc650803b23da102421c8ffb00a602dc85f83a50e36113c3398e54807702c472d80450a6a396472e85371be601dc3748daf00ae113c22f8e5500760f5c15983a51ca610e450981b10bea03446e6403b816201dc3748e5b1b5e030c6c680eb026600bc01f87b70f6a1d143eb8115022e138401d8e3f06121c6a02bc0771b5e438c06440538812084c06f8155008d011605880770dd2011201dc05300750116022805700ee014c01d873a80a701dc35d916a808b015c02280771b5e030c6c680eb005e38fc09b80b11cb601dc6d780c31b1a04cc06f91ed09be1ffc3eb40458162396c03b8daf01863634075813300a60fec1fb83ff017239647298e5f008a099c71f81290ea21d343c7874501c2254435284db061d0386852843b0872171202bc0b101c2042403b84c900ad03860588e5b018604240858e5d23da01dc6d790bf085610e421f8e591a020fec07081b11b9a043c39b87c921ae11ec6a2844f21c5043e03b8daf01861d3c6c640e181620382085c0771b5e030c3a18d8c821302c403b86e881630424058403b8186407401d40ed838a071c07a40d180ee36bc65090e320c611840f381bd1c9d030e03b8daf018603260d88dcc8187173c058c0771b5e06946f940a58192030c680407780ee37cc50581ab033e393c6e688fd075901de052811f1cb201dc6a28457016101de03b8d8d203a05b438a8dcc8163042472d8d8d027e047c72c83fb0292072c89580d701ba00cc6a28d0101da393c13780b10446085c0688e3e81db00cc17382f11c46161413680b080ef01dc6e680ed1a02407408740ed8212042c2578e5b023e39641fd85351b1a01dc6e680ed0fb247b40668171217610ac85f8e5508a205bc3e4847c82e31cdc0b7c1091cb6047c72c83fb021612bc29a8d8d027e2cd427180771b9a1d1c8c481b71c9e0b9c1838e3e80ef042408f8e5b1b1a04fc0178e5907f614d408584af029203e47638fc31a0203340b682d31a8a01dc0df87371c9e2cd427282e709be037c8f6416da0c613dc0b84077823e396406681091cb604fc01783fb0a6a042c25782d31a8a01dc0df90d7217a393c2158e5305ce037c7838f6715d9047e04f82468227117c72a410b90963734085810f836a3512085c2e91b1a212c6e686b30102407438a4109839e150472e41079fee0cca07bc1492031037e71f821f01be3852070ce5d014603d2061c0c3203a351206fce3f0432089c71185731cbd03461758e2281730fcc1fb8e550756394a04fc5431cb9027613e9102801b00345b040998e16165a010d1430bfe3b2c211802101be3dc40b38191097e110a04ac9fb003627ba02bc057138a025480589e2812b14a44ee407f86ee090c1a087e280af149c4ee40558a86028a00dc01b000e158c7bc80ac8037001c2b1807f0002123400d8501039a086c15d910b0602450200dc563000e01fc7bc848d00aa0dbc00d8d8d001a044402b407f800e158c7bc81d080af149c54b405586ba192a00dcfcf20e6153a00cc61b04960e0c8e5400d8ac6015c54e800703ca2d9c51586910b26149c8ec8b1a801312748d74007801a006434285630aa61b9c03f8057093a002447688e9143a2aec2f681ef053e0d1c121817b00aa02646c8897f04ca089404a801b013e043c39b82c1000e1dc43c6878902da237c75387630ad63e4c1de87190aae09ac04e4099868e0a7c0f7849d0b261a143bb87790f16125c41882bd0d2e0c0c35e8e951622324c589409582f6090c1a3829f03de17b424e868509ca1c6c39b8765012a042404c82650eee1dd43d784971d4e0ca40b7834f013a15ac0ee83bd0e2d02762c08208813305ec00d809e812b090c1a3829f03de17b4342800709ae05bc04f4055893a0ffc1fc826080370d1c03c841d05c900262b1807f00ae003400c801b0a66025438f805510be002202ac225044e0b744dc4009840a1fec3e8868505de17ac20c83c30f8610c424e81ef00120ffc1678099005a01543d6852708f9025603f856300ae0a044ca401b8b26006c51e80950a1e28842868fa112d21a242c986a9073200e436a401b8bd607bc00d8add068e02e204aca2b148e0d2c51e407f803201fc4ed89c1132a07bc10282bf0ffa05743be902101c101fe0068593003201fc1408a2b03ca026c5b38161038a078a03fc68515ea287424e811106be07bc19b87590f661e2c25582c309a60c0c18386dd162101ee101877301a1003600c8685001a07ec2f5807b16ce0d5c37a882f0f76276c0b0819504be191c33d8b6480f700340fd801903ca276c565834902c60a7c2f5891b123e1a1408f81c506ea1fcc3aa90710ace15a40c9810b020e0efc1dd81e903da0254089400d803200344e083370eb6237c7cf8a1c801b127400c86850aa61b9c20c83c30bd60b5c41c825500fe1fcc3fd83fb0a6a1f843e8914b05b2)))) (q (q (ReplayFast.packedGroup 6 0x794088807d0d1e17ec280807305c2071429480c3013614c406340c38186358c7e48cd4818f3ab42d88501143e00ac88c40c3819e03c480e8cd680fb16c406d81e505c214042948a8f160a044418381c51b0e02846bb405d8706093a011c5b11d5a036c02a85010d1e1bac29482cd2086017414485d1053216b40708eab067e008c7dc405f8b6201f402f80c3018e044406d8ead067a16c42808b1117360c5c52240db800216c2063c00116c9030e000813480bf27fc000c5ab0002017a03ec0c30d1e037c35c85b105c2140434785fb03ca283c51c8995060e01cc03e40c38b620b84756833d00aa140434785fb06d20794822807301862ac40668aa715223ee437384190aaa292a061c0730d720c1c0618b0913de3ee40e2811114f63f343bd9150818701cc03e89c113fa17cc7dc9043052208fc1bc84290f4a1f9c8c8839a80fb04440b0914922b63592008c52f0a52004203dc3410d323b6441d87931efa20fc3c0829104ea066c3264041839e03b4702402b86ce1bac0208045226e038c171804921ca17dc02e8eab00f63ee40e791371d560b8c30a85430c62005c7bf8023005501ee76e80c68083450c1b380410a0a04743dc80c280830d9c020914305c201f2020c5f703ca450c1b386eb23b6316c37f80a3003e3dfc1988073040214fc00091c522223b540d584331e36440c0c2872f034633cc6bb8de11bc6010413483f10efe043410c807a81b306f46d340ab837a06ac6d3402d805a026c14a408d854e13f203ac0570f9a36fa038c4bd045501be5708b61161a058c24e90f10fce1fac3bc875f1e3e0e442d4406b8f721a24355800100ea1b62026c065009a01ac1648539017901360268319054e019439983391d8218e414480310dde426412e90c50286276401886ef02fa13dc08584a11e7a3f0c074406b80ca013415386390dde3e5436486d305a10136035806f054e019437780710672176c06c857903c20134139407180d601bc37780f31ffe0914046817280df01ac1538113006201bc84c83390e52082c376406f80ca01bc29d82c9017901be03282c920aa141a035c99d054e098c12e806b066a043c0d9406b854e098c0898065006201ac76082490536176c0f0806d0af24114117820b224a0b242e5406b854e097417388fd0f39019615386ef00de0194313862d047a01c4760833900d60974173879c80d703cc0a2406580de2674032839300d6172a037c0e51d7e018415540438dde117406d818f008501ae24a84930215019682a82a700de01ac03286ef0d6e02ac12881ff1c3202f4281848280e30a9c07381130e5101be018820b00d201c415380310dde3b0419c84f700de045408586b7049a077c11781671ca237e208dc50701850456153807100d2045c037cec105ce051c155406b80d60c74155811b054e09cc03786ef048a18a431185ab03f20514809406b80ca01ac2da86da80d701ac79486a90dde05aa035c1ff206a172a032c0651e520a9c032825d02b2098c119821480cb054c0328215054e053c0358153022a103c0858392822f042c4274115822608b2032c6ab0dde0192089c2370805043e1188fd682170c441898046821314444c640eb86da124401d40e18c2a04ba06fc5f701d5033e00b8fc9004d02860aa80a080bf01d436e402b8292055403780710bb241a428d8652804701a4037829b22220dbc30a85f700460512013c1490362338a00bc0df021203840e580e501ae44dc0228197039e028489582890c721ccc88c820d0bee16dc00b85b11d5a1404085802700563dfc02f81610a5233948be8aee80bf29745968a1f166216fc549402b8d1e17dc399802b00e63b6a015c175019e34ec0da8dc8804f1a3c02f8ec907ca470c013802a821744640858531056a0c1c2938b9a8217042c59f8307152d042e24083070a522a4a084c045226e072c072912b01c2040e7b2885681c3072c07280d7039e028435580df0d121b643a480e081bf0dbc06f40a1a256073c02281cb063e039405040eb86d21c0a070d035072a47cc2a383c50072023a06fc1190075028603a813b0c7100f6149803d1611027e8f3808e812705d47d8815080fb02ec315817e800f001c586407b83ae01ea03ac075006a01f42428ebf01c6035c212407da06a00d40474075859212542498074800300d481a808f0002446400083e10bee14fc27784f1006a01f432183048003000428440118022024c5b840118b96023c24280a10c2602045b9837d008a44dc0088b6b08c6027c0818b6e802302041ae803b0b96023c24280a103861bc441b8833106a1d743d4839f07420c0c1478bc70c720b1c06f836d06de164c7e682a7020a0042050c2790a99024e5b9808f0b9644642fb828f01262dbc34c808101c20cf41aa870300620282070c1c506fa40c42cf85c30c162db410e80e08127446424286130bee18c411c86eb20ae0e6434486ab115e07f4176807d0126094c37040e1959a0ab453740df81be14a42978a2c81bf28e42918a2e81a30a1484b40cd819a26bc29489a8819b26a44158523134d03263548399007236ec3dc8f790a0900860e68cb922160082063c0bb030247ec09240c3890602f205fc06d00d603940718824814f443c8a180a7154618e4036806b046902ee0188a72811700c40be86f6808702ec309808a8083010c0208e268173) (q (ReplayFast.packedGroup 6 0x14c07a802380ae008c0da8074808f017c2948046808704b44f440118e160042010c03b0042437c2e240378dde05e200dc9ef001f003c0318a38801f40245c4805d006e1aa42738f95002e006c89b8069001d00de021812520122e2402e80370d5600c47ca80930a8200f4430873c80bb010c092835d17363efc41787b30f7601b45b98fd12266208416d80ef020a0c0c2c983b9154e1b3c01880450386010c51c80091f4e37d453d805d03f101b6021835d17363efc419875d0076070c51c8009005600c47d38a7b1f72052c0ae801f1ce6032c0ed8b0880c701b40e2804306b600ec004802b00c62e6c33a808314f60e0c6fb8e05189e028c13c807101b1018e02181c500c63812036cb890392014c702403da1ca035c06e80e500da3aa42a081d520e602bc04783b1014a1a8401e804e80f736840dd8d2480e7092c7b9400180021be2037c0010235013e000804e80d7000408c406780021632032c00106d9017e00089ec80b700044c940538002141a023c0011401010e0008b9c808306a40d581b71b8100e60008508805b0004248402b80020dba011cd2b005605d401181a100b6062c0c68d130cee334a011c663004500ae69581271a46198c3de4023901a11c2010c33d0b0619dc295401b802e13a40f5400d9a8606ec6d64009800203aa003c0fb22590006820800d0d72000405e851d0012000401081c9000e09fc7d24007801a008400380c100120004010801b005a0d640e8844f00561bac01882a706ce019409c81430a26008a016c0210a2628e2011c0210012072400d8b31010a02a4011402b8002172a011c0090f4233ca010c0010c0a0036000802102ca0f4c415800c804340d400085cb01920742004c02310560024010898a8047008c0048001021203d2011c995001300240118124801300b401585ff0002008c01c8ef9019a00243fb40398d1217fc381802113ba00e42ac402d80461bac4f58007019a00844ee800101ea00b44ce822b093226cc1a0824301da073c1ba86790002136401585ff1bee0e24821829107421e943d187a70f021ecc3908f85095214f44e383b908e6109c8e7402d80021fbc07a402b8002008c015850513d6001c05d80cc8057000430c40238002144c07a40218002145c07a401b8002073a006c5170a262dba005c14d0045002600480010a0a0102004c2b10b4644541b440078d72000405e904100020ac435c8009039e07241838deb0a263d144af800702490026004851d056200040e783071bd600040e786b90002276c7a284d91c05002600080ec800f044426c8d7080034104000400386d2002c01d4001800614a403580090006000400d800d012a2abc0b083370eaa00843f0914b000d0026001852920aa465415080bb000641542fb80b700aa4654000806f001228ac50e8a1722fe45ec50287f30c2a3c2441c4009800602ec82a827f0bee01548ca86eb00562aec0fd837506a2149c3cc8aef0fd244643098009082a0674146402b80e602645654003805646540929055000628e44f78b0905f20262001c02b0bee01ac8ca8001014e02ec82a800306fa010c016898c80870df4092804313ce27ac4de89b300fe05a44e389e9025a0202021c37d014e00b60ba812b226e011405f90e5219a2094023829b1d7e06bc0a4801104f602e2015c053008601ac0018001024a0084016802b007500b601689ee80431bac010405380a628241aa898c80a70d641a980cc80571a642fb833d06d2017c02985a913ce16fc0158a7480bf0da419e85f7135228240e2864d149200ae30a81cd005618da029c30700a626340e2837d07963f74501820f1469014e18386990b7e3d0c3e585930c62183c30a8a76808701ac00086eb13d61b1c010c5010576008410d402d97222a9c584871f1471008e35582068007015424280030a8a29cc2498045085a12ec04740038e0e17dc05d8e0506d2010c6ac87d3034e209c73040018bf616c47568055067a008c77c805f208a01f40008ac10c061a7c0018a11038a40c4326828f1e060b52001c52900f9000603e852900fa0ddc04d85b100020154822807b00be3ab401185fb1df20cf42808873143228d40338a370c0619e4777883d107621043d987bb0f261d5c3d4817500a60504059916d064a376400190310c9e10bc04b802d09b612a204dc07d0b62015402f8ead004617ec77c833d0486087414786370c2a0e2c14e407d8b62015403d805f1d5a008c2fd8ef9067a140403e8a39142e28741ba917b22fe07143cf8a050c2a3c4c31b407d8bf6008c77c827f00f6017c03e80998132048c56d4099893a45143f5875f14b501f62d885fb00463be413f807b00be3ab419e80550a021a3c55d8b0901fe090c8bd85271efa1dd4577879922320c1430987e9051e1374004833f0b76466a03dc5fb0b6201540118ef900be14040fd81250a522b2c5158073869a035414786010c6d017e01185fb1df216c402a850100be276c0fd89b1024a26241bb9045064e275a02fc0230bf63be42d8850100e626e402f89c080e716c428080230bf63be402a80c50b620264756833d0bf61bac294898d1366411400085f3048627a44f586030f2e01ec03f84152086271c14681872231017e14389ee80471a3c06f805f0b6201542808ead0bf6008c039802b006618dc30a852914120a4452440738b62) (ReplayFast.packedGroup 5 0x18541c58d1d02920b9c012804b011a065c24f81f5012200a2002c011000e011489b808f000a163c7b28fd710ae015400e4005802a023c019800701ae072c0ab80f70992002c80e802700f20f5402281b7036214cc0178db31ac201547eb81831b6e1ccc0568005030a0f742b68db48067003c00a4011802a00440474003802a023c0088015036206d400380410005004681a8035001d000e001804522b600ac0008d19202634e4331801703ee344403f80cc801f02040088161001d004e009805a803b00bc820801c805f023c00380d70396055c2a383d501ee407441584c908be1cf4056401d80ae020200ac007226e011400e8149032e44ac21680f70cc6023c2998d2505a637646b480330c7233ac0df8457005e375417382f11b9637142c2813d002a04846e190fd1bad007603d8007011e013c2a08055003a011480e80d707aa1aec7eb81cb0262376c0198da119d6372c6ec8d69096a00fc306822300ed013e027801d000e011489b81f301ae1acc02b8081015a01ac09680d0809f010401580010126347a020c00305523ee400380d7016a0224020401d803a019c001401d800e06b435d83d50dee01d47dc806480171bbc00440078faa023c17a80070fa6001c00e8199009e000c4ce800a809f0534018807105e6081a005c08f009e001c0cc807100bd001e0048741000e002c02c808f00aa152a02cc007011e1d04164800b80e20aa4260802b00b20ce2003c00b000e000c047854d133a013a005c00700060adc02c800b008300ac19c400b8552000a003c08f000e152c003800b00121bb43a080732259002e018800b03a5001e3a0808f014600c400382f30081023e011800880e73ee43334025933603f40578031004a212c0a4887101ee44dc00486ef0d3a012c76d83e70bb61794235808e80b3176c2f2807304960164233409986e202c43df8478812f0b9c33182aa812b0b146ba40178292005a049c1b503763672042c157002d017e000805e80cf0aa4033406b854a045a029c05311e50006035800080531adc014404f84f2013a041c4e7014501fe15c8d3080fb00c435590271f2a01c417640758bce08a4367406d8e66183c12c405d80ba00240e784e70a821bbc35d915b00e2034a02ec783062a028201bc0e501c6035c40a401b81560a0a009c01b2082004c02e401b931a004e820801306fa14a40928fab105239dc29785311dde28b450f812d1469004e00d805302c228ac0098a1d0012149c01b8a2080d301940c4802a80c700ac029803a80bf00ac01d405380a60d741ad898d00bb14a44ca4053a31a0022011c1cf00a601740118fa30fe1008e0e7802280bb))) (q (q (ReplayFast.packedGroup 4 0x44dc022808b04c619840fc8ffd0b0e027a003c00700090046004800507060cb4008854d009a44c4569809880230024002832d055205dc0088547010a017437b82d10d6e00f2008c009000a0cb40308020800b007c00480110026011489b80150032121487180048033151c0ab804900ba4064145863a802b44dc0228177002e10b4007854680271534242913104ee0254331836280230024154817700220bd4009800f01f200ac083401380360046004899d00aa011489b8011000a021c58086bb171e006431082f7013a1e1a008c045003e0aa40bb80171096052407b8031039644ac320815b007200dc036821108ee09c452e852914c1003e03890a28017002c82080468017002c028800b001e00d414b400f801e002c38580130be227ac33a8053008602b2007c5290017002c82087f68017002c82080808017410400480630dde08ac4f784a10a4e27343098485074e000a003c05f00123dfc02640058372352c0dd8db2800700140088003000e011489b8015036206d4005808f003a009489588710206151c00780711a3900760028015036206d4003801d225600960a48d1c803b001400a81b7036a352c0478055001600740368038803b001c89b80450022023c02a81030c721ccc1448541000a000c0188015036206d400587870b6e) (ReplayFast.packedGroup 2 0x40064009800e00143a48f9500bd001e002800302ee001c0418fb10476017a003c003000a1aac0038087203a05cc08080f300d20aba003c4790cc6153400181752262001a002c0050005001e16582ae800b007c004899d055205dc002832d0706004402a800720c6017c04b85cf00620b8c31c88150e92)) (q (ReplayFast.packedGroup 1 0x3dfc00d800f00dd001603286ef0056002401140018006001c2e78003000a05dc000802b00133dfc03e400180060024003800502ea13dc7949063002e) (ReplayFast.packedGroup 0 0x2c0018001039e00ec02f804d0059000e00081cf0056019437780050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24730 : (runProg 6 (evenMask 217) (s24730,get4 s24730 0) p24730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6627 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h46 h47 h64 h78 h79 h86 h91 h96 h106 h109 h120 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24730 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3787,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z917,(R Z4903 u78 78),Z917,Z917⟩,⟨(R u68 Z1848 68),Z6150,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2806,(R (R Z7478 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z206 65),(R Z4186 u86 86),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1165,Z5300,Z1165,Z1165⟩,⟨Z2058,(R (R Z6489 u64 64) u128 128),Z2058,Z2058⟩,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z431 65),Z4542,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1393 91),(R Z5680 u109 109),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2388,(R (R Z6847 u64 64) u128 128),Z2388,Z2388⟩,(R Z3205 u128 128)⟩,⟨⟨Z655,Z4730,Z655,Z655⟩,⟨(R u15 Z1569 15),Z5816,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2622,Z7093,Z2622,Z2622⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z986 4),(R Z5147 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1903 117),Z6238,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2848 117),(R (R Z7587 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4258,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u57 Z1253 57),Z5389,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2125 121),(R (R Z6568 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3011 57)⟩,⟨⟨(R Z490 u106 106),(R Z4588 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1447,Z5722,Z1447,Z1447⟩,⟨(R u47 Z2413 47),Z6923,(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3337⟩,⟨⟨(R u15 Z710 15),(R Z4785 u78 78),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5846,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2681,(R (R Z7187 u64 64) u128 128),Z2681,Z2681⟩,Z3615⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3886,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1030 53),(R Z5182 u86 86),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1970,Z6318,Z1970,Z1970⟩,⟨(R u57 Z2917 57),(R (R Z7711 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4374,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1313,Z5537,Z1313,Z1313⟩,⟨Z2224,(R (R Z6672 u64 64) u128 128),Z2224,Z2224⟩,(R Z3073 u64 64)⟩,⟨⟨(R u4 Z563 4),(R Z4630 u109 109),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1502 32),Z5752,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2493,(R (R Z6991 u64 64) u128 128),Z2493,Z2493⟩,Z3385⟩,⟨⟨(R u15 Z726 15),(R Z4848 u78 78),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1726,Z5982,Z1726,Z1726⟩,⟨(R u53 Z2728 53),(R (R Z7306 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4048 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1098,Z5267,Z1098,Z1098⟩,⟨Z2013,(R (R Z6398 u64 64) u128 128),Z2013,Z2013⟩,⟨(R u121 Z2937 121),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4490,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1368 91),Z5576,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2266,(R (R Z6747 u64 64) u128 128),Z2266,Z2266⟩,Z3105⟩,⟨⟨(R u15 Z603 15),Z4686,(R u15 Z603 15),(R u15 Z603 15)⟩,⟨Z1518,(R Z5778 u106 106),Z1518,Z1518⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7052 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3460⟩,⟨⟨(R u65 Z843 65),(R Z4870 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1808,Z6062,Z1808,Z1808⟩,⟨(R u117 Z2749 117),(R (R Z7410 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3805,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z942 u27 27),(R (R Z5080 u86 86) u109 109),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1857 68),(R (R Z6168 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2820 53),Z7502,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4206,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1178,Z5312,Z1178,Z1178⟩,⟨Z2067,(R Z6518 u46 46),Z2067,Z2067⟩,(R u121 Z2973 121)⟩,⟨⟨Z450,Z4552,Z450,Z450⟩,⟨Z1409,(R Z5686 u109 109),Z1409,Z1409⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R Z6873 u64 64) u128 128),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,Z3209⟩,⟨⟨Z663,(R (R (R Z4758 u78 78) u86 86) u106 106),Z663,Z663⟩,⟨(R u91 Z1597 91),(R Z5822 u109 109),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2637,Z7128,Z2637,Z2637⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z999 68),(R (R Z5151 u86 86) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1919 u109 109),Z6258,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u120 Z2897 120),(R Z7639 u46 46),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z281,Z4278,Z281,Z281⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5401,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2157 u46 46),Z6622,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u121 Z3028 121)⟩,⟨⟨(R Z517 u27 27),Z4600,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1472,(R Z5726 u109 109),Z1472,Z1472⟩,⟨(R u47 (R u15 Z2417 15) 47),Z6937,(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,Z3352⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R (R Z4791 u78 78) u109 109),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨Z1680,Z5861,Z1680,Z1680⟩,⟨(R u120 Z2699 120),(R (R Z7237 u64 64) u128 128),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3619⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3986 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1062 117),(R Z5200 u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1974,(R Z6334 u46 46),Z1974,Z1974⟩,⟨(R u57 Z2922 57),(R (R Z7732 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4398,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1327,(R Z5548 u106 106),Z1327,Z1327⟩,⟨(R Z2237 u111 111),(R (R Z6688 u64 64) u128 128),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3086⟩,⟨⟨(R u68 Z577 68),(R Z4644 u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1506,(R Z5756 u106 106),Z1506,Z1506⟩,⟨(R Z2502 u111 111),(R Z7005 u46 46),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3417⟩,⟨⟨(R u32 Z774 32),(R Z4852 u78 78),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R Z1760 u106 106),Z6002,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2736 53),Z7344,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4136 u86 86),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1129,(R Z5271 u106 106),Z1129,Z1129⟩,⟨(R Z2025 u111 111),Z6422,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2941 121),(R (R Z7836 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z384,Z4509,Z384,Z384⟩,⟨(R u91 Z1374 91),Z5654,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2275,(R Z6775 u46 46),Z2275,Z2275⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u15 Z613 15),Z4692,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R Z5789 u109 109),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨Z2582,(R (R Z7067 u64 64) u128 128),Z2582,Z2582⟩,Z3491⟩,⟨⟨Z873,(R (R Z4878 u78 78) u109 109),Z873,Z873⟩,⟨Z1816,Z6094,Z1816,Z1816⟩,⟨(R u53 Z2758 53),(R Z7440 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z966,(R (R Z5107 u86 86) u109 109),Z966,Z966⟩,⟨(R u68 Z1863 68),Z6194,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7520,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z225,Z4220,Z225,Z225⟩,⟨(R u32 Z1184 32),Z5362,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u120 Z2072 120),Z6538,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u121 Z2979 121)⟩,⟨⟨Z459,(R Z4566 u106 106),Z459,Z459⟩,⟨(R u91 Z1422 91),Z5706,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u47 Z2404 47),Z6891,(R u47 Z2404 47),(R u47 Z2404 47)⟩,(R Z3259 u128 128)⟩,⟨⟨(R Z675 u46 46),(R (R Z4762 u78 78) u86 86),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u32 Z1614 32),(R Z5827 u109 109),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2665,(R Z7141 u46 46),Z2665,Z2665⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3877,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z5165 u86 86) u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1945 u46 46),Z6286,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R u120 Z2906 120) u128 128),(R Z7663 u46 46),(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨Z304,Z4294,Z304,Z304⟩,⟨Z1288,Z5411,Z1288,Z1288⟩,⟨(R u47 Z2190 47),Z6630,(R u47 Z2190 47),(R u47 Z2190 47)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z546,Z4614,Z546,Z546⟩,⟨Z1481,(R Z5731 u109 109),Z1481,Z1481⟩,⟨(R u47 (R u15 Z2421 15) 47),Z6949,(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,Z3359⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R (R Z4816 u78 78) u106 106),(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R u65 Z1698 65),Z5872,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2706,(R Z7261 u46 46),Z2706,Z2706⟩,Z3635⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4016 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1069 117),(R Z5227 u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u47 Z1982 47),Z6354,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u57 Z2929 57),(R Z7744 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4416,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1333,Z5554,Z1333,Z1333⟩,⟨(R Z2241 u111 111),(R (R Z6712 u64 64) u128 128),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3094⟩,⟨⟨(R u68 Z586 68),Z4666,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1510,(R (R Z5762 u106 106) u109 109),Z1510,Z1510⟩,⟨(R Z2506 u128 128),(R (R Z7015 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3428⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z4860 u78 78) u106 106) u109 109),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R Z1764 u106 106),Z6022,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2740 117),Z7364,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4158 u86 86) u109 109),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1146,Z5279,Z1146,Z1146⟩,⟨(R Z2029 u111 111),(R (R Z6448 u64 64) u128 128),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z415 65),Z4518,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1384 91),(R Z5663 u106 106),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2287,(R Z6789 u46 46),Z2287,Z2287⟩,Z3158⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4705,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1553,(R Z5794 u109 109),Z1553,Z1553⟩,⟨Z2601,Z7077,Z2601,Z2601⟩,Z3501⟩,⟨⟨Z885,(R Z4887 u78 78),Z885,Z885⟩,⟨(R u4 Z1825 4),Z6110,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2762 53),(R Z7449 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3841,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z978 4),(R (R Z5130 u86 86) u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1879 53),(R Z6218 u46 46),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2844 117),Z7544,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z244,Z4242,Z244,Z244⟩,⟨(R u120 Z1218 120),(R Z5373 u106 106),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2083,(R Z6554 u46 46),Z2083,Z2083⟩,(R u57 Z3000 57)⟩,⟨⟨Z466,(R Z4582 u106 106),Z466,Z466⟩,⟨(R u91 Z1430 91),(R Z5710 u106 106),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u47 Z2409 47),Z6907,(R u47 Z2409 47),(R u47 Z2409 47)⟩,Z3321⟩,⟨⟨(R u15 Z706 15),(R (R Z4774 u78 78) u106 106),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u32 Z1623 32),(R Z5835 u109 109),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2670,(R (R Z7162 u64 64) u128 128),Z2670,Z2670⟩,Z3595⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3881,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z5171 u86 86) u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1961,Z6298,Z1961,Z1961⟩,⟨(R (R u120 Z2910 120) u128 128),(R (R (R Z7684 u46 46) u64 64) u128 128),(R (R u120 Z2910 120) u128 128),(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨Z330,Z4309,Z330,Z330⟩,⟨Z1302,(R Z5524 u109 109),Z1302,Z1302⟩,⟨(R u47 Z2207 47),(R (R Z6652 u64 64) u128 128),(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3052⟩,⟨⟨(R u4 Z555 4),(R Z4622 u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1498,Z5741,Z1498,Z1498⟩,⟨(R u47 Z2463 47),Z6982,(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3376⟩,⟨⟨(R u15 Z722 15),(R Z4825 u78 78),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1712,Z5966,Z1712,Z1712⟩,⟨(R u53 Z2721 53),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4038 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1090,Z5257,Z1090,Z1090⟩,⟨(R u47 Z1995 47),Z6370,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u121 Z2933 121),(R (R Z7758 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4474 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1337,(R Z5563 u109 109),Z1337,Z1337⟩,⟨Z2254,Z6734,Z2254,Z2254⟩,(R Z3101 u128 128)⟩,⟨⟨(R u68 Z592 68),Z4672,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1514 32),(R (R Z5767 u106 106) u109 109),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3454⟩,⟨⟨(R u1 Z817 1),(R (R Z4865 u78 78) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,Z6038,Z1788,Z1788⟩,⟨(R u117 Z2744 117),(R (R Z7387 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4170 u86 86),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1158,(R Z5289 u109 109),Z1158,Z1158⟩,⟨Z2034,Z6470,Z2034,Z2034⟩,(R u57 Z2949 57)⟩,⟨⟨(R u65 Z424 65),(R Z4523 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1389 91),Z5675,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2292 u106 106),(R (R Z6805 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4722,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 (R u15 Z1561 15) 32),Z5802,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨Z2608,Z7082,Z2608,Z2608⟩,Z3531⟩,⟨⟨(R Z913 u86 86),(R Z4892 u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1834 4),Z6130,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7461,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3789,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z938 u27 27),(R (R Z5065 u86 86) u109 109),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1851 68),(R Z6154 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2817 53),(R (R Z7482 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4188 u86 86),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1169,Z5302,Z1169,Z1169⟩,⟨(R u120 Z2059 120),(R (R Z6490 u64 64) u128 128),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u57 Z2954 57)⟩,⟨⟨Z436,Z4546,Z436,Z436⟩,⟨Z1394,(R Z5682 u109 109),Z1394,Z1394⟩,⟨(R (R Z2395 u106 106) u109 109),(R Z6852 u46 46),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,(R Z3206 u128 128)⟩,⟨⟨Z657,Z4732,Z657,Z657⟩,⟨(R u91 Z1590 91),(R Z5818 u109 109),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2623,(R (R Z7094 u64 64) u128 128),Z2623,Z2623⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z987 4),(R (R Z5148 u86 86) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1907 117),Z6242,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 Z2891 120),(R (R Z7596 u64 64) u128 128),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R Z276 u78 78),Z4266,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1256 u27 27),(R Z5390 u109 109),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R Z6598 u64 64) u128 128),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,(R u57 Z3013 57)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4590 u109 109),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1469,Z5723,Z1469,Z1469⟩,⟨(R u47 (R u15 Z2414 15) 47),(R Z6928 u46 46),(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,Z3339⟩,⟨⟨(R u15 Z711 15),(R Z4787 u78 78),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5851,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u120 Z2693 120),Z7197,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3616⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3967,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5186 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1971,Z6322,Z1971,Z1971⟩,⟨(R u57 Z2918 57),Z7712,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4382 u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1314,Z5541,Z1314,Z1314⟩,⟨Z2230,(R Z6674 u46 46),Z2230,Z2230⟩,(R Z3074 u64 64)⟩,⟨⟨(R u4 Z564 4),(R Z4631 u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1503 32),(R (R Z5753 u106 106) u109 109),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2495,(R Z6997 u46 46),Z2495,Z2495⟩,Z3412⟩,⟨⟨Z758,(R (R Z4849 u78 78) u106 106),Z758,Z758⟩,⟨Z1729,Z5990,Z1729,Z1729⟩,⟨(R u53 Z2729 53),(R (R Z7319 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4122 u86 86),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1100,(R Z5268 u106 106),Z1100,Z1100⟩,⟨Z2016,(R (R Z6400 u64 64) u128 128),Z2016,Z2016⟩,⟨(R u121 Z2938 121),Z7797,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4494,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1370 91),Z5580,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2267,(R (R Z6763 u64 64) u128 128),Z2267,Z2267⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z609,Z4689,Z609,Z609⟩,⟨Z1519,(R Z5782 u106 106),Z1519,Z1519⟩,⟨Z2560,Z7053,Z2560,Z2560⟩,Z3477⟩,⟨⟨Z859,(R Z4875 u78 78),Z859,Z859⟩,⟨Z1813,Z6074,Z1813,Z1813⟩,⟨(R u117 Z2750 117),(R (R Z7422 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3806,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z954 91),(R Z5081 u86 86),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1859 68),Z6170,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2821 53),Z7503,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4210,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1179,Z5334,Z1179,Z1179⟩,⟨(R u120 Z2068 120),(R (R Z6529 u64 64) u128 128),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u121 Z2974 121)⟩,⟨⟨Z452,(R Z4554 u106 106),Z452,Z452⟩,⟨(R u32 Z1412 32),Z5692,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R (R Z6880 u46 46) u64 64) u128 128),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3211⟩,⟨⟨Z664,(R (R Z4759 u78 78) u86 86),Z664,Z664⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5823 u109 109),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2649,(R Z7133 u46 46),Z2649,Z2649⟩,Z3566⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨(R u68 Z1002 68),(R (R Z5156 u86 86) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1924,Z6266,Z1924,Z1924⟩,⟨(R u120 Z2898 120),(R (R Z7642 u64 64) u128 128),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4282 u109 109),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5402,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2159 u46 46),(R (R Z6626 u64 64) u128 128),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u91 Z529 91),Z4604,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1475,(R Z5727 u109 109),Z1475,Z1475⟩,⟨(R u47 Z2418 47),(R Z6942 u46 46),(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3353⟩,⟨⟨(R u47 (R u15 Z715 15) 47),(R Z4793 u78 78),(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨(R u65 Z1689 65),Z5862,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 Z2703 120),(R (R Z7247 u64 64) u128 128),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3988 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1064 117),Z5207,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1975,Z6342,Z1975,Z1975⟩,⟨(R u57 Z2926 57),Z7736,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4404,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1328,(R Z5550 u106 106),Z1328,Z1328⟩,⟨(R Z2238 u111 111),(R (R (R Z6698 u46 46) u64 64) u128 128),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3087⟩,⟨⟨(R u68 Z580 68),(R Z4646 u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1507,(R Z5758 u106 106),Z1507,Z1507⟩,⟨(R (R Z2503 u111 111) u128 128),(R (R Z7008 u64 64) u128 128),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3422⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4853 u78 78),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1761,Z6006,Z1761,Z1761⟩,⟨(R u117 Z2737 117),(R (R Z7352 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4142 u86 86),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1134,(R Z5272 u106 106),Z1134,Z1134⟩,⟨Z2026,Z6430,Z2026,Z2026⟩,⟨(R u121 Z2942 121),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4510,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1375 91),(R Z5655 u109 109),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2276,(R (R Z6778 u64 64) u128 128),Z2276,Z2276⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u15 Z615 15),Z4698,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5790 u109 109),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2585,Z7070,Z2585,Z2585⟩,Z3495⟩,⟨⟨Z877,(R (R Z4880 u78 78) u109 109),Z877,Z877⟩,⟨Z1817,(R (R Z6098 u64 64) u128 128),Z1817,Z1817⟩,⟨(R u53 Z2759 53),(R (R Z7443 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,(R Z5109 u86 86),Z970,Z970⟩,⟨(R u68 Z1864 68),Z6206,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R (R Z7521 u64 64) u128 128),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z228,(R Z4222 u109 109),Z228,Z228⟩,⟨(R u32 Z1196 32),(R Z5365 u109 109),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u120 Z2073 120),Z6544,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u121 Z2981 121)⟩,⟨⟨Z461,(R Z4570 u106 106),Z461,Z461⟩,⟨(R u91 Z1423 91),Z5707,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u47 (R u15 Z2405 15) 47),(R Z6897 u46 46),(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R Z676 u46 46),(R (R Z4766 u78 78) u86 86),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u32 Z1617 32),(R Z5829 u109 109),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2666,(R (R Z7144 u64 64) u128 128),Z2666,Z2666⟩,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3878,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5166 u86 86) u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1949 u46 46),(R (R Z6290 u64 64) u128 128),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R u120 Z2907 120) u128 128),(R (R Z7666 u64 64) u128 128),(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨Z310,Z4302,Z310,Z310⟩,⟨Z1296,Z5416,Z1296,Z1296⟩,⟨(R u47 Z2194 47),Z6634,(R u47 Z2194 47),(R u47 Z2194 47)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z548 4),Z4616,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1495,Z5735,Z1495,Z1495⟩,⟨Z2454,(R (R Z6958 u64 64) u128 128),Z2454,Z2454⟩,Z3372⟩,⟨⟨(R u15 Z719 15),(R (R Z4818 u78 78) u109 109),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u65 Z1700 65),Z5954,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2709 120),(R (R Z7264 u64 64) u128 128),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4018 u78 78) u109 109),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1070 u86 86),Z5233,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1984,Z6358,Z1984,Z1984⟩,⟨(R u121 Z2930 121),(R (R Z7747 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4418,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1334,(R Z5559 u109 109),Z1334,Z1334⟩,⟨Z2242,(R Z6727 u46 46),Z2242,Z2242⟩,Z3098⟩,⟨⟨(R u68 Z587 68),Z4668,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1511 32),(R (R Z5763 u106 106) u109 109),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7021 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3430⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z4861 u78 78) u106 106),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1765,(R (R Z6026 u64 64) u128 128),Z1765,Z1765⟩,⟨(R u117 Z2741 117),(R Z7366 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4159 u86 86) u109 109),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1151,(R Z5285 u109 109),Z1151,Z1151⟩,⟨Z2030,Z6454,Z2030,Z2030⟩,Z2946⟩,⟨⟨(R u65 Z418 65),Z4520,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1386 91),(R (R Z5664 u106 106) u109 109),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2289 u106 106),(R (R Z6792 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4706,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u32 Z1555 32),(R Z5795 u109 109),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2602,(R Z7078 u46 46),Z2602,Z2602⟩,Z3505⟩,⟨⟨Z888,(R Z4888 u78 78),Z888,Z888⟩,⟨(R u4 Z1827 4),Z6114,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2763 53),(R (R Z7452 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z980 4),(R Z5131 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1885 53),(R (R Z6230 u64 64) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2845 117),(R (R Z7545 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z248,Z4246,Z248,Z248⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5374 u106 106) u109 109),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u57 Z2086 57),Z6562,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3001 57)⟩,⟨⟨Z469,(R Z4585 u106 106),Z469,Z469⟩,⟨Z1435,(R Z5716 u106 106),Z1435,Z1435⟩,⟨(R u47 (R u15 Z2410 15) 47),(R Z6913 u46 46),(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,Z3323⟩,⟨⟨(R u15 Z707 15),(R Z4775 u78 78),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u32 Z1627 32),(R Z5836 u109 109),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2674,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2674,Z2674⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3882,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5176 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1963,Z6302,Z1963,Z1963⟩,⟨(R (R u120 Z2911 120) u128 128),(R (R Z7687 u64 64) u128 128),(R (R u120 Z2911 120) u128 128),(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨(R Z332 u79 79),Z4310,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1305,Z5531,Z1305,Z1305⟩,⟨Z2217,Z6654,Z2217,Z2217⟩,Z3060⟩,⟨⟨(R u4 Z557 4),(R Z4624 u109 109),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1499,Z5742,Z1499,Z1499⟩,⟨Z2472,Z6983,Z2472,Z2472⟩,Z3378⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R Z4840 u78 78),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨Z1718,Z5970,Z1718,Z1718⟩,⟨(R u53 Z2724 53),Z7295,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4042 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1093,(R Z5258 u106 106),Z1093,Z1093⟩,⟨Z2000,Z6372,Z2000,Z2000⟩,⟨(R u121 Z2934 121),(R (R Z7762 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4478,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1338,(R Z5565 u109 109),Z1338,Z1338⟩,⟨Z2256,Z6743,Z2256,Z2256⟩,Z3102⟩,⟨⟨Z595,Z4674,Z595,Z595⟩,⟨(R u32 Z1515 32),(R Z5768 u106 106),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7036 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3455⟩,⟨⟨(R u1 Z819 1),(R (R Z4867 u78 78) u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1789,Z6042,Z1789,Z1789⟩,⟨(R u117 Z2745 117),(R (R Z7391 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z4178 u86 86),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1160,(R Z5291 u109 109),Z1160,Z1160⟩,⟨Z2052,Z6474,Z2052,Z2052⟩,(R u57 Z2950 57)⟩,⟨⟨(R u65 Z427 65),(R Z4524 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1390 91),Z5677,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2293,(R (R Z6828 u64 64) u128 128),Z2293,Z2293⟩,(R Z3183 u46 46)⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4725,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u32 Z1562 32),Z5806,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2609,Z7085,Z2609,Z2609⟩,Z3533⟩,⟨⟨Z914,(R Z4893 u78 78),Z914,Z914⟩,⟨(R u4 Z1836 4),Z6138,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2784 117),Z7462,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3801,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z940,(R Z5072 u86 86),Z940,Z940⟩,⟨(R u68 Z1853 68),Z6162,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2818 53),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4190,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1172,Z5306,Z1172,Z1172⟩,⟨(R u120 Z2064 120),(R (R Z6492 u64 64) u128 128),(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u57 Z2955 57)⟩,⟨⟨Z440,Z4550,Z440,Z440⟩,⟨(R u32 Z1405 32),(R Z5684 u109 109),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R Z6855 u64 64) u128 128),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,(R Z3207 u128 128)⟩,⟨⟨Z658,(R (R Z4752 u78 78) u86 86),Z658,Z658⟩,⟨(R u91 Z1592 91),(R Z5820 u109 109),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2634,(R (R Z7117 u64 64) u128 128),Z2634,Z2634⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z989 4),(R (R (R Z5149 u86 86) u106 106) u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1909 117),Z6246,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2892 120),(R (R Z7604 u64 64) u128 128),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4274 u106 106),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5394 u109 109),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2140,(R (R Z6600 u64 64) u128 128),Z2140,Z2140⟩,(R u121 Z3026 121)⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4596,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1470,Z5724,Z1470,Z1470⟩,⟨(R u47 Z2415 47),(R (R Z6931 u64 64) u128 128),(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3341⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R (R Z4789 u78 78) u106 106),(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨Z1659,Z5852,Z1659,Z1659⟩,⟨Z2694,(R Z7198 u46 46),Z2694,Z2694⟩,Z3617⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z3978 u78 78) u86 86),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1033 53),(R Z5191 u86 86),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1972,Z6326,Z1972,Z1972⟩,⟨(R u57 Z2920 57),(R (R Z7717 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4390 u109 109),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1325,(R (R Z5543 u106 106) u109 109),Z1325,Z1325⟩,⟨Z2235,Z6682,Z2235,Z2235⟩,(R Z3075 u64 64)⟩,⟨⟨(R u4 Z566 4),(R Z4638 u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1504 32),(R Z5754 u106 106),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2498,(R (R Z7000 u64 64) u128 128),Z2498,Z2498⟩,Z3413⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4850 u78 78),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1734,Z5998,Z1734,Z1734⟩,⟨(R u53 Z2732 53),(R (R Z7331 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4126 u86 86),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1101,(R (R Z5269 u106 106) u109 109),Z1101,Z1101⟩,⟨Z2022,Z6412,Z2022,Z2022⟩,⟨(R u121 Z2939 121),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4502,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1372 91),Z5586,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2268,Z6768,Z2268,Z2268⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u15 Z611 15),Z4690,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1520,(R Z5787 u106 106),Z1520,Z1520⟩,⟨Z2576,Z7057,Z2576,Z2576⟩,Z3481⟩,⟨⟨Z864,(R (R Z4876 u78 78) u109 109),Z864,Z864⟩,⟨Z1814,Z6078,Z1814,Z1814⟩,⟨(R u117 Z2751 117),(R (R Z7433 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3808,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z958 91),(R Z5086 u86 86),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1860 68),Z6174,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2822 53),(R (R Z7511 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4214 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1181,Z5338,Z1181,Z1181⟩,⟨(R u120 Z2070 120),(R (R Z6530 u64 64) u128 128),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u121 Z2976 121)⟩,⟨⟨Z453,(R (R Z4558 u106 106) u109 109),Z453,Z453⟩,⟨(R u32 Z1413 32),Z5697,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u47 Z2402 47),Z6885,(R u47 Z2402 47),(R u47 Z2402 47)⟩,(R Z3233 u64 64)⟩,⟨⟨Z666,(R (R (R Z4760 u78 78) u86 86) u109 109),Z666,Z666⟩,⟨(R u32 Z1611 32),(R Z5825 u109 109),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2660,(R (R Z7136 u64 64) u128 128),Z2660,Z2660⟩,Z3568⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3875,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z5157 u86 86) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1931,Z6270,Z1931,Z1931⟩,⟨(R u120 Z2901 120),(R (R Z7651 u64 64) u128 128),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z297,Z4290,Z297,Z297⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5406,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2161 u46 46),(R (R Z6627 u64 64) u128 128),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u91 Z535 91),Z4610,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1476,(R Z5729 u109 109),Z1476,Z1476⟩,⟨(R u47 (R u15 Z2419 15) 47),(R (R Z6945 u64 64) u128 128),(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,Z3355⟩,⟨⟨(R u15 Z716 15),(R Z4797 u78 78),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u65 Z1692 65),Z5867,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2704 120),(R Z7253 u46 46),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3629⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3994 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1065 117),Z5224,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1976,(R (R Z6346 u64 64) u128 128),Z1976,Z1976⟩,⟨(R u57 Z2927 57),(R Z7737 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4410,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1330,(R Z5551 u109 109),Z1330,Z1330⟩,⟨Z2239,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2239,Z2239⟩,Z3092⟩,⟨⟨(R u68 Z581 68),(R Z4648 u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1508,(R Z5760 u106 106),Z1508,Z1508⟩,⟨(R (R Z2504 u111 111) u128 128),Z7009,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3424⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4858 u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R Z1762 u106 106),Z6010,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2738 117),(R (R Z7361 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4146 u86 86),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1135,(R Z5276 u106 106),Z1135,Z1135⟩,⟨(R Z2027 u111 111),Z6442,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2943 121),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4511,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1379 91),Z5656,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2278,Z6779,Z2278,Z2278⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z618,Z4702,Z618,Z618⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R Z5791 u109 109),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨Z2598,Z7071,Z2598,Z2598⟩,Z3498⟩,⟨⟨Z879,(R (R Z4881 u78 78) u109 109),Z879,Z879⟩,⟨Z1818,(R (R Z6100 u64 64) u128 128),Z1818,Z1818⟩,⟨(R u53 Z2760 53),Z7447,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z973 4),(R Z5113 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1871,Z6210,Z1871,Z1871⟩,⟨(R u120 (R u117 Z2836 117) 120),(R (R Z7530 u64 64) u128 128),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z237,Z4230,Z237,Z237⟩,⟨(R Z1205 u56 56),Z5370,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u120 Z2076 120),Z6546,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R Z2998 u106 106)⟩,⟨⟨Z462,(R Z4578 u106 106),Z462,Z462⟩,⟨(R u91 Z1424 91),(R Z5708 u106 106),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u47 Z2407 47),Z6899,(R u47 Z2407 47),(R u47 Z2407 47)⟩,(R Z3263 u111 111)⟩,⟨⟨(R Z677 u46 46),(R (R Z4767 u78 78) u86 86),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u32 Z1618 32),(R Z5830 u109 109),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2668,(R Z7159 u46 46),Z2668,Z2668⟩,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3879,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z5167 u86 86) u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1952,(R (R Z6292 u64 64) u128 128),Z1952,Z1952⟩,⟨(R u120 Z2908 120),(R (R Z7677 u64 64) u128 128),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R Z328 u79 79),Z4303,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1299,Z5417,Z1299,Z1299⟩,⟨(R u47 Z2196 47),Z6646,(R u47 Z2196 47),(R u47 Z2196 47)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u4 Z551 4),Z4618,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1496,Z5736,Z1496,Z1496⟩,⟨(R u47 Z2459 47),(R (R Z6970 u64 64) u128 128),(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3373⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R Z4820 u78 78),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R u65 Z1703 65),Z5958,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 Z2710 120),(R (R Z7271 u64 64) u128 128),(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4022 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1082,Z5234,Z1082,Z1082⟩,⟨(R u47 Z1985 47),Z6362,(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u121 Z2931 121),(R (R Z7753 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4420,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1335,(R Z5560 u109 109),Z1335,Z1335⟩,⟨Z2243,Z6732,Z2243,Z2243⟩,(R Z3099 u128 128)⟩,⟨⟨(R u68 Z589 68),Z4670,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1512 32),(R (R Z5765 u106 106) u109 109),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7026 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3451⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4862 u78 78) u106 106),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1782,(R (R Z6028 u64 64) u128 128),Z1782,Z1782⟩,⟨(R u117 Z2742 117),(R (R Z7369 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4162 u86 86),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1153,(R Z5286 u109 109),Z1153,Z1153⟩,⟨Z2031,Z6462,Z2031,Z2031⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z421 65),(R Z4521 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1387 91),(R Z5671 u106 106),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2290 u106 106),Z6796,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R Z3180 u64 64)⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4707,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5800,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2606,Z7080,Z2606,Z2606⟩,Z3527⟩,⟨⟨Z899,(R Z4889 u78 78),Z899,Z899⟩,⟨(R u4 Z1831 4),Z6122,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7457 u46 46),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3858,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z982 4),(R Z5137 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1891 53),(R (R Z6232 u64 64) u128 128),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2846 117),Z7559,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z249,Z4250,Z249,Z249⟩,⟨Z1235,(R Z5381 u106 106),Z1235,Z1235⟩,⟨(R u57 Z2089 57),Z6564,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3002 57)⟩,⟨⟨(R Z487 u78 78),(R Z4586 u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1436,(R Z5717 u109 109),Z1436,Z1436⟩,⟨(R u47 (R u15 Z2411 15) 47),(R (R Z6916 u64 64) u128 128),(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,Z3331⟩,⟨⟨(R u15 Z708 15),(R (R Z4776 u78 78) u109 109),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5837 u109 109),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2675,Z7178,Z2675,Z2675⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3883,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,(R Z5177 u86 86),Z1023,Z1023⟩,⟨Z1965,Z6306,Z1965,Z1965⟩,⟨(R u57 Z2914 57),(R Z7693 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z333 u79 79),Z4311,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1310,(R Z5534 u109 109),Z1310,Z1310⟩,⟨Z2219,Z6666,Z2219,Z2219⟩,Z3061⟩,⟨⟨(R u4 Z560 4),(R Z4626 u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1500,Z5746,Z1500,Z1500⟩,⟨(R (R Z2480 u46 46) u64 64),Z6985,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3380⟩,⟨⟨(R u47 (R u15 Z724 15) 47),(R (R Z4841 u78 78) u109 109),(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨Z1720,Z5974,Z1720,Z1720⟩,⟨(R u53 Z2725 53),Z7298,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4046 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1095,(R Z5260 u109 109),Z1095,Z1095⟩,⟨Z2007,Z6378,Z2007,Z2007⟩,⟨(R u121 Z2935 121),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4482 u109 109),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1339,Z5571,Z1339,Z1339⟩,⟨Z2258,(R Z6744 u46 46),Z2258,Z2258⟩,(R Z3103 u128 128)⟩,⟨⟨Z599,Z4682,Z599,Z599⟩,⟨(R u32 Z1516 32),(R Z5772 u106 106),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7038,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3456⟩,⟨⟨Z833,(R (R Z4868 u78 78) u109 109),Z833,Z833⟩,⟨Z1802,Z6050,Z1802,Z1802⟩,⟨(R u117 Z2747 117),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z188 1),(R Z4182 u86 86),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1161,Z5296,Z1161,Z1161⟩,⟨(R Z2055 u56 56),(R Z6478 u46 46),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z428 65),Z4526,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1391 91),Z5678,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2294 u106 106),(R (R Z6838 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨Z653,Z4726,Z653,Z653⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5814,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2611,Z7087,Z2611,Z2611⟩,Z3534⟩,⟨⟨(R Z915 u86 86),(R Z4897 u78 78),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1837 4),Z6140,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2785 117),(R Z7464 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3803,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z941 u27 27),(R Z5074 u86 86),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1854 68),(R (R Z6166 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2819 53),Z7501,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4198,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1177,Z5311,Z1177,Z1177⟩,⟨(R u120 Z2066 120),Z6494,(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R u57 Z2956 57)⟩,⟨⟨Z446,Z4551,Z446,Z446⟩,⟨(R u32 Z1407 32),(R Z5685 u109 109),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R Z6862 u64 64) u128 128),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,(R Z3208 u128 128)⟩,⟨⟨Z660,(R (R Z4754 u78 78) u86 86),Z660,Z660⟩,⟨Z1594,(R Z5821 u109 109),Z1594,Z1594⟩,⟨Z2635,(R (R Z7127 u64 64) u128 128),Z2635,Z2635⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z990 4),(R (R Z5150 u86 86) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1913 117),Z6254,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 Z2895 120),(R (R Z7617 u64 64) u128 128),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4275 u106 106),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R u121 Z1268 121),(R Z5396 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2151,Z6602,Z2151,Z2151⟩,(R u121 Z3027 121)⟩,⟨⟨Z493,Z4598,Z493,Z493⟩,⟨Z1471,(R Z5725 u109 109),Z1471,Z1471⟩,⟨(R u47 (R u15 Z2416 15) 47),Z6932,(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,Z3351⟩,⟨⟨(R u15 Z713 15),(R Z4790 u78 78),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u1 Z1663 1),Z5856,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 Z2697 120),(R (R Z7201 u64 64) u128 128),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3618⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3982 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5192 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1973,Z6330,Z1973,Z1973⟩,⟨(R u57 Z2921 57),(R (R Z7726 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4394,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1326,(R Z5544 u106 106),Z1326,Z1326⟩,⟨(R Z2236 u111 111),(R (R Z6686 u64 64) u128 128),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u68 Z574 68),(R Z4642 u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1505,(R Z5755 u106 106),Z1505,Z1505⟩,⟨(R (R Z2501 u111 111) u128 128),Z7001,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3415⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z4851 u78 78) u109 109),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1738,Z6000,Z1738,Z1738⟩,⟨(R u53 Z2735 53),(R (R Z7342 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4134 u86 86),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1102,(R Z5270 u106 106),Z1102,Z1102⟩,⟨(R Z2024 u111 111),Z6418,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2940 121),(R (R Z7822 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4506,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1373 91),(R Z5653 u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2274,Z6770,Z2274,Z2274⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u15 Z612 15),Z4691,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1533,(R Z5788 u106 106),Z1533,Z1533⟩,⟨Z2581,(R Z7064 u46 46),Z2581,Z2581⟩,Z3489⟩,⟨⟨Z871,(R (R Z4877 u78 78) u109 109),Z871,Z871⟩,⟨Z1815,(R Z6086 u46 46),Z1815,Z1815⟩,⟨(R u117 Z2752 117),Z7435,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3809,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z961 91),(R Z5087 u86 86),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1862 68),Z6186,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7512,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u65 Z219 65),Z4218,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1182,(R Z5355 u109 109),Z1182,Z1182⟩,⟨Z2071,(R (R Z6532 u64 64) u128 128),Z2071,Z2071⟩,(R u121 Z2977 121)⟩,⟨⟨Z456,(R Z4564 u106 106),Z456,Z456⟩,⟨(R Z1418 u27 27),Z5701,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u47 Z2403 47),Z6886,(R u47 Z2403 47),(R u47 Z2403 47)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨Z669,(R (R Z4761 u78 78) u86 86),Z669,Z669⟩,⟨(R u32 Z1612 32),(R Z5826 u109 109),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2661,Z7137,Z2661,Z2661⟩,Z3586⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3876,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),(R Z5164 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1937,(R Z6278 u46 46),Z1937,Z1937⟩,⟨(R u120 Z2904 120),(R (R Z7659 u64 64) u128 128),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u15 Z301 15),Z4291,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u121 Z1279 121),Z5407,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,(R (R Z6628 u64 64) u128 128),Z2189,Z2189⟩,(R u121 Z3037 121)⟩,⟨⟨(R Z541 u79 79),Z4612,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1479,(R Z5730 u109 109),Z1479,Z1479⟩,⟨(R u47 (R u15 Z2420 15) 47),Z6947,(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,Z3357⟩,⟨⟨(R u15 Z717 15),(R Z4798 u78 78),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u65 Z1694 65),Z5868,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 Z2705 120),(R (R Z7256 u64 64) u128 128),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4014 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1067 117),Z5226,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1977,(R (R Z6348 u64 64) u128 128),Z1977,Z1977⟩,⟨(R u57 Z2928 57),(R (R Z7740 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4414,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1332,Z5553,Z1332,Z1332⟩,⟨(R Z2240 u111 111),(R (R Z6710 u64 64) u128 128),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3093⟩,⟨⟨(R u68 Z583 68),Z4650,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1509,(R (R Z5761 u106 106) u109 109),Z1509,Z1509⟩,⟨(R (R Z2505 u111 111) u128 128),Z7010,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3425⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R Z4859 u78 78) u106 106),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R Z1763 u106 106),(R Z6014 u46 46),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2739 117),Z7362,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4150 u86 86) u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1137,(R Z5277 u109 109),Z1137,Z1137⟩,⟨(R Z2028 u111 111),(R (R Z6446 u64 64) u128 128),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2944 121),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4512,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u91 Z1381 91),Z5662,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2285,Z6781,Z2285,Z2285⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z619,Z4704,Z619,Z619⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R Z5793 u109 109),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨Z2600,Z7074,Z2600,Z2600⟩,Z3500⟩,⟨⟨Z882,(R (R Z4882 u78 78) u109 109),Z882,Z882⟩,⟨(R u4 Z1822 4),Z6106,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2761 53),Z7448,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3837,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z976 4),(R Z5114 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1874 53),Z6214,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2843 117),Z7531,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z243,Z4234,Z243,Z243⟩,⟨(R u120 Z1215 120),Z5372,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2078,Z6550,Z2078,Z2078⟩,Z2999⟩,⟨⟨Z464,(R Z4579 u106 106),Z464,Z464⟩,⟨(R u91 Z1429 91),(R (R Z5709 u106 106) u109 109),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u47 (R u15 Z2408 15) 47),(R (R Z6900 u64 64) u128 128),(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,Z3317⟩,⟨⟨(R Z678 u46 46),(R Z4773 u78 78),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u32 Z1620 32),(R Z5831 u109 109),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2669,Z7161,Z2669,Z2669⟩,Z3594⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3880,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z5169 u86 86) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1959,Z6294,Z1959,Z1959⟩,⟨(R (R u120 Z2909 120) u128 128),(R (R Z7681 u64 64) u128 128),(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨(R Z329 u79 79),Z4306,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1300,Z5523,Z1300,Z1300⟩,⟨Z2198,(R (R Z6650 u64 64) u128 128),Z2198,Z2198⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u4 Z554 4),Z4619,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1497,Z5737,Z1497,Z1497⟩,⟨(R u47 Z2461 47),(R (R Z6981 u64 64) u128 128),(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3375⟩,⟨⟨(R u47 (R u15 Z721 15) 47),(R Z4824 u78 78),(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨Z1706,Z5962,Z1706,Z1706⟩,⟨Z2716,(R (R Z7282 u64 64) u128 128),Z2716,Z2716⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4026 u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1088,Z5249,Z1088,Z1088⟩,⟨(R u47 Z1986 47),Z6364,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u121 Z2932 121),Z7754,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4470,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1336,(R Z5561 u109 109),Z1336,Z1336⟩,⟨Z2245,Z6733,Z2245,Z2245⟩,(R Z3100 u128 128)⟩,⟨⟨(R u68 Z590 68),Z4671,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1513 32),(R (R Z5766 u106 106) u109 109),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7030 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3452⟩,⟨⟨(R u1 Z814 1),(R (R Z4863 u78 78) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,Z6034,Z1787,Z1787⟩,⟨(R u117 Z2743 117),(R (R Z7376 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4166 u86 86),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1154,(R Z5287 u109 109),Z1154,Z1154⟩,⟨Z2032,Z6466,Z2032,Z2032⟩,(R u57 Z2948 57)⟩,⟨⟨(R u65 Z422 65),(R Z4522 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1388 91),(R Z5672 u109 109),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2291 u106 106),Z6798,(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4708,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u32 Z1557 32),Z5801,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2607,(R (R Z7081 u64 64) u128 128),Z2607,Z2607⟩,Z3530⟩,⟨⟨(R Z911 u86 86),(R Z4891 u78 78),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1833 4),Z6126,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R (R Z7460 u64 64) u128 128),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3859,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z984 4),(R (R Z5140 u86 86) u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1900 117),Z6234,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2847 117),(R (R Z7577 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z250,Z4252,Z250,Z250⟩,⟨(R u57 Z1242 57),(R Z5382 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2123 121),(R (R Z6566 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3010 57)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4587 u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1446 u96 96),Z5718,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u47 Z2412 47),Z6922,(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3333⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R Z4783 u78 78),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5842,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2680,(R Z7184 u46 46),Z2680,Z2680⟩,Z3614⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3884,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5180 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1968,Z6310,Z1968,Z1968⟩,⟨(R u57 Z2916 57),(R (R Z7696 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z334,Z4312,Z334,Z334⟩,⟨Z1311,Z5536,Z1311,Z1311⟩,⟨Z2223,(R (R Z6670 u64 64) u128 128),Z2223,Z2223⟩,Z3072⟩,⟨⟨(R u4 Z561 4),(R Z4629 u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1501 32),Z5751,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2491,Z6986,Z2491,Z2491⟩,Z3382⟩,⟨⟨(R u47 (R u15 Z725 15) 47),(R Z4842 u78 78),(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨Z1724,Z5978,Z1724,Z1724⟩,⟨(R u53 Z2726 53),(R Z7303 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3674⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4047 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1097,Z5262,Z1097,Z1097⟩,⟨Z2010,Z6394,Z2010,Z2010⟩,⟨(R u121 Z2936 121),(R (R Z7768 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4486,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1340,Z5575,Z1340,Z1340⟩,⟨Z2264,Z6746,Z2264,Z2264⟩,(R Z3104 u128 128)⟩,⟨⟨(R u15 Z602 15),Z4683,(R u15 Z602 15),(R u15 Z602 15)⟩,⟨Z1517,(R Z5773 u106 106),Z1517,Z1517⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7048,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3458⟩,⟨⟨(R u65 Z840 65),(R Z4869 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1805,Z6054,Z1805,Z1805⟩,⟨(R u117 Z2748 117),Z7401,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4184 u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1163,Z5297,Z1163,Z1163⟩,⟨(R Z2056 u56 56),Z6486,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u65 Z430 65),Z4530,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1392 91),Z5679,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2320 u46 46),(R Z6844 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3203⟩,⟨⟨Z654,Z4727,Z654,Z654⟩,⟨Z1568,Z5815,Z1568,Z1568⟩,⟨Z2613,Z7088,Z2613,Z2613⟩,Z3536⟩,⟨⟨(R Z916 u86 86),(R Z4902 u78 78),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u4 Z1838 4),Z6146,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2787 117),Z7468,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3784⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24730 ok24730)
