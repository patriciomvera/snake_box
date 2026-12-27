import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s36011 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227973) (lf 101165807927352) (lf 155653)) (node (lf 3825606697) (lf 119855693824090) (lf 3825606697) (lf 3825606697)) (node (lf 7047028807) (lf 1135032458745249846) (lf 7047028807) (lf 7047028807)) (node (lf 1007725) (lf 6493893502061884063756) (lf 1007725) (lf 1007725))) (node (node (lf 1646745) (lf 3457393) (lf 8560136018197622521894) (lf 1646745)) (node (lf 8781505959233624260750) (lf 117653515976748) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920480632667160590) (lf 9371927886321861476428) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 958563) (lf 936836692953399310) (lf 958563) (lf 958563))) (node (node (lf 10403094675) (lf 95666571755566) (lf 8560226100085774745656) (lf 10403094675)) (node (lf 66524279136309) (lf 810743597954924590) (lf 66524279136309) (lf 66524279136309)) (node (lf 12618104419557713788998) (lf 1022413881831981068) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1007675) (lf 7674674278363839266836) (lf 1007675) (lf 1007675))) (node (node (lf 12684894349) (lf 139646903238710) (lf 12684894349) (lf 12684894349)) (node (lf 69823216705583) (lf 9298077846437966217268) (lf 69823216705583) (lf 69823216705583)) (node (lf 23623073872) (lf 124805576359972) (lf 23623073872) (lf 23623073872)) (node (lf 3195149) (lf 7969930271034297679894) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597575) (lf 3211601) (lf 122058542678078) (lf 1597575)) (node (lf 3959791659) (lf 1135032459483644004) (lf 3959791659) (lf 3959791659)) (node (lf 15638143177) (lf 918836586081779770) (lf 15638143177) (lf 15638143177)) (node (lf 1958091) (lf 936836692819181580) (lf 1958091) (lf 1958091))) (node (node (lf 13624270987) (lf 3219847) (lf 7969822198936891752496) (lf 13624270987)) (node (lf 11879694480) (lf 1135009369000722476) (lf 11879694480) (lf 11879694480)) (node (lf 8781587041621250719886) (lf 9298185947122674466894) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056439) (lf 999900281875922958) (lf 2056439) (lf 2056439))) (node (node (lf 12147925139) (lf 1135002772669693998) (lf 1153035866433257532) (lf 12147925139)) (node (lf 94905178124558541550665770) (lf 837765195719196718) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 135804653068439) (lf 124804099964942) (lf 135804653068439) (lf 135804653068439)) (node (lf 1153060609606975724) (lf 1153049057888632852) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1335331) (lf 102262098051079) (lf 1335331) (lf 1335331)) (node (lf 1441185969646010416) (lf 981883682867068980) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 134705812644005) (lf 1022420481854636088) (lf 134705812644005) (lf 134705812644005)) (node (lf 3277079) (lf 87971265740826) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1105927) (lf 3539291) (lf 140751448309840) (lf 1105927)) (node (lf 90673421184014633310388236) (lf 139647037456496) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1679437) (lf 9298122885732774887482) (lf 1679437) (lf 1679437)) (node (lf 8389500973) (lf 1153018271025725452) (lf 8389500973) (lf 8389500973))) (node (node (lf 3154239499) (lf 95666437472300) (lf 882802290162434096) (lf 3154239499)) (node (lf 33538930286629) (lf 1144027563506122796) (lf 33538930286629) (lf 33538930286629)) (node (lf 941365585509941392) (lf 1135024762164019286) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8389566517) (lf 1153035863346249742) (lf 8389566517) (lf 8389566517))) (node (node (lf 1253401) (lf 98964972896308) (lf 1153035866970128452) (lf 1253401)) (node (lf 9224227823600260169882) (lf 9371972905825460846638) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 119311374549144) (lf 1022420479572934678) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304358756543) (lf 122056529330198) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88255274414891845003001860) (lf 112159246647372) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940559313576148996) (lf 918836583665713206) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108608413863) (lf 1022424880303865918) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408175) (lf 999917874867535898) (lf 3408175) (lf 3408175)))) (node (node (node (lf 598041) (lf 3359079) (lf 1153024869706203172) (lf 598041)) (node (lf 105015240155307) (lf 1135002771930857516) (lf 105015240155307) (lf 105015240155307)) (node (lf 130306155323589) (lf 1135009369001164858) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449731119) (lf 7674512145478718750734) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956877) (lf 125353251864620) (lf 999902483717783608) (lf 9731956877)) (node (lf 9002857885867424759972) (lf 125352379449388) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698569875) (lf 1135032458745413732) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 855771900063236116) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269787) (lf 113258757996598) (lf 1153040265822011472) (lf 1269787)) (node (lf 138551150198964) (lf 7527109350565335220276) (lf 138551150198964) (lf 138551150198964)) (node (lf 8389369947) (lf 138001461280830) (lf 8389369947) (lf 8389369947)) (node (lf 3227907) (lf 828744800982728726) (lf 3227907) (lf 3227907))) (node (node (lf 88859811120682653817520134) (lf 1135020364721520718) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821732469624815622) (lf 1026933971449659446) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454227529) (lf 1044943973456347206) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522871) (lf 828759099197292592) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 155659) (lf 3211591) (lf 855787294031331388) (lf 155659)) (node (lf 11879653543) (lf 1135026961925505114) (lf 11879653543) (lf 11879653543)) (node (lf 5973352521) (lf 1144040757645852726) (lf 5973352521) (lf 5973352521)) (node (lf 909387) (lf 999880490532110348) (lf 909387) (lf 909387))) (node (node (lf 1006739467) (lf 3391859) (lf 1153025969352065062) (lf 1006739467)) (node (lf 3288719401) (lf 7516635180) (lf 3288719401) (lf 3288719401)) (node (lf 122609573945543) (lf 9371972922318135263308) (lf 122609573945543) (lf 122609573945543)) (node (lf 974947) (lf 140748226936846) (lf 974947) (lf 974947))) (node (node (lf 12013723795) (lf 927837189810274350) (lf 1044936275599786040) (lf 12013723795)) (node (lf 3825639449) (lf 963865983540707374) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748167) (lf 1022425976460066828) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056379) (lf 8560136008302017871892) (lf 2056379) (lf 2056379))) (node (node (lf 103364831690892) (lf 927843786880041018) (lf 103364831690892) (lf 103364831690892)) (node (lf 8523341871) (lf 8486430114392524308532) (lf 8523341871) (lf 8523341871)) (node (lf 1876195) (lf 1022418281623388198) (lf 1876195) (lf 1876195)) (node (lf 3326221) (lf 1153035863883120662) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335443) (lf 3408215) (lf 936856485370658884) (lf 1335443)) (node (lf 12550791339) (lf 126452897808486) (lf 12550791339) (lf 12550791339)) (node (lf 6107553867) (lf 7896134307331279798330) (lf 6107553867) (lf 6107553867)) (node (lf 2056395) (lf 6493992581253686394892) (lf 2056395) (lf 2056395))) (node (node (lf 1155085) (lf 3441021) (lf 1153022671488221232) (lf 1155085)) (node (lf 3691421747) (lf 981896874993221676) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 113257751642190) (lf 1712209) (lf 1712209)) (node (lf 2056419) (lf 8560136005003482988558) (lf 2056419) (lf 2056419))) (node (node (lf 1253525) (lf 98965106638900) (lf 140750105575484) (lf 1253525)) (node (lf 94905178124557991190806554) (lf 7600977388355065577518) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076798002144061571222) (lf 1022401787740766228) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1139548161054703804) (lf 8559982887014198624278) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 11476967587) (lf 1135009369605242938) (lf 11476967587) (lf 11476967587)) (node (lf 175925887434800) (lf 1026919679140855860) (lf 175925887434800) (lf 175925887434800)) (node (lf 8707908163813707907236) (lf 124806918537272) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227941) (lf 7010555466210603302938) (lf 3227941) (lf 3227941)))) (node (node (node (lf 581639) (lf 3408225) (lf 14899478620) (lf 581639)) (node (lf 1433647) (lf 139647037456504) (lf 1433647) (lf 1433647)) (node (lf 51132458688581) (lf 981886981401952314) (lf 51132458688581) (lf 51132458688581)) (node (lf 16980484301) (lf 1153022669072302092) (lf 16980484301) (lf 16980484301))) (node (node (lf 783705509597364358) (lf 98959536521223) (lf 936845485690978352) (lf 783705509597364358)) (node (lf 33538661720085) (lf 117655261069356) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728595) (lf 9298185953719744233562) (lf 1728595) (lf 1728595)) (node (lf 16980549813) (lf 1044913185855602702) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825410069) (lf 98964099989511) (lf 936857580318883910) (lf 3825410069)) (node (lf 8389107771) (lf 1144009971320356910) (lf 8389107771) (lf 8389107771)) (node (lf 12765696388745191309338) (lf 140752723296278) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 9445881521099734106334) (lf 7305658333195195957270) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 125906229469349) (lf 1135019265344110668) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907840311491) (lf 1026922976333217846) (lf 125907840311491) (lf 125907840311491)) (node (lf 8781695141208057757862) (lf 140754334236734) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3522863) (lf 792723705108496420) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1187975) (lf 3506535) (lf 1153035864822644772) (lf 1187975)) (node (lf 105015240155279) (lf 918833285130780716) (lf 105015240155279) (lf 105015240155279)) (node (lf 1062963875027697860) (lf 7896134317226884448332) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17114718415) (lf 7305586271203111387150) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805715085) (lf 7516553223) (lf 7305766438277950718008) (lf 10805715085)) (node (lf 9002857885867424645268) (lf 126451891093548) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564237461) (lf 1144040757645934694) (lf 14564237461) (lf 14564237461)) (node (lf 17114783959) (lf 87970863087636) (lf 17114783959) (lf 17114783959))) (node (node (lf 12550627467) (lf 119855827861558) (lf 1044957173300133968) (lf 12550627467)) (node (lf 516155) (lf 8412553066105004310580) (lf 516155) (lf 516155)) (node (lf 122610245099727) (lf 124809066578008) (lf 122610245099727) (lf 122610245099727)) (node (lf 3449251) (lf 999902481436082198) (lf 3449251) (lf 3449251))) (node (node (lf 8486285992611741450374) (lf 981902375571374166) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127007486173379) (lf 1026938369496236086) (lf 127007486173379) (lf 127007486173379)) (node (lf 66528037642313) (lf 1044959922079203408) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440955) (lf 936845490254381104) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548883) (lf 3375437) (lf 122058408460348) (lf 548883)) (node (lf 12416524453) (lf 1035953267681312868) (lf 12416524453) (lf 12416524453)) (node (lf 14027399367) (lf 138546787582006) (lf 14027399367) (lf 14027399367)) (node (lf 109412288176133264657432618) (lf 7674521151578461880332) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1812062219) (lf 3375481) (lf 8560226090190170095654) (lf 1812062219)) (node (lf 7583703085) (lf 918836583665713196) (lf 7583703085) (lf 7583703085)) (node (lf 122609573945487) (lf 1144026463994773580) (lf 122609573945487) (lf 122609573945487)) (node (lf 811059) (lf 7674638246268285353998) (lf 811059) (lf 811059))) (node (node (lf 7748434236364146507923) (lf 1026916381612605486) (lf 1153049060304551992) (lf 7748434236364146507923)) (node (lf 94300641405253634983526424) (lf 95665565122606) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 122610110881943) (lf 1044959917515800588) (lf 122610110881943) (lf 122610110881943)) (node (lf 14020088513050675347548) (lf 7674728321559367811092) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 4228079639) (lf 981886982408585274) (lf 4228079639) (lf 4228079639)) (node (lf 17047216314) (lf 9371873829932193398836) (lf 17047216314) (lf 17047216314)) (node (lf 1876069) (lf 1022431475763118118) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 1044917583902113814) (lf 3178773) (lf 3178773)))) (node (node (node (lf 106501) (lf 3211609) (lf 936857584882286662) (lf 106501)) (node (lf 837765199679471754) (lf 1144040758115811430) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14698520779) (lf 927843785336537146) (lf 14698520779) (lf 14698520779)) (node (lf 7584194661) (lf 999889286625263628) (lf 7584194661) (lf 7584194661))) (node (node (lf 9887797121270128132100) (lf 3359103) (lf 999902483180912688) (lf 9887797121270128132100)) (node (lf 12550840499) (lf 1135019264605519916) (lf 12550840499) (lf 12550840499)) (node (lf 5436448841) (lf 981902374564741206) (lf 5436448841) (lf 5436448841)) (node (lf 1859763) (lf 7674728318260832927758) (lf 1859763) (lf 1859763))) (node (node (lf 5838675991) (lf 918833289090400308) (lf 936853182272372798) (lf 5838675991)) (node (lf 103916399648923) (lf 8486430111093989425198) (lf 103916399648923) (lf 103916399648923)) (node (lf 1777753) (lf 1022420479438716948) (lf 1777753) (lf 1777753)) (node (lf 1720444884832141374) (lf 792721505414152214) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 12013887651) (lf 927853682484691020) (lf 12013887651) (lf 12013887651)) (node (lf 13624713411) (lf 1035926878395613236) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 1022421581634715708) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211559) (lf 999900282681229338) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1630343) (lf 3514795) (lf 140753058922600) (lf 1630343)) (node (lf 34637904994319) (lf 95661135872044) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535388872717) (lf 1026922977675739194) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523751535) (lf 8560145011103226118156) (lf 8523751535) (lf 8523751535))) (node (node (lf 927837190347636870) (lf 102263641554988) (lf 1153040263674527792) (lf 927837190347636870)) (node (lf 93091568025198314593222676) (lf 1026940568519524396) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761491) (lf 119854821408858) (lf 1761491) (lf 1761491)) (node (lf 2023543) (lf 720658413683654676) (lf 2023543) (lf 2023543))) (node (node (lf 10805780631) (lf 1144013270325116980) (lf 1153040265150922822) (lf 10805780631)) (node (lf 4094074925) (lf 927840484519755828) (lf 4094074925) (lf 4094074925)) (node (lf 122610245066907) (lf 1022420479841370138) (lf 122610245066907) (lf 122610245066907)) (node (lf 9408965512754617893054) (lf 6789194535126662774806) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1026919682161262724) (lf 963883579015348302) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15369609413) (lf 1135009369000722486) (lf 15369609413) (lf 15369609413)) (node (lf 62129454243941) (lf 124809469526084) (lf 62129454243941) (lf 62129454243941)) (node (lf 3424565) (lf 936838893184614436) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1187973) (lf 3391851) (lf 1153049058962374692) (lf 1187973)) (node (lf 96218744414351) (lf 1026919677798285356) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062962225558880396) (lf 927853681478058060) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856716849) (lf 720660612304289806) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14027071633) (lf 9060679724) (lf 1153025970560024632) (lf 14027071633)) (node (lf 34638307581975) (lf 138546787516460) (lf 34638307581975) (lf 34638307581975)) (node (lf 118761350267028) (lf 138546787582064) (lf 118761350267028) (lf 118761350267028)) (node (lf 13872496543863466164280) (lf 7674584206371291693076) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805797013) (lf 126452897726518) (lf 1044953867785830488) (lf 10805797013)) (node (lf 8523341879) (lf 9297996781644673400884) (lf 8523341879) (lf 8523341879)) (node (lf 1144036915530088654) (lf 17181728928) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3383707) (lf 855766398747000854) (lf 3383707) (lf 3383707))) (node (node (lf 1384489) (lf 117656804786262) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 1135024762163740726) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108541542600) (lf 1044959922616074328) (lf 128108541542600) (lf 128108541542600)) (node (lf 3350935) (lf 1044931881311469616) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 891817190561988670) (lf 1335429)) (node (lf 15637881001) (lf 125353252028516) (lf 15637881001) (lf 15637881001)) (node (lf 14564270277) (lf 7896125300132025040954) (lf 14564270277) (lf 14564270277)) (node (lf 1941707) (lf 828750301762093068) (lf 1941707) (lf 1941707))) (node (node (lf 11476770955) (lf 3473785) (lf 140748629180454) (lf 11476770955)) (node (lf 91882494582086001678942224) (lf 1026922976333217836) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122609439662223) (lf 8412697195586731589710) (lf 122609439662223) (lf 122609439662223)) (node (lf 2056437) (lf 1153018271159943182) (lf 2056437) (lf 2056437))) (node (node (lf 10182836929063844724740) (lf 95666572230702) (lf 1153029269363392572) (lf 10182836929063844724740)) (node (lf 101716906541208) (lf 7896044228741662457902) (lf 101716906541208) (lf 101716906541208)) (node (lf 122609976631495) (lf 1022421578547707918) (lf 122609976631495) (lf 122609976631495)) (node (lf 114852565098911132447113276) (lf 1153040261795479572) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 157234323734542) (lf 1035930175722176519) (lf 157234323734542) (lf 157234323734542)) (node (lf 4228358193) (lf 9298122882434240004148) (lf 4228358193) (lf 4228358193)) (node (lf 107598678076771388835266596) (lf 1022431476434206768) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293461) (lf 1153049058022850582) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1155205) (lf 3391835) (lf 140750777221190) (lf 1155205)) (node (lf 33538393350157) (lf 9060679792) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893197963) (lf 8412679170193105797178) (lf 13893197963) (lf 13893197963)) (node (lf 8389501029) (lf 7674638245168773726220) (lf 8389501029) (lf 8389501029))) (node (node (lf 918813498284261508) (lf 3473791) (lf 855780692398161968) (lf 918813498284261508)) (node (lf 12550824083) (lf 1035941170838618156) (lf 12550824083) (lf 12550824083)) (node (lf 101553901283135817486237712) (lf 9298194958719975735382) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389599349) (lf 1153030365788028942) (lf 8389599349) (lf 8389599349))) (node (node (lf 83573018345606) (lf 981883683873701940) (lf 140750239793214) (lf 83573018345606)) (node (lf 9224227824150620029098) (lf 8412697177994545545262) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8120901657) (lf 124804502618132) (lf 8120901657) (lf 8120901657)) (node (lf 141304358953183) (lf 891800697216483350) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 55528894275619) (lf 1026932874152804428) (lf 55528894275619) (lf 55528894275619)) (node (lf 1613893) (lf 1144013269855240244) (lf 1613893) (lf 1613893)) (node (lf 135805726957799) (lf 124807186972732) (lf 135805726957799) (lf 135805726957799)) (node (lf 3440941) (lf 7674701303260138422298) (lf 3440941) (lf 3440941)))) (node (node (node (lf 598021) (lf 3424613) (lf 7674674287159932289060) (lf 598021)) (node (lf 91277957943850287122169894) (lf 963865983540641836) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114897932) (lf 1035930176930496570) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449927759) (lf 1153035863212032012) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957263) (lf 113258757996588) (lf 1153049059767681072) (lf 5435957263)) (node (lf 103916265447573) (lf 1135026961187029036) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698602707) (lf 9298194966416557129828) (lf 14698602707) (lf 14698602707)) (node (lf 8121147447) (lf 738678309751390228) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563877013) (lf 102263641554998) (lf 140752388145222) (lf 14563877013)) (node (lf 12685107381) (lf 98963563135028) (lf 12685107381) (lf 12685107381)) (node (lf 1126021967331803290) (lf 124806382223408) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 17249059068) (lf 8560081966206000955414) (lf 17249059068) (lf 17249059068))) (node (node (lf 56628003266595) (lf 1035941173053407310) (lf 56628003266595) (lf 56628003266595)) (node (lf 56630687883331) (lf 1035940071326974006) (lf 56630687883331) (lf 56630687883331)) (node (lf 66528037642343) (lf 1022435875957178438) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408183) (lf 828753601639153702) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1253521) (lf 3285391) (lf 7010591501604692099110) (lf 1253521)) (node (lf 8781505959783715651750) (lf 1144013269854748716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12322920481182758551622) (lf 963882478497087564) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 13577312605488510795824) (lf 792721504877281294) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1543675923) (lf 139647037456428) (lf 891813887463702584) (lf 1543675923)) (node (lf 93696104730989123407757334) (lf 1144052852273938476) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134154915709076) (lf 1022398488668962828) (lf 134154915709076) (lf 134154915709076)) (node (lf 13872496542763149099064) (lf 7969786154746709934100) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12684845205) (lf 8053506055) (lf 17181687900) (lf 12684845205)) (node (lf 34638576148527) (lf 8043699249423435006004) (lf 34638576148527) (lf 34638576148527)) (node (lf 139652943757518) (lf 1022424878559035428) (lf 139652943757518) (lf 139652943757518)) (node (lf 3260681) (lf 7674728322658879438870) (lf 3260681) (lf 3260681))) (node (node (lf 7046766631) (lf 1026940570734198874) (lf 7046766631) (lf 7046766631)) (node (lf 1646665) (lf 119854821228598) (lf 1646665) (lf 1646665)) (node (lf 128108541313192) (lf 17181925598) (lf 128108541313192) (lf 128108541313192)) (node (lf 3473729) (lf 882806692772347960) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 548869) (lf 3260741) (lf 122058140024888) (lf 548869)) (node (lf 7046832169) (lf 119855828041818) (lf 7046832169) (lf 7046832169)) (node (lf 5436416069) (lf 1144039658134208566) (lf 5436416069) (lf 5436416069)) (node (lf 893003) (lf 720657313635139596) (lf 893003) (lf 893003))) (node (node (lf 1646761) (lf 3482023) (lf 1153024869840420902) (lf 1646761)) (node (lf 1450033) (lf 119852807667756) (lf 1450033) (lf 1450033)) (node (lf 114912858300615) (lf 8486529206778466173004) (lf 114912858300615) (lf 114912858300615)) (node (lf 958547) (lf 87970460434446) (lf 958547) (lf 958547))) (node (node (lf 12013707411) (lf 837765197128482862) (lf 1153035866164822072) (lf 12013707411)) (node (lf 3825655849) (lf 810743598491795502) (lf 3825655849) (lf 3825655849)) (node (lf 12618104419557713788950) (lf 1022420478901846028) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2072827) (lf 8560117993903508357140) (lf 2072827) (lf 2072827))) (node (node (lf 12684796045) (lf 139647037456438) (lf 12684796045) (lf 12684796045)) (node (lf 8523341883) (lf 9371864822732938641460) (lf 8523341883) (lf 8523341883)) (node (lf 23623041104) (lf 1044959919126413348) (lf 23623041104) (lf 23623041104)) (node (lf 3244301) (lf 936831192039817238) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204363) (lf 3244369) (lf 1044939577892864062) (lf 1204363)) (node (lf 3959808043) (lf 1144039658604183652) (lf 3959808043) (lf 3959808043)) (node (lf 1663051) (lf 918836586618650682) (lf 1663051) (lf 1663051)) (node (lf 1958059) (lf 87970326216716) (lf 1958059) (lf 1958059))) (node (node (lf 11476885643) (lf 3375485) (lf 828759094633889840) (lf 11476885643)) (node (lf 97318457376912) (lf 1144016568389681196) (lf 97318457376912) (lf 97318457376912)) (node (lf 8781650092566125297806) (lf 1035941171509903438) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2023651) (lf 8560117990604973473806) (lf 2023651) (lf 2023651))) (node (node (lf 1220755) (lf 1144009971790233646) (lf 999917877149237308) (lf 1220755)) (node (lf 94905178124558541550665754) (lf 837765196256067630) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135804116066455) (lf 1044959917650018318) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345131196) (lf 720660612841160726) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 2617548835) (lf 102263641997370) (lf 2617548835) (lf 2617548835)) (node (lf 175926021685304) (lf 9371927873127721943092) (lf 175926021685304) (lf 175926021685304)) (node (lf 128108474179749) (lf 1022421581366280248) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408159) (lf 122056529362970) (lf 3408159) (lf 3408159)))) (node (node (node (lf 122887) (lf 3244381) (lf 122060287508568) (lf 122887)) (node (lf 90673421238059478307651596) (lf 138547391594616) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388921925) (lf 8412697184591615311930) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315497005) (lf 7674674273965792755724) (lf 7315497005) (lf 7315497005))) (node (node (lf 5301985295) (lf 95666571690028) (lf 1153029268558086192) (lf 5301985295)) (node (lf 33538930286613) (lf 981902372551442476) (lf 33538930286613) (lf 33538930286613)) (node (lf 114912791199888) (lf 1144031961552978006) (lf 114912791199888) (lf 114912791199888)) (node (lf 7852564533) (lf 999917874062229518) (lf 7852564533) (lf 7852564533))) (node (node (lf 1677910037) (lf 98963563118599) (lf 140750642446404) (lf 1677910037)) (node (lf 1548349) (lf 1035923579323858990) (lf 1548349) (lf 1548349)) (node (lf 1794139) (lf 1022424877619511318) (lf 1794139) (lf 1794139)) (node (lf 140204310388959) (lf 1044923084547358742) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 88255274414894044026257412) (lf 112159112495180) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953940561512800755716) (lf 927843783054671926) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 135805189808295) (lf 1022431477373730878) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440943) (lf 1153040262198132762) (lf 3440943) (lf 3440943)))) (node (node (node (lf 598057) (lf 3408231) (lf 8560145024297365651492) (lf 598057)) (node (lf 97318524510351) (lf 1144009971319816236) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912724033677) (lf 1144016568390123578) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718439) (lf 1153002877996924942) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805715087) (lf 125353386082348) (lf 8560136028093227171896) (lf 10805715087)) (node (lf 9002857885867424759956) (lf 1135032458745249836) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564352197) (lf 1144039658134372452) (lf 14564352197) (lf 14564352197)) (node (lf 7986798647) (lf 882793497827508244) (lf 7986798647) (lf 7986798647))) (node (node (lf 6107389979) (lf 117656670355510) (lf 122059750080592) (lf 6107389979)) (node (lf 1564735) (lf 7600896326860307644468) (lf 1564735) (lf 1564735)) (node (lf 68725718605901) (lf 124807724400708) (lf 68725718605901) (lf 68725718605901)) (node (lf 3260675) (lf 8560117995003019984918) (lf 3260675) (lf 3260675))) (node (node (lf 88859811120685952419553286) (lf 1135020364855738446) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98531217821735768226848774) (lf 113257214492726) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454227497) (lf 140752723689542) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309881) (lf 846773497706807344) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 286731) (lf 3227975) (lf 936852087324147772) (lf 286731)) (node (lf 12416524455) (lf 1144034161046044762) (lf 12416524455) (lf 12416524455)) (node (lf 7047094345) (lf 8053981238) (lf 7047094345) (lf 7047094345)) (node (lf 909355) (lf 1153002877862707212) (lf 909355) (lf 909355))) (node (node (lf 1812045835) (lf 3424627) (lf 1153030367398641702) (lf 1812045835)) (node (lf 7583703087) (lf 8053506092) (lf 7583703087) (lf 7583703087)) (node (lf 131405666967751) (lf 1035940071998275660) (lf 131405666967751) (lf 131405666967751)) (node (lf 974931) (lf 1153011674090078222) (lf 974931) (lf 974931))) (node (node (lf 14161207443) (lf 963865986829303854) (lf 140749837140024) (lf 14161207443)) (node (lf 8120639541) (lf 1026916379263418414) (lf 8120639541) (lf 8120639541)) (node (lf 119311441748119) (lf 1022431474018287628) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072701) (lf 1153024868632461332) (lf 2072701) (lf 2072701))) (node (node (lf 103364428988556) (lf 963872583764852794) (lf 103364428988556) (lf 103364428988556)) (node (lf 140200551866543) (lf 927840486801653812) (lf 140200551866543) (lf 140200551866543)) (node (lf 1892579) (lf 1022420480646676518) (lf 1892579) (lf 1892579)) (node (lf 3162383) (lf 999917874599100438) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3424599) (lf 107762877694020) (lf 1597587)) (node (lf 11745452171) (lf 126452763656294) (lf 11745452171) (lf 11745452171)) (node (lf 6107521035) (lf 8043708259921224646714) (lf 6107521035) (lf 6107521035)) (node (lf 1663147) (lf 7231862344203410636812) (lf 1663147) (lf 1663147))) (node (node (lf 9887652990688889487364) (lf 3473789) (lf 7010609521500759752752) (lf 9887652990688889487364)) (node (lf 3959857203) (lf 1026932871938015276) (lf 3959857203) (lf 3959857203)) (node (lf 5436465229) (lf 1135020364117442638) (lf 5436465229) (lf 5436465229)) (node (lf 2056403) (lf 1153024868229808142) (lf 2056403) (lf 2056403))) (node (node (lf 12147957909) (lf 837768490630152199) (lf 140752388063292) (lf 12147957909)) (node (lf 105016045559987) (lf 7896125293534955274286) (lf 105016045559987) (lf 105016045559987)) (node (lf 9076770979996205891734) (lf 124805308383252) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089087) (lf 1153006177068728342) (lf 2089087) (lf 2089087))) (node (node (lf 12013838499) (lf 1135009369739460666) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 9298185932829023305780) (lf 4765294659) (lf 4765294659)) (node (lf 9003056068993060733092) (lf 1044959920468590648) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260709) (lf 7674638252865355120666) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1171591) (lf 3440993) (lf 127554087092316) (lf 1171591)) (node (lf 26941189349415) (lf 1144052852743716988) (lf 26941189349415) (lf 26941189349415)) (node (lf 42336231399437) (lf 9298140900131284402234) (lf 42336231399437) (lf 42336231399437)) (node (lf 138554371768524) (lf 7674692288364302270476) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 927820697673220230) (lf 98965106622508) (lf 8560226095687728234544) (lf 927820697673220230)) (node (lf 93091568025198314593337380) (lf 117655797940268) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107619411) (lf 9371972930014716657754) (lf 6107619411) (lf 6107619411)) (node (lf 2007269) (lf 140747018567694) (lf 2007269) (lf 2007269))) (node (node (lf 5972893717) (lf 98965107179572) (lf 999913479773749318) (lf 5972893717)) (node (lf 33539064504365) (lf 9372080992216517935150) (lf 33539064504365) (lf 33539064504365)) (node (lf 104576584816600607743361050) (lf 140754333909014) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 9445881521099734106302) (lf 7674593214670058078230) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 810740302977712260) (lf 1144026464464650316) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 15369543875) (lf 1035930175722176566) (lf 15369543875) (lf 15369543875)) (node (lf 9076843046387410583718) (lf 1022425980218163268) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309873) (lf 828752502127525924) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1253511) (lf 3539303) (lf 122056797290532) (lf 1253511)) (node (lf 131404458762415) (lf 927840484519739436) (lf 131404458762415) (lf 131404458762415)) (node (lf 936861435992506508) (lf 8043708269816829296716) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114718383) (lf 7674521152677973508110) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879456909) (lf 9060614188) (lf 7674701319752812838968) (lf 11879456909)) (node (lf 34638441930791) (lf 1135033558256893996) (lf 34638441930791) (lf 34638441930791)) (node (lf 16443449493) (lf 1135033558257041510) (lf 16443449493) (lf 16443449493)) (node (lf 16577781975) (lf 122056529313812) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111115) (lf 125353251864630) (lf 140752388227152) (lf 14698111115)) (node (lf 8523341883) (lf 8486340042399976734772) (lf 8523341883) (lf 8523341883)) (node (lf 140202699612375) (lf 15235022940) (lf 140202699612375) (lf 140202699612375)) (node (lf 3482023) (lf 8560136009401529499670) (lf 3482023) (lf 3482023))) (node (node (lf 1035920284480454790) (lf 1026938371710943318) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127008023044291) (lf 1035945568885194806) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642281) (lf 140751447810128) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473723) (lf 972874287273410608) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 1044938478381236284) (lf 77978150488493595035746308)) (node (lf 15637749925) (lf 125353251962980) (lf 15637749925) (lf 15637749925)) (node (lf 14564270279) (lf 139646433427510) (lf 14564270279) (lf 14564270279)) (node (lf 1958125) (lf 8559964867118130970636) (lf 1958125) (lf 1958125))) (node (node (lf 2885902347) (lf 3408249) (lf 1153035864956862502) (lf 2885902347)) (node (lf 62125695672337) (lf 927843783054671916) (lf 62125695672337) (lf 62125695672337)) (node (lf 131405666967695) (lf 1144026463994839116) (lf 131405666967695) (lf 131405666967695)) (node (lf 679987) (lf 7969786151448175050766) (lf 679987) (lf 679987))) (node (node (lf 1220629) (lf 1035923580733145134) (lf 7674701321951836094524) (lf 1220629)) (node (lf 101716906541208) (lf 1144009971319881774) (lf 101716906541208) (lf 101716906541208)) (node (lf 135804250415303) (lf 140752723214348) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020088513050675347516) (lf 936830092528189460) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 4228079631) (lf 1026922978548154426) (lf 4228079631) (lf 4228079631)) (node (lf 139650796044462) (lf 8043744285419708792884) (lf 139650796044462) (lf 139650796044462)) (node (lf 57731139018789) (lf 1022418282294476848) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195157) (lf 140747555438614) (lf 3195157) (lf 3195157)))) (node (node (node (lf 172037) (lf 3227993) (lf 108862389321798) (lf 172037)) (node (lf 24741897609229) (lf 1144040758250029158) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980235) (lf 927843785873408058) (lf 13758980235) (lf 13758980235)) (node (lf 8389533805) (lf 6494001588452941152268) (lf 8389533805) (lf 8389533805))) (node (node (lf 9887797121270329483268) (lf 3383707) (lf 8560136023695180660784) (lf 9887797121270329483268)) (node (lf 12148170915) (lf 1144026463994478636) (lf 12148170915) (lf 12148170915)) (node (lf 7583965261) (lf 1026938370838528086) (lf 7583965261) (lf 7583965261)) (node (lf 1728691) (lf 1153029266276384782) (lf 1728691) (lf 1728691))) (node (node (lf 5838659603) (lf 927840488210939956) (lf 1153035866567475262) (lf 5838659603)) (node (lf 105015911276715) (lf 927837188266770478) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901719) (lf 1022424877485293588) (lf 8120901719) (lf 8120901719)) (node (lf 1720444884832075838) (lf 828750302433181718) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 8338730055520019054755) (lf 963882479503720524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 9371981916323250487348) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 1022424880169648188) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309863) (lf 8560117997202043240474) (lf 3309863) (lf 3309863)))) (node (node (node (lf 204807) (lf 3539297) (lf 7674638258362913259556) (lf 204807)) (node (lf 25841409253391) (lf 837765192095219756) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132727140365) (lf 9298185936127558189114) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584211023) (lf 1153025967607234572) (lf 7584211023) (lf 7584211023))) (node (node (lf 1187857) (lf 112159112134700) (lf 122057602596912) (lf 1187857)) (node (lf 101716973740197) (lf 1035947767908483116) (lf 101716973740197) (lf 101716973740197)) (node (lf 1794259) (lf 1144034160576168026) (lf 1794259) (lf 1794259)) (node (lf 8523817079) (lf 6493929535256949604372) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416393367) (lf 1144013269854748679) (lf 122059078991942) (lf 12416393367)) (node (lf 8389107765) (lf 963869282075590708) (lf 8389107765) (lf 8389107765)) (node (lf 122610245001371) (lf 1022425977399590938) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249059068) (lf 7010555464011580047382) (lf 17249059068) (lf 17249059068))) (node (node (lf 1026919682362613892) (lf 981897977390645326) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8412634141899923931268) (lf 1144016568389681206) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755045) (lf 1044959921273897028) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473717) (lf 1044925284241702948) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1253509) (lf 3457387) (lf 6789194543922755797030) (lf 1253509)) (node (lf 105015105904783) (lf 98963563118636) (lf 105015105904783) (lf 105015105904783)) (node (lf 1062963875027648652) (lf 9298086866831360507980) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 62129454063665) (lf 6493947546356924235790) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14027202705) (lf 138547391594540) (lf 8560172056890246201400) (lf 14027202705)) (node (lf 93696104730989123407855654) (lf 139646433361964) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134154915823764) (lf 139646433427568) (lf 134154915823764) (lf 134154915823764)) (node (lf 13872496543863466033208) (lf 1153012774004375572) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10805797005) (lf 8926396470) (lf 140751984623704) (lf 10805797005)) (node (lf 516143) (lf 9371783757939645825076) (lf 516143) (lf 516143)) (node (lf 122610177982670) (lf 17181925536) (lf 122610177982670) (lf 122610177982670)) (node (lf 3178761) (lf 999903580947726358) (lf 3178761) (lf 3178761))) (node (node (lf 2751782949) (lf 117656804851798) (lf 2751782949) (lf 2751782949)) (node (lf 8486466154191170060422) (lf 1026940568519524406) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108541542568) (lf 140752723837016) (lf 128108541542568) (lf 128108541542568)) (node (lf 3375425) (lf 140749300826160) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 936853186835775550) (lf 1138823)) (node (lf 8560118009301034123428) (lf 125352379449351) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638012101) (lf 8043699252721969889338) (lf 15638012101) (lf 15638012101)) (node (lf 1941675) (lf 846764700271607820) (lf 1941675) (lf 1941675))) (node (node (lf 13624254603) (lf 3506553) (lf 1153049059096592422) (lf 13624254603)) (node (lf 97318457376912) (lf 1035930175722176556) (lf 97318457376912) (lf 97318457376912)) (node (lf 131406606491791) (lf 981897975981359182) (lf 131406606491791) (lf 131406606491791)) (node (lf 2007267) (lf 7010591488410552565774) (lf 2007267) (lf 2007267))) (node (node (lf 1243022085866012676) (lf 95666438078510) (lf 1153030368875036732) (lf 1243022085866012676)) (node (lf 12416516248) (lf 8043618181331607306286) (lf 12416516248) (lf 12416516248)) (node (lf 118211661586583) (lf 1022425976594284558) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224719085) (lf 140747421220884) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 157234323701774) (lf 1035930177937129530) (lf 157234323701774) (lf 157234323701774)) (node (lf 4228325425) (lf 9371909858729212428340) (lf 4228325425) (lf 4228325425)) (node (lf 130307766132933) (lf 124806381666352) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326229) (lf 828750302701617178) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1220741) (lf 3440987) (lf 114359947460688) (lf 1220741)) (node (lf 33538124849165) (lf 138547391594608) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698504387) (lf 8486466146488078221370) (lf 14698504387) (lf 14698504387)) (node (lf 7315693645) (lf 7969786150348663422988) (lf 7315693645) (lf 7315693645))) (node (node (lf 1171471) (lf 3506559) (lf 8560145030894435418160) (lf 1171471)) (node (lf 837768498751226002) (lf 113257214492716) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 114912858316945) (lf 117655798153302) (lf 114912858316945) (lf 114912858316945)) (node (lf 8121131109) (lf 936826793993306126) (lf 8121131109) (lf 8121131109))) (node (node (lf 963853893275631750) (lf 1026919680013271092) (lf 140752388079678) (lf 963853893275631750)) (node (lf 9224227824150620029082) (lf 981880383795314734) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12691900403601495359512) (lf 1044959918052671508) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141304358953151) (lf 936836693490270230) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 55528894341157) (lf 1026932874287022156) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530236715075) (lf 1135006070466347060) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407277777095) (lf 124809469460540) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457325) (lf 8560145018799807512602) (lf 3457325) (lf 3457325)))) (node (node (node (lf 204817) (lf 3457381) (lf 999900283352317988) (lf 204817)) (node (lf 91277957943850287122169870) (lf 981880382318559276) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912724082885) (lf 9298194943326812946490) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927727) (lf 140746884349964) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473613) (lf 119855693643820) (lf 7010609525898806263864) (lf 3288473613)) (node (lf 101716973625493) (lf 1144034160575987756) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134467) (lf 9371981942711529554020) (lf 14430134467) (lf 14430134467)) (node (lf 8523800679) (lf 792721505279934484) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416458905) (lf 112159112134710) (lf 1153049061244076102) (lf 12416458905)) (node (lf 139100906021045) (lf 98964100005940) (lf 139100906021045) (lf 139100906021045)) (node (lf 1126020317460381850) (lf 124806919094328) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2105598) (lf 1153018271696814102) (lf 2105598) (lf 2105598))) (node (node (lf 56628540203047) (lf 113258758275150) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687948871) (lf 112157702848566) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243913) (lf 124807858061382) (lf 62129454243913) (lf 62129454243913)) (node (lf 3424567) (lf 855775199403425830) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1384593) (lf 3375473) (lf 7674674288259443916838) (lf 1384593)) (node (lf 8781442908838841073806) (lf 102258474139692) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12322785372643846045710) (lf 9298122895628379537484) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 13577312605488242360368) (lf 828750301896310798) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1812111379) (lf 810743599364210734) (lf 999907981276004408) (lf 1812111379)) (node (lf 93696104730988573316399126) (lf 810743594062610478) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1761367) (lf 1022401787203895308) (lf 1761367) (lf 1761367)) (node (lf 1024123) (lf 792714904452071444) (lf 1024123) (lf 1024123))) (node (node (lf 12684845197) (lf 9060679734) (lf 140753058463836) (lf 12684845197)) (node (lf 4228341815) (lf 8412634130898297126964) (lf 4228341815) (lf 4228341815)) (node (lf 6241853521) (lf 1022425978070679588) (lf 6241853521) (lf 6241853521)) (node (lf 3293449) (lf 7674737329858134196246) (lf 3293449) (lf 3293449))) (node (node (lf 3288670245) (lf 1026940570868416602) (lf 3288670245) (lf 3288670245)) (node (lf 4899528773) (lf 1035953265466703926) (lf 4899528773) (lf 4899528773)) (node (lf 128108407095464) (lf 140753059471464) (lf 128108407095464) (lf 128108407095464)) (node (lf 3522881) (lf 891813892027105336) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90119) (lf 3342661) (lf 1044936279357980728) (lf 90119)) (node (lf 7046897705) (lf 119855693889626) (lf 7046897705) (lf 7046897705)) (node (lf 5973286981) (lf 126451354222646) (lf 5973286981) (lf 5973286981)) (node (lf 892971) (lf 6493920523659648335884) (lf 892971) (lf 892971))) (node (node (lf 7379454317793767374980) (lf 3539313) (lf 7674701309857208188966) (lf 7379454317793767374980)) (node (lf 3288719405) (lf 125351036895276) (lf 3288719405) (lf 3288719405)) (node (lf 122609573945547) (lf 1026932872743518284) (lf 122609573945547) (lf 122609573945547)) (node (lf 958515) (lf 122056529264654) (lf 958515) (lf 958515))) (node (node (lf 14161191059) (lf 837765197262700590) (lf 1153040264211398712) (lf 14161191059)) (node (lf 3825655833) (lf 9371756733043346669614) (lf 3825655833) (lf 3825655833)) (node (lf 12618104419007622332438) (lf 1022421578413490188) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2089211) (lf 1153022669609173012) (lf 2089211) (lf 2089211))) (node (node (lf 87971266199692) (lf 918836587491065914) (lf 87971266199692) (lf 87971266199692)) (node (lf 4228309039) (lf 8043708256622689763380) (lf 4228309039) (lf 4228309039)) (node (lf 827491) (lf 140752723410980) (lf 827491) (lf 827491)) (node (lf 3260685) (lf 999913476552523798) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335435) (lf 3342673) (lf 140750240350270) (lf 1335435)) (node (lf 3959775267) (lf 1144039658738401380) (lf 3959775267) (lf 3959775267)) (node (lf 5302231115) (lf 9298077849736501100602) (lf 5302231115) (lf 5302231115)) (node (lf 1859787) (lf 1044923083876270092) (lf 1859787) (lf 1859787))) (node (node (lf 13624369291) (lf 3391869) (lf 999900284157624368) (lf 13624369291)) (node (lf 11879645328) (lf 927853678659469356) (lf 11879645328) (lf 11879645328)) (node (lf 8781650092566125265038) (lf 1035941172046774350) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2023635) (lf 1153022669206519822) (lf 2023635) (lf 2023635))) (node (node (lf 12147925139) (lf 1144009971924451374) (lf 1153040264479834172) (lf 12147925139)) (node (lf 94905178124558541550600218) (lf 9297996778346138517550) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076798002144061571270) (lf 140752723230734) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153060609606975676) (lf 6493947550754970746902) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3422855203) (lf 102263507845178) (lf 3422855203) (lf 3422855203)) (node (lf 175926021685296) (lf 8486529193584326639668) (lf 175926021685296) (lf 175926021685296)) (node (lf 9003074085041039229124) (lf 1022424879901212728) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3490079) (lf 140748227035162) (lf 3490079) (lf 3490079)))) (node (node (node (lf 188423) (lf 3318163) (lf 1044953871544025176) (lf 188423)) (node (lf 90673421238057828838834188) (lf 138547525812344) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132727140427) (lf 8486484160886587736122) (lf 51132727140427) (lf 51132727140427)) (node (lf 16980484325) (lf 999900281741705228) (lf 16980484325) (lf 16980484325))) (node (node (lf 81605370723237347941498886) (lf 98959536521221) (lf 1153030368069730352) (lf 81605370723237347941498886)) (node (lf 31339638464533) (lf 1026938369496236076) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912791167120) (lf 1026940569324912730) (lf 114912791167120) (lf 114912791167120)) (node (lf 16980549861) (lf 1153040261392826382) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825410071) (lf 98965107114036) (lf 140752388128836) (lf 3825410071)) (node (lf 4094124085) (lf 95665565597742) (lf 4094124085) (lf 4094124085)) (node (lf 12765696388745191374922) (lf 1022425977131155478) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 140204310257855) (lf 140748227002390) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 88255274414894044227608580) (lf 112159246712908) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13490495683) (lf 963872580610506806) (lf 13490495683) (lf 13490495683)) (node (lf 9076870068535266394310) (lf 1044959920871243838) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457327) (lf 140747823874074) (lf 3457327) (lf 3457327)))) (node (node (node (lf 79791760605869320014184452) (lf 3424615) (lf 1153025969217847332) (lf 79791760605869320014184452)) (node (lf 105015240155303) (lf 98959670804524) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306155323533) (lf 1135009369001230394) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911055) (lf 720658413281001486) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456911) (lf 126452897726508) (lf 1153024871048380472) (lf 11879456911)) (node (lf 9002839869819446395028) (lf 1144039658134208556) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564352149) (lf 126451891175526) (lf 14564352149) (lf 14564352149)) (node (lf 7986667575) (lf 891800697082265620) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627475) (lf 117656804573238) (lf 1044949469739319376) (lf 12550627475)) (node (lf 4228341815) (lf 7896044232040197341236) (lf 4228341815) (lf 4228341815)) (node (lf 8389369933) (lf 124807858618438) (lf 8389369933) (lf 8389369933)) (node (lf 3326211) (lf 1153022669743390742) (lf 3326211) (lf 3326211))) (node (node (lf 127005338427555) (lf 1144027564110495822) (lf 127005338427555) (lf 127005338427555)) (node (lf 127008023060679) (lf 113257751363638) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500738633) (lf 1022435876628267088) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359035) (lf 855780696961564720) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548875) (lf 3260743) (lf 972880884343177276) (lf 548875)) (node (lf 15637749927) (lf 1144034161180262490) (lf 15637749927) (lf 15637749927)) (node (lf 7047159881) (lf 138546787516470) (lf 7047159881) (lf 7047159881)) (node (lf 811051) (lf 720658413146783756) (lf 811051) (lf 811051))) (node (node (lf 2885787659) (lf 3539315) (lf 936839988132839462) (lf 2885787659)) (node (lf 3288703017) (lf 138546787041324) (lf 3288703017) (lf 3288703017)) (node (lf 114912858267791) (lf 1035940072535146572) (lf 114912858267791) (lf 114912858267791)) (node (lf 974899) (lf 1153012773601722382) (lf 974899) (lf 974899))) (node (node (lf 12013756563) (lf 981880385338818606) (lf 1044957171689521208) (lf 12013756563)) (node (lf 8120639529) (lf 1035923578652377134) (lf 8120639529) (lf 8120639529)) (node (lf 122610110881991) (lf 124803965747212) (lf 122610110881991) (lf 122610110881991)) (node (lf 68727329366109) (lf 8560145015501272629268) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 103364831641740) (lf 963872583899070522) (lf 103364831641740) (lf 103364831641740)) (node (lf 12819316910) (lf 927840487338524724) (lf 12819316910) (lf 12819316910)) (node (lf 1859779) (lf 1022421580158320678) (lf 1859779) (lf 1859779)) (node (lf 3211535) (lf 1153040261929697302) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597603) (lf 3473751) (lf 1044942876427747396) (lf 1597603)) (node (lf 12550758563) (lf 126452897874022) (lf 12550758563) (lf 12550758563)) (node (lf 13893214411) (lf 8412643141396086767674) (lf 13893214411) (lf 13893214411)) (node (lf 9224444023323630321834) (lf 7674584201973245181964) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9887797105876965343236) (lf 3506557) (lf 7674692308155511570480) (lf 9887797105876965343236)) (node (lf 3557187603) (lf 112157702848556) (lf 3557187603) (lf 3557187603)) (node (lf 62127843434573) (lf 1144027563506466894) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056371) (lf 7674701296663068655630) (lf 2056371) (lf 2056371))) (node (node (lf 1482901) (lf 837768495797583924) (lf 1153049060572987452) (lf 1482901)) (node (lf 105016045559979) (lf 918829989012013102) (lf 105016045559979) (lf 105016045559979)) (node (lf 9076798002144061472918) (lf 1022407285298987028) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1720444884832141422) (lf 738678309885607958) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 11476983971) (lf 1144016568860000314) (lf 11476983971) (lf 11476983971)) (node (lf 5570601027) (lf 9371972909123995729972) (lf 5570601027) (lf 5570601027)) (node (lf 9003074083391570215076) (lf 1130531062167699512) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309861) (lf 1153018271965249562) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1237127) (lf 3473761) (lf 17181179996) (lf 1237127)) (node (lf 34637904994343) (lf 1144052852877934716) (lf 34637904994343) (lf 34637904994343)) (node (lf 51132458688525) (lf 8486529196882861523002) (lf 51132458688525) (lf 51132458688525)) (node (lf 1957999) (lf 8560136003903971360780) (lf 1957999) (lf 1957999))) (node (node (lf 7600842263877932630150) (lf 102258474057733) (lf 1153035865627951152) (lf 7600842263877932630150)) (node (lf 93091568025198314593337364) (lf 1135024762163740716) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839151123) (lf 1035947768579670106) (lf 5839151123) (lf 5839151123)) (node (lf 16443547829) (lf 140752387686414) (lf 16443547829) (lf 16443547829))) (node (node (lf 5973155865) (lf 1135006071070359604) (lf 1153035867104346182) (lf 5973155865)) (node (lf 68723570860085) (lf 837768490630168628) (lf 68723570860085) (lf 68723570860085)) (node (lf 12765696388194831515674) (lf 124805308432410) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9445881521099733975230) (lf 8560036930209727168534) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1026913085091496068) (lf 1144026464598868044) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13758963909) (lf 102262098051126) (lf 13758963909) (lf 13758963909)) (node (lf 9076870067985174806694) (lf 1022431477776384068) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375413) (lf 846766900637040676) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1384583) (lf 3260777) (lf 140748494962724) (lf 1384583)) (node (lf 131403519221903) (lf 963869282075574316) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707800064226900869260) (lf 8412643151291691417676) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040714415) (lf 999881590177972238) (lf 16040714415) (lf 16040714415))) (node (node (lf 14026940557) (lf 8926461996) (lf 855785090444673080) (lf 14026940557)) (node (lf 34638441930775) (lf 1144040757645852716) (lf 34638441930775) (lf 34638441930775)) (node (lf 16443285653) (lf 1144040757646000230) (lf 16443285653) (lf 16443285653)) (node (lf 66527500640313) (lf 1044923084413141012) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698373275) (lf 125353386082358) (lf 1153049061915164752) (lf 14698373275)) (node (lf 4228309039) (lf 837768494254080052) (lf 4228309039) (lf 4228309039)) (node (lf 140202699612367) (lf 15235530912) (lf 140202699612367) (lf 140202699612367)) (node (lf 3514795) (lf 1153024868766679062) (lf 3514795) (lf 3514795))) (node (node (lf 1035923583082487942) (lf 1035945571099918422) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127008023109831) (lf 117655261069366) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751456828358694338600) (lf 140752723771472) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3506491) (lf 96767761416240) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 140750106132540) (lf 1138821)) (node (lf 12416589993) (lf 125351842578439) (lf 12416589993) (lf 12416589993)) (node (lf 15638012103) (lf 1144052852273938486) (lf 15638012103) (lf 15638012103)) (node (lf 1941731) (lf 738678309214519308) (lf 1941731) (lf 1941731))) (node (node (lf 9597722763) (lf 3424633) (lf 1153040263003439142) (lf 9597722763)) (node (lf 7583703081) (lf 963872580610506796) (lf 7583703081) (lf 7583703081)) (node (lf 122609439695047) (lf 9372081008709192351820) (lf 122609439695047) (lf 122609439695047)) (node (lf 111830139851395718072385586) (lf 792711605917188110) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10182836929063844724740) (lf 1035923580867362862) (lf 855787289467928636) (lf 10182836929063844724740)) (node (lf 12416614568) (lf 7527109347266800336942) (lf 12416614568) (lf 12416614568)) (node (lf 119311441649815) (lf 124805308334094) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088513050675216444) (lf 8560226080294565445652) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 4228046863) (lf 1026922978682372154) (lf 4228046863) (lf 4228046863)) (node (lf 17047216302) (lf 963869283820683316) (lf 17047216302) (lf 17047216302)) (node (lf 107598678076773038304280644) (lf 1022421580829409328) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227925) (lf 1044957169407819798) (lf 3227925) (lf 3227925)))) (node (node (node (lf 303109) (lf 3277145) (lf 122059079548998) (lf 303109)) (node (lf 33538393350181) (lf 8926462064) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893198019) (lf 9298086856935755857978) (lf 13893198019) (lf 13893198019)) (node (lf 7584194637) (lf 8560036924712169029644) (lf 7584194637) (lf 7584194637))) (node (node (lf 13758472331) (lf 3408255) (lf 1153024870511509552) (lf 13758472331)) (node (lf 12148170899) (lf 981897974504865836) (lf 12148170899) (lf 12148170899)) (node (lf 7583965257) (lf 9371972927815693402198) (lf 7583965257) (lf 7583965257)) (node (lf 9224480056518695862450) (lf 7674737325460087685134) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5838921751) (lf 927840488345157684) (lf 999917877283455038) (lf 5838921751)) (node (lf 105015911276699) (lf 963865985285799982) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426882121) (lf 1022425976996937748) (lf 66526426882121) (lf 66526426882121)) (node (lf 14093884496544902529086) (lf 855771900197453846) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1351717) (lf 981896877879017548) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 98964100481076) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 1022425979681292348) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375405) (lf 1153022670011826202) (lf 3375405) (lf 3375405)))) (node (node (node (lf 335879) (lf 3375461) (lf 8560081973902582349860) (lf 335879)) (node (lf 34637770711055) (lf 918829986595848236) (lf 34637770711055) (lf 34637770711055)) (node (lf 51132458639373) (lf 9371972912422530613306) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584210991) (lf 1153029266142167052) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140973581) (lf 112159246352428) (lf 140749300269104) (lf 1140973581)) (node (lf 103915996995749) (lf 119854284357676) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728707) (lf 1135026961187274842) (lf 1728707) (lf 1728707)) (node (lf 8121147495) (lf 8559964871516177481748) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563877015) (lf 1144013270459334708) (lf 1044943972181180486) (lf 14563877015)) (node (lf 8389107757) (lf 981883680853508148) (lf 8389107757) (lf 8389107757)) (node (lf 1126021967331868874) (lf 124805576917028) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 17249059068) (lf 7674638250666331865110) (lf 17249059068) (lf 17249059068))) (node (node (lf 1368103) (lf 981897977524863054) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 963882476215304246) (lf 1630279) (lf 1630279)) (node (lf 57731273498697) (lf 140752723673156) (lf 57731273498697) (lf 57731273498697)) (node (lf 3522869) (lf 140748495519780) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1384581) (lf 3506539) (lf 8560081975002093977638) (lf 1384581)) (node (lf 105015105872015) (lf 98964099989548) (lf 105015105872015) (lf 105015105872015)) (node (lf 1695823) (lf 8486466156383682871372) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510992464) (lf 7674539167076483022862) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7674638256168252850316) (lf 138547525812268) (lf 1153029269094957112) (lf 7674638256168252850316)) (node (lf 93696104730989123407855638) (lf 138546787581996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098997070428668052) (lf 1144052852273938544) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 113643491687329514818043960) (lf 6789194534027151147028) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12684894363) (lf 9060614198) (lf 140752388292696) (lf 12684894363)) (node (lf 8523341871) (lf 7600977391653600460852) (lf 8523341871) (lf 8523341871)) (node (lf 139652943790294) (lf 1022418281489170468) (lf 139652943790294) (lf 139652943790294)) (node (lf 3211529) (lf 8560145016600784257046) (lf 3211529) (lf 3211529))) (node (node (lf 3288670247) (lf 1135024762902249558) (lf 3288670247) (lf 3288670247)) (node (lf 8486466157489772093574) (lf 1035947767908483126) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1049465172316979368) (lf 127558583386204) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3408193) (lf 846777895753318456) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3539279) (lf 972881983854805054) (lf 1204359)) (node (lf 1400875) (lf 125353386246244) (lf 1400875) (lf 1400875)) (node (lf 14564335817) (lf 8412634134196832010298) (lf 14564335817) (lf 14564335817)) (node (lf 1958115) (lf 855771899526365196) (lf 1958115) (lf 1958115))) (node (node (lf 10403045515) (lf 3539321) (lf 7010591507102250238000) (lf 10403045515)) (node (lf 11879694504) (lf 102262098051116) (lf 11879694504) (lf 11879694504)) (node (lf 8781650092566125297862) (lf 9298140911126400680014) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007251) (lf 7674674275065304383502) (lf 2007251) (lf 2007251))) (node (node (lf 1243022086067363844) (lf 95666572296238) (lf 936852082760745020) (lf 1243022086067363844)) (node (lf 101716906541208) (lf 8412553062806469427246) (lf 101716906541208) (lf 101716906541208)) (node (lf 135804653068487) (lf 936826794463068174) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304224719037) (lf 1044957169273602068) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1288063580033433614) (lf 102262098051077) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 4094107697) (lf 8412697181293080428596) (lf 4094107697) (lf 4094107697)) (node (lf 130307766132901) (lf 1044959919931719728) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162391) (lf 855771900465889306) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1351813) (lf 3473755) (lf 122059750637648) (lf 1351813)) (node (lf 90671650296583557193433100) (lf 138547525812336) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14698504331) (lf 963872582355566650) (lf 14698504331) (lf 14698504331)) (node (lf 7315693613) (lf 792710506405560332) (lf 7315693613) (lf 7315693613))) (node (node (lf 3154255887) (lf 3539327) (lf 1153025970023153712) (lf 3154255887)) (node (lf 1482805) (lf 113257751363628) (lf 1482805) (lf 1482805)) (node (lf 114912791199944) (lf 1135024762163953750) (lf 114912791199944) (lf 114912791199944)) (node (lf 8121131061) (lf 999913476015652878) (lf 8121131061) (lf 8121131061))) (node (node (lf 117657945956486) (lf 1026919677798285319) (lf 1153049060707205182) (lf 117657945956486)) (node (lf 9224227824150619963546) (lf 981880384332185646) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564384969) (lf 1130531059751780372) (lf 14564384969) (lf 14564384969)) (node (lf 141304358887647) (lf 972865490509299734) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88253503491431971867082756) (lf 1035940073541779532) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55530505183301) (lf 1144013269855305780) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777063) (lf 1044959920737026108) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522861) (lf 999913476820959258) (lf 3522861) (lf 3522861)))) (node (node (node (lf 335889) (lf 3506533) (lf 1153022670682914852) (lf 335889)) (node (lf 91277957943850287122137102) (lf 1026916379263352876) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912724082829) (lf 9371981919621785370682) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735119) (lf 1153049057351761932) (lf 8523735119) (lf 8523735119))) (node (node (lf 5435957261) (lf 119855827861548) (lf 7674692312553558081592) (lf 5435957261)) (node (lf 103915996881045) (lf 1035953265466703916) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134419) (lf 125352379547748) (lf 14430134419) (lf 14430134419)) (node (lf 8523800663) (lf 828750302298963988) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563942553) (lf 112159246352438) (lf 972891874896052304) (lf 14563942553)) (node (lf 16980091067) (lf 1135006070465806388) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956382669815962) (lf 124807187529788) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105596) (lf 7010591492808599076886) (lf 2105596) (lf 2105596))) (node (node (lf 88858040197222780681601030) (lf 113258624122958) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98530627489893313900199942) (lf 112158239719478) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243881) (lf 124809469542470) (lf 62129454243881) (lf 62129454243881)) (node (lf 3473719) (lf 936839992696242214) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1646737) (lf 3408241) (lf 8560118003799113007142) (lf 1646737)) (node (lf 8781505959783715651726) (lf 112155286749228) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322920481182758551566) (lf 9371909871923351961676) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13577312604388730732592) (lf 855771899660582926) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1812127763) (lf 810743599498428462) (lf 936849883737489464) (lf 1812127763)) (node (lf 1515577) (lf 6862999539014284247086) (lf 1515577) (lf 1515577)) (node (lf 48934106587159) (lf 124805308317708) (lf 48934106587159) (lf 48934106587159)) (node (lf 1040507) (lf 8560081965106489327636) (lf 1040507) (lf 1040507))) (node (node (lf 10805747853) (lf 138547391594550) (lf 140753059430504) (lf 10805747853)) (node (lf 69823216705591) (lf 918833287546896436) (lf 69823216705591) (lf 69823216705591)) (node (lf 193520221225040) (lf 1022431475628900388) (lf 193520221225040) (lf 193520221225040)) (node (lf 3326217) (lf 999907978994302998) (lf 3326217) (lf 3326217))) (node (node (lf 3825541157) (lf 1035947769988956250) (lf 3825541157) (lf 3825541157)) (node (lf 5436416071) (lf 125351842578486) (lf 5436416071) (lf 5436416071)) (node (lf 909421) (lf 140754334580840) (lf 909421) (lf 909421)) (node (lf 3547567) (lf 936849888300892216) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548871) (lf 3162439) (lf 140749837697080) (lf 548871)) (node (lf 11342766245) (lf 119855828107354) (lf 11342766245) (lf 11342766245)) (node (lf 7047028805) (lf 126451891093558) (lf 7047028805) (lf 7047028805)) (node (lf 909411) (lf 7674512144379207122956) (lf 909411) (lf 909411))) (node (node (lf 1138699) (lf 3359091) (lf 8560145025396877279270) (lf 1138699)) (node (lf 62125695688749) (lf 126450682740780) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912858300559) (lf 1026932873280389196) (lf 114912858300559) (lf 114912858300559)) (node (lf 1007735) (lf 1044923084010487822) (lf 1007735) (lf 1007735))) (node (node (lf 10403111059) (lf 918829990555516974) (lf 122058139467832) (lf 10403111059)) (node (lf 8120639543) (lf 837765192095285294) (lf 8120639543) (lf 8120639543)) (node (lf 122610110882003) (lf 1022424876948422668) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056411) (lf 7674692292762348781588) (lf 2056411) (lf 2056411))) (node (node (lf 103364831690900) (lf 918836587625283642) (lf 103364831690900) (lf 103364831690900)) (node (lf 8523341879) (lf 8412643138097551884340) (lf 8523341879) (lf 8523341879)) (node (lf 843875) (lf 1022413883576811558) (lf 843875) (lf 843875)) (node (lf 3293453) (lf 8560226081394077073430) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597579) (lf 3359063) (lf 891820489096872004) (lf 1597579)) (node (lf 11745452195) (lf 126451354222599) (lf 11745452195) (lf 11745452195)) (node (lf 6107537483) (lf 9371864826031473524794) (lf 6107537483) (lf 6107537483)) (node (lf 1859755) (lf 140748226920460) (lf 1859755) (lf 1859755))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 8560118009296671146032) (lf 7453250302387237781643)) (node (lf 1466419) (lf 963882476215304236) (lf 1466419) (lf 1466419)) (node (lf 8781650092016033906830) (lf 9298194954321929224270) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023603) (lf 7674692289463813898254) (lf 2023603) (lf 2023603))) (node (node (lf 12147957909) (lf 98964972421172) (lf 122058407903292) (lf 12147957909)) (node (lf 94905178115550791936065562) (lf 9371783754641110941742) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8191327264458147414166) (lf 140754333843470) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153060609606910140) (lf 7674539171474529533974) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 11208532131) (lf 102263642062906) (lf 11208532131) (lf 11208532131)) (node (lf 175926021652528) (lf 1026919678603984948) (lf 175926021652528) (lf 175926021652528)) (node (lf 9003074085041039229092) (lf 1022431476971077688) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178789) (lf 8560036932408750424090) (lf 3178789) (lf 3178789)))) (node (node (node (lf 319495) (lf 3375457) (lf 140751985180760) (lf 319495)) (node (lf 90673421238059478307602444) (lf 139646903238776) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388921869) (lf 981886980865081402) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676941) (lf 8560117989505461846028) (lf 15906676941) (lf 15906676941))) (node (node (lf 113811198697611) (lf 98964972404780) (lf 7969930285327948841008) (lf 113811198697611)) (node (lf 64325255864357) (lf 1035945568885194796) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912656949392) (lf 1026940569861783642) (lf 114912656949392) (lf 114912656949392)) (node (lf 2072821) (lf 122055320895502) (lf 2072821) (lf 2072821))) (node (node (lf 5972893719) (lf 98964972961844) (lf 1153049061109858372) (lf 5972893719)) (node (lf 4094124077) (lf 1135002771931398190) (lf 4094124077) (lf 4094124077)) (node (lf 12765696388745191374874) (lf 1022431474689376278) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 140203773386943) (lf 6494001593950499291158) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 125906229436579) (lf 1135019265209892940) (lf 125906229436579) (lf 125906229436579)) (node (lf 13758931139) (lf 981886979388424246) (lf 13758931139) (lf 13758931139)) (node (lf 9076870068535266394278) (lf 140752723623998) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506479) (lf 1153049058291286042) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1106053) (lf 3457383) (lf 8560226089090658467876) (lf 1106053)) (node (lf 97318524477583) (lf 837768490630152236) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886822541) (lf 1144016568390189114) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 6493929531958414721038) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026940559) (lf 8926396460) (lf 7231979461982978293816) (lf 14026940559)) (node (lf 9002857884217955877012) (lf 126451354222636) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443449541) (lf 1135033558256975974) (lf 16443449541) (lf 16443449541)) (node (lf 17114783975) (lf 936836693356052500) (lf 17114783975) (lf 17114783975))) (node (node (lf 14698111123) (lf 119855693643830) (lf 140751447752784) (lf 14698111123)) (node (lf 4228341807) (lf 8043618184630142189620) (lf 4228341807) (lf 4228341807)) (node (lf 1567320846287716428) (lf 124808529707088) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 3416479) (lf 7010609507207108591638) (lf 3416479) (lf 3416479))) (node (node (lf 783718705347707014) (lf 981902375437156438) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 118211393151171) (lf 981902372551442486) (lf 118211393151171) (lf 118211393151171)) (node (lf 66527500738601) (lf 114355853819984) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391803) (lf 882802294725836848) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286739) (lf 3342663) (lf 103364831182908) (lf 286739)) (node (lf 11879653541) (lf 1035953267547095140) (lf 11879653541) (lf 11879653541)) (node (lf 13490512069) (lf 139646433361974) (lf 13490512069) (lf 13490512069)) (node (lf 614443) (lf 6493929530858903093260) (lf 614443) (lf 614443))) (node (node (lf 5033271307) (lf 3252619) (lf 999913477626265638) (lf 5033271307)) (node (lf 3288702993) (lf 139646432886828) (lf 3288702993) (lf 3288702993)) (node (lf 131406606508239) (lf 112158240014412) (lf 131406606508239) (lf 131406606508239)) (node (lf 811091) (lf 7010555459613533536270) (lf 811091) (lf 811091))) (node (node (lf 14161240211) (lf 1026916381478387758) (lf 140752388030520) (lf 14161240211)) (node (lf 8120639513) (lf 95665028251694) (lf 8120639513) (lf 8120639513)) (node (lf 135804653084887) (lf 124809469067276) (lf 135804653084887) (lf 135804653084887)) (node (lf 68727329235005) (lf 1153025968144105492) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1812127759) (lf 981886982274367546) (lf 1812127759) (lf 1812127759)) (node (lf 139650796044462) (lf 9298086853637220974644) (lf 139650796044462) (lf 139650796044462)) (node (lf 1859747) (lf 1022424878693253158) (lf 1859747) (lf 1859747)) (node (lf 3244303) (lf 122055857766422) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 140750643003460) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 1135033558995271782) (lf 12550758539) (lf 12550758539)) (node (lf 13758980291) (lf 8486430117691059191866) (lf 13758980291) (lf 13758980291)) (node (lf 1941613) (lf 738667310877016076) (lf 1941613) (lf 1941613))) (node (node (lf 81000834017446539126980612) (lf 3539325) (lf 846773493143404592) (lf 81000834017446539126980612)) (node (lf 3959873587) (lf 112158239719468) (lf 3959873587) (lf 3959873587)) (node (lf 7583965263) (lf 981902374027870294) (lf 7583965263) (lf 7583965263)) (node (lf 1859795) (lf 1153025967741452302) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 918833288956182580) (lf 1153030369009254462) (lf 1237015)) (node (lf 105016045559963) (lf 8412643134799017001006) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076798001593970114710) (lf 1022418280415428628) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14093884496544902529086) (lf 747685509140365334) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12013854883) (lf 1144016568994218042) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 1035926877858742324) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 140752723574840) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 7010591495007622332442) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1368199) (lf 3490145) (lf 17181687968) (lf 1368199)) (node (lf 26941189316623) (lf 810743593928343596) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132727140421) (lf 1026922977138868282) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584211047) (lf 1153024868095590412) (lf 7584211047) (lf 7584211047))) (node (node (lf 927837190414786694) (lf 102263507337260) (lf 999917876343930928) (lf 927837190414786694)) (node (lf 93091568025196665124454420) (lf 1144031961552699436) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6107586579) (lf 9298194960918998990938) (lf 6107586579) (lf 6107586579)) (node (lf 2007221) (lf 1153049057485979662) (lf 2007221) (lf 2007221))) (node (node (lf 10268893333) (lf 1135006071204577332) (lf 999917877820325958) (lf 10268893333)) (node (lf 68723570860077) (lf 918833285130797108) (lf 68723570860077) (lf 68723570860077)) (node (lf 122610245066955) (lf 1022407285701640218) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445881521099197104318) (lf 1153012774138593302) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8412526037914533249156) (lf 963883578881130574) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840344261) (lf 102262634922038) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 124807723843652) (lf 1908841) (lf 1908841)) (node (lf 3391797) (lf 855774099891798052) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1646727) (lf 3359083) (lf 140752387866660) (lf 1646727)) (node (lf 105015105904807) (lf 981883680853491756) (lf 105015105904807) (lf 105015105904807)) (node (lf 1062963875027697804) (lf 8486430127586663841868) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 62129856913457) (lf 1153003977508569102) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11879587985) (lf 8053424135) (lf 8560145035292481929272) (lf 11879587985)) (node (lf 31339772698647) (lf 8053981228) (lf 31339772698647) (lf 31339772698647)) (node (lf 134154915823812) (lf 9372081023002843512934) (lf 134154915823812) (lf 134154915823812)) (node (lf 13872496543863466164312) (lf 140748226986004) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 981886983751221386) (lf 126450682740741) (lf 122060286951512) (lf 981886983751221386)) (node (lf 516151) (lf 837768494790950964) (lf 516151) (lf 516151)) (node (lf 140202699579599) (lf 127558583844968) (lf 140202699579599) (lf 140202699579599)) (node (lf 3547567) (lf 7674701301061115166742) (lf 3547567) (lf 3547567))) (node (node (lf 1035923583015338118) (lf 117656670568534) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7896134315035445444742) (lf 117655797940278) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608659657) (lf 140754334384208) (lf 128108608659657) (lf 128108608659657)) (node (lf 3522875) (lf 122057603153968) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3408207) (lf 882809991307231294) (lf 1204357)) (node (lf 15637815465) (lf 125353386180708) (lf 15637815465) (lf 15637815465)) (node (lf 14027399365) (lf 7600977394952135344186) (lf 14027399365) (lf 14027399365)) (node (lf 2056429) (lf 792721504743063564) (lf 2056429) (lf 2056429))) (node (node (lf 10403029131) (lf 3449251) (lf 1044926379995136038) (lf 10403029131)) (node (lf 7583703057) (lf 981886979388424236) (lf 7583703057) (lf 7583703057)) (node (lf 122609439694991) (lf 963883577471844430) (lf 122609439694991) (lf 122609439694991)) (node (lf 2023669) (lf 8560081961807954444302) (lf 2023669) (lf 2023669))) (node (node (lf 1243006692703223812) (lf 95666438012974) (lf 7674728343549600366652) (lf 1243006692703223812)) (node (lf 12416614552) (lf 7600896323561772761134) (lf 12416614552) (lf 12416614552)) (node (lf 135804250415255) (lf 1022408384407977998) (lf 135804250415255) (lf 135804250415255)) (node (lf 14020088513050138345532) (lf 1153035863748902932) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 157234323734550) (lf 1035930177802911802) (lf 157234323734550) (lf 157234323734550)) (node (lf 4228358201) (lf 963869284357554228) (lf 4228358201) (lf 4228358201)) (node (lf 107598678076773038304280612) (lf 1022424879364341808) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277077) (lf 140752387751958) (lf 3277077) (lf 3277077)))) (node (node (node (lf 565253) (lf 3359067) (lf 1044943975939375174) (lf 565253)) (node (lf 26941055082509) (lf 8053981191) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698537163) (lf 8043744288718243676218) (lf 14698537163) (lf 14698537163)) (node (lf 7584194605) (lf 7231916387398939181068) (lf 7584194605) (lf 7584194605))) (node (node (lf 13758505101) (lf 3441023) (lf 7969849220534656024624) (lf 13758505101)) (node (lf 12550824099) (lf 1026933971449659436) (lf 12550824099) (lf 12550824099)) (node (lf 7583965201) (lf 1035945569556414550) (lf 7583965201) (lf 7583965201)) (node (lf 2007157) (lf 999907978457432078) (lf 2007157) (lf 2007157))) (node (node (lf 84023517546404981246148614) (lf 981883683739484212) (lf 1153040264614051902) (lf 84023517546404981246148614)) (node (lf 105015911211163) (lf 963865985822670894) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901705) (lf 1022431474555158548) (lf 8120901705) (lf 8120901705)) (node (lf 141304358953199) (lf 882793497961725974) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 29140078338083) (lf 981896878013235276) (lf 29140078338083) (lf 29140078338083)) (node (lf 8338874188302428700867) (lf 1135006070466281524) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563297027211302) (lf 1022431477239513148) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3391789) (lf 1153024869035114522) (lf 3391789) (lf 3391789)))) (node (node (node (lf 598023) (lf 3391845) (lf 1153018272636338212) (lf 598023)) (node (lf 91276186993368266130636814) (lf 927837185984806956) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827939109294114947140) (lf 1035930176393625658) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735143) (lf 8560226075896518934540) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473615) (lf 113258623778860) (lf 140752387964976) (lf 3288473615)) (node (lf 103916265447589) (lf 119854821228588) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728659) (lf 1035953266674679908) (lf 1728659) (lf 1728659)) (node (lf 8121147479) (lf 1153006176934510612) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805780629) (lf 102263507337270) (lf 140750776664134) (lf 10805780629)) (node (lf 68723570810925) (lf 1026919677798301748) (lf 68723570810925) (lf 68723570810925)) (node (lf 1126021967331868826) (lf 124805711134758) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 17249059068) (lf 7969786155846221561878) (lf 17249059068) (lf 17249059068))) (node (node (lf 56628003282983) (lf 1026933973798649934) (lf 56628003282983) (lf 56628003282983)) (node (lf 56630687899719) (lf 1026932871938015286) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273498665) (lf 1022431477910601798) (lf 57731273498665) (lf 57731273498665)) (node (lf 3359031) (lf 792724804620124198) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1646725) (lf 3539307) (lf 1153018272770555942) (lf 1646725)) (node (lf 7010555477762724118670) (lf 1135006070465789996) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523106831) (lf 963882477960216652) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510992432) (lf 747685508603494414) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1204243) (lf 139646903238700) (lf 7674737348549831868472) (lf 1204243)) (node (lf 93696104703966975552176150) (lf 139646433427500) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134154513055892) (lf 1144052852273938552) (lf 134154513055892) (lf 134154513055892)) (node (lf 13872496543862660726840) (lf 7674638249566820237332) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10403094669) (lf 8926462006) (lf 1153049062452035672) (lf 10403094669)) (node (lf 1040447) (lf 7896125296833490157620) (lf 1040447) (lf 1040447)) (node (lf 139652943790286) (lf 1022420480512458788) (lf 139652943790286) (lf 139652943790286)) (node (lf 3227913) (lf 1153025968278323222) (lf 3227913) (lf 3227913))) (node (node (lf 3825541159) (lf 1144031962157006934) (lf 3825541159) (lf 3825541159)) (node (lf 8486466157489704943750) (lf 119854284357686) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1049465172316979368) (lf 17181728990) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3440961) (lf 855785095008075832) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335431) (lf 3178833) (lf 104464342810686) (lf 1335431)) (node (lf 3154485291) (lf 1135032459349426276) (lf 3154485291) (lf 3154485291)) (node (lf 15638077641) (lf 8486421110491804434490) (lf 15638077641) (lf 15638077641)) (node (lf 2056431) (lf 882793497290637324) (lf 2056431) (lf 2056431))) (node (node (lf 11476787339) (lf 3187075) (lf 7674674293757002055728) (lf 11476787339)) (node (lf 97318457376912) (lf 102262634922028) (lf 97318457376912) (lf 97318457376912)) (node (lf 8191291231262545068174) (lf 1026933972792016974) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007219) (lf 828740402936217614) (lf 2007219) (lf 2007219))) (node (node (lf 10268876947) (lf 1135002772535476270) (lf 8560226102284798001212) (lf 10268876947)) (node (lf 1531963) (lf 8486340039101441851438) (lf 1531963) (lf 1531963)) (node (lf 122609976533143) (lf 1022431474152505358) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304224653501) (lf 140752387735572) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10805772432) (lf 102263507779642) (lf 10805772432) (lf 10805772432)) (node (lf 1441185969646010416) (lf 981883682330198068) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 134705812644037) (lf 140752723509296) (lf 134705812644037) (lf 134705812644037)) (node (lf 3211543) (lf 936836693758705690) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1613957) (lf 3490139) (lf 1044949473497514064) (lf 1613957)) (node (lf 90673421238059478307651620) (lf 139646903238768) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8043708269824413548682) (lf 963872582892437562) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8389501005) (lf 8560081960708442816524) (lf 8389501005) (lf 8389501005))) (node (node (lf 5301739535) (lf 139647037456389) (lf 7674728336952530599984) (lf 5301739535)) (node (lf 33538661834789) (lf 1135020364117164076) (lf 33538661834789) (lf 33538661834789)) (node (lf 941365585509941392) (lf 1144031961552912470) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8389566565) (lf 8560226076996030562318) (lf 8389566565) (lf 8389566565))) (node (node (lf 117657878806662) (lf 98963563118597) (lf 8560226106682844512324) (lf 117657878806662)) (node (lf 9224218816401005428890) (lf 1026916380069101614) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564384921) (lf 124805308399638) (lf 14564384921) (lf 14564384921)) (node (lf 141304358887615) (lf 87970997305366) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88255274378863047984037892) (lf 112159112429644) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953832472922519257092) (lf 9372080995515052818484) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 135805324288167) (lf 140752723607612) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359023) (lf 1153035864151556122) (lf 3359023) (lf 3359023)))) (node (node (node (lf 598033) (lf 3539301) (lf 7674692301558441803812) (lf 598033)) (node (lf 91277957943849737030778894) (lf 95665565057068) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 112713566560397) (lf 102262635364410) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735087) (lf 720657313769357326) (lf 8523735087) (lf 8523735087))) (node (node (lf 5436219409) (lf 125351036813317) (lf 7969840217733447778360) (lf 5436219409)) (node (lf 6936804533563976614036) (lf 125351842578476) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14698569923) (lf 1144039658134306916) (lf 14698569923) (lf 14698569923)) (node (lf 8523800631) (lf 846764700808478740) (lf 8523800631) (lf 8523800631))) (node (node (lf 14564139161) (lf 113258623778870) (lf 999917878491414608) (lf 14564139161)) (node (lf 16980091061) (lf 1144013269854765108) (lf 16980091061) (lf 16980091061)) (node (lf 6241869901) (lf 124807321747518) (lf 6241869901) (lf 6241869901)) (node (lf 3162371) (lf 7674674279463350894614) (lf 3162371) (lf 3162371))) (node (node (lf 88859811084653856798556166) (lf 113258758340686) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217785703672605851654) (lf 1144026463994478646) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642341) (lf 1044959921408114758) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506487) (lf 140748629737510) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1384601) (lf 3441009) (lf 1153022670817132582) (lf 1384601)) (node (lf 8781505959783715618958) (lf 113254932594732) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322920481182758518798) (lf 981896876469731404) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 974965) (lf 882793497424855054) (lf 974965) (lf 974965))) (node (node (lf 10134659219) (lf 95666437537838) (lf 999913478834225208) (lf 10134659219)) (node (lf 3825655861) (lf 8043591159733843034158) (lf 3825655861) (lf 3825655861)) (node (lf 48934106488855) (lf 1022408384273760268) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007707) (lf 1153018271562596372) (lf 1007707) (lf 1007707))) (node (node (lf 12684894357) (lf 138547525812278) (lf 12684894357) (lf 12684894357)) (node (lf 4228341807) (lf 918833288083767348) (lf 4228341807) (lf 4228341807)) (node (lf 23623073880) (lf 1022435873675477028) (lf 23623073880) (lf 23623073880)) (node (lf 3178765) (lf 1153030366324899862) (lf 3178765) (lf 3178765))) (node (node (lf 7046766629) (lf 1035947770123173978) (lf 7046766629) (lf 7046766629)) (node (lf 5973286983) (lf 125352379449398) (lf 5973286983) (lf 5973286983)) (node (lf 893027) (lf 720654015100207116) (lf 893027) (lf 893027)) (node (lf 3195205) (lf 972878685319921720) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p36011 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a5692a8716a5270e2c3a55291841a081c2d3528f8b16163c0f45289a5121842946c83710de15143478610a5171dc44378610a51321d42a2883f8eda20fa931c70924c5130e37e84c30e22228c3b8883711624742261c4290cba1bf433f86830e5a130c2a25287914e20e2942c43d250710ec01752818eb647ca217c433085e00ba261c4c3107149fe4589270a4fb0ae4017527b852219da93cc5d10b6949de345872ca4eb16342c7802ea4db19243238bbb24da2ea2939c4af226549c6922872ca4df1b7439648139106204a936c6bf0e2549ae45288a710f949a68cb887aa4cf1344295526586aa1c4a931c35d0e51498645a8767107222c43b888a30ac61c443418544a4bf194492ec6fd0e5d496e1488678a4b3162436286450b4d495e114827ca4ab48dc458525386aa29d23e4c34f14e91dbe3b787c8a4a319b45c6524f86e22d6a926c39d05e5219644b8864a497088c12c5249843e0a1c12c4317862e1842923c3db0b6d491636f8b5aa4870abc19052418c1e11f291fc223055e0ca291ecbbd0e5b1bf4396523b8d8e1c8291cc837246f22cc45147c591061f1291ac1e70cce07aa919c04f03ce199c8fc523190f21de2917c3af07e148b601f809b08be02e2174c03d040e069c0e742df85be1a7c174522b89b2155a082c10502061ad2914c2b10671489e35386b30a494896283850f0d69488e9118fe1040a3fc2911c20104064012910c1a70399487e36782e2a43b01441d9842d07dd486e1a78ce6a43340642009022a30346048168403207d409e81383fd07f640a2813d0310806409a90bc6470be948566b283fd1acd460620584072051125624a918107ea0fcc24483af08d14606207841108d1125624a9180a4271994216862c8a3b013c28e5211840607fc7e4520f809e082c042520d871a19ac1c84edf82ee05ec76f451d83d600b41f945198a3a146435a520b88221224262520980a210540425207a0a248163399040a4073fbc3a08ff2a403162c38286e70d6947fe0be818105cd47f620f85f8a3f3081c8fc51fb82b6067a8fcc04f034e07aa8fbc0e901e2390a403c89f100d0676194819d0fce229c3d151f58df61f943f687710eda228c41f85470a921a0c30187188a971a4c2a551f38e0619143628722a3e31bf436f83870e6947be45187710fca221c190860d0d2917fe2ff86050d2a0c848f6c88b112e1fa28f5c66d094d47a645987e4a3cf1bf415786df065246cc39751e5a39215f2261c767116912f625e807d0985460e8c1855ca3c712ac2c051e18dfa0e0432f82230e6646cc19251b98b0a1b0c31e91b8a3bf0bfc1d151dd85620b9a8edc7030e5147662c485a4a3af0cec19e869f0c361ca28eac4d323a71c1c218855aa3a31bf432e84290e5a1a2c2a251cf8e06192421887290d3a156a8e6c649232110ae2158ce48ff71dbc3fd51cb82c60ca28e4d197108d471e1589192a38b04d40cb51c38e0e13642b484370aa9470638384d90ad210dc2ae51bf8b120f442d651bd8d8219041ab8712a36f1bf48db4ce78dfa339c3b888a323521f9c3b388b5236f1cc4399867f0bfa1c4a8d4c3230d0a46a28d9c8b5231b229c3f34ce78dfa1f9445883230d1a1cc2651c2ab064110ae674842b070e3012215d1b318ae46dc6518ce70e0646345d782b10d9246fc30d8339067e10ac8de51bfa36e328c67387030eb61c8a8dec16d199946ee2c291b9837616628c6cce90da61bf439888b10ee21fcc185918ca36f328c1ae8ce6a367328c6738ce90da61bf41c1873111621dc43f991b306860d7c5d7830b074546ce67486d30dfa0e0c39888b50ece1f9c8d991b702c20c941108ae6a36f328c67391b70eb63eda8dbc70302c6333436387290c32461a8dac4ab0af946ce6518ce723620d145d751b18d9246ae38191aaa35f1c0c8d6c6c723571d6c3924ca399d21b4c37e86b9194615842b28ccd19161c1c21884d30ab605840b68c5707061cc445888b50ee21d9c45187e723520d3c57351a9864a18143894ca399d21b4c37e8ca311461dc4458918f86ee1cc2651c6b919d21bf4388864115cd207e20d85f88ed31bf441b88390ee21d9c45188b50e2217f4396442b8ed2322c40f842b0729207e2b08ce70a6f1c0c36386490eb61c82215cce90da61bf41b18731116a1d9c41c87e70856315c0b185490a8e183c3498328885709243b48ce90da61bf41b1873111761db43d288b50ece20e44588771108e1fcc51387090452301418383a3074e15fc2c083430a6e037c651833f02c215240cc84290856031425c878b113e207a651cc050562463c5d7476999d21b4c37e83630e6222dc3b487db116a1d9c41c88b10ee2211c3f9855f084e15142a484c90d26132c0b08163196e315c38483950452301418383a3074e15fc2c082f505e60d0c1418531095604bc0ea833f19461a9c33685290a56126413d51a78dfa197c10f872f0c2222d418bc8a710e10c5618b807f062946961578326a3470adc0f551a18a661b5c8cfc6bd06161bca8cec6ff02c60c928cdc2850cbe0dd41d0872f23331fcc8cbc8b31161465632083550e2d464e09682e2a3231b1c394518f86c60bfc8c6c3a306a22b9a8c5c76d117546262ad86b3067d461e269855aa30b156c8c1c4df09c200ba8c0c3b307ed45fe21283db08f117ce03c807f054917c62f880830be5) (ReplayFast.packedGroup 6 0x251c6ed855306ba4a126edc76b25b62eea40ac8a710911dae38492c91bb64a6430c876b2566461a3b5c52d177a1ca42b68b8d1bc618bc30986fb176a1dac5bf864717521afc3888767914a1d9c42485808ed714b45de87290ad62e5c2b68b8d084a4b8c3b8881508f245fc1ea8bb10dce1daa971c6fb24a7228c929476b8b8a173c33a88810ed64abe42685809bc712bc5da4ddb8a5a2ef4394856b172e15b45c687091296162c2c686b117620fdc1ed8de30e820d049598ddaa5334b242968bbd0e5215ac5cb856d171a1c244a5894724fa2c0c06192af0c5a198c5da8bb10c6612bc1ed847f102a1dc443d9298a55f1bec394852d177a15b45c6894b128e108c957855308624a145bf83430c7e12ac38b92b908f949f6384838b0cd649f2964c7290a5a2ef42b68b8d0ca62ed293ec62d0aa610f421d927d06814ae64519247916620528c7c587248d14b629688390ece22d4438c6fd249e4b22296d2ff17761bf495c8b7f0a5a49c4304856510e22e842a2868b231d21c629692710cba2e3497f8bbb0e5215a45cb837725c514b695c8b7f0a5a21c430c92ff17761c24930918717414c0636d86570e594ae6438862f25fe2eec37e8a75176a0d54328926d24aa4ae2928c0e5019521c697f8bbb10e22c0c11487090a5a4c1c92885890b161ac45d48bb106821afc31c83632539494637e9301068614b4983930317421c244388b03045249442a2868b0d064bfc5dd894b128e1c544518771116247449388731171a19341b1862d068210d421c927d856e49f2981d2ff177621c458182290dfa1c24988927111621dc44519302a6271894357855aa623193432e862d086e2e32983d30717424bfc5dd870909a64abc2ad530f826a0bea984c3db0b654c1e97f8561177514b60b092ff17764acc2969277909e49da980d30102c24bfc5dd8871160608a437e87091296251c0b2816d02d22e8493a92510ac21522982c3c7005d4c0697f8bbb10e22c0c114872b0dfa1ca4384894b128e0cf419f83630d620adc15c8b5b25624a145d0926116fe10bc316866d0aed4946211842924a218b296dc35d0e1205b48c452958be6499610a831c90e31bf432f8375261249941a1865f0dfa1edc43888a506ba2eec53a821f0c820a1494a82430e2602a434086bf0c222ea4211844d16fe49b41e88470a56f22cc3f95265a56e14b432f86fd0e1249945dd92db0ece21c498352db86ea197c37e9300a4cb499495b816106ea197c37e884f0e6549961ba865f0dfa4b6c31793051776158c5bf864714ea2ea435f873311621dc44519264a60b4b6c1ba865f0dfa4c1443893098ece4c0645a8732a5b71c2496d919117754b6e95992b7a56e4c245dd52b7a5b64c0495b530d86aa0a141d2530b885a11a297ec41b01094b6e9808ba106ea197c37e873311621dc443d88a326122eec9308b7f14ea1bf496d864109861c445c686b70d7e10b497e8ba8a6130dd432f86fd0e6622d43b3887126022e843849307a3224c1631786490c8a2dfc53a8ba9084e087c2c28610a6071c5c31f8b7f0862461a980c94b128e4a163849185067e462415b82b925094bfe39591ad86ba1c248d651cd86ba473297ec64707a2169423485cf095219d45da51cd8e124732918d23100c94616384862b045a08bc8c252c58e1215842af8bbb258a2dfa97dc2130bf14be60618ecca5ef21c445388168fc721143f145038996140a97ac70907161d3a979c5c10bed4bc63b887b4a5df1a9c19c52ed8ca21cb2975c8730c214ba609a8f96a5cf1ba43a452e587b64562971c6fb0dba1cc2941c7090d660adc15c92830ab94b8638485570d660d0296fc76711494b762568678a4c31bfc213863f24c14b6e38485890b16189c3588ba917620cfc31e86db0cae0d0c1ae872d177622c435f877111461c4a94ac64106aa4a5495c52d9845218b296bc2b7057210bc31652d58e1208a41c5866b0ea21a9c1a052d387a211a2965c69f0d6613ca963c70904520e2c33583390d4e1d4295fc8b3106d49de37f85490a8e182493b52b9a49e1cca835c6fd0e651ca695c870906ba41ac5d0816d0aae156434e86190e5141ae95c835d257e1bfc9638b7f084e4b3c83592cb0a9205848eb52cba57e4b2a968c4b30b014b3e1ae8709259b1b1c392506ba58e2dfc21386ff25720d7495f8709128e4b2c2a481610d8e1ca4893861b0c8a0cfc53a82b703a241ac11a90d30eb60e2c14e52cb906e1dc4423858109662ed2964d2b116b54b1e38492b9258b0d748e652c38cba1cca95fd2b90e120d7495f816d1742157c8e68b7ea57f4ae438492bf067e1a7c35987290aae19245d092c18abe2dfa95fc61b2321475e38491d6a5731c245dd92bf25664ae295fc75d22f14af637d864106aa0a1438b83a52577229445387f4a5731584957855917414ade2b08ba0a56b04d47b952b18dbe1cc2427c6fb116222d43b88767114620e4958476d8eda213a959c5610a594ac62a485470c061a0c38852af8ac215945d0843116fd4ab6083813ea55719448f852a9850a29d2953c29d21ad4a9636384f2a54705f423752a18eae45e2150c4d509ae00ba14ec2a100f60a72929d2530e2d14b60b68ba08a4f14b43528526a53f10e421a802ea53b1bf4388925525371bf436d86570e5d16de2c385b6a5330a2c33c52978b1619941f686eb0b99)) (q (ReplayFast.packedGroup 6 0x434437690a894c34da4145829114c14da65a3828515e14d9e35a811123154d96313822f045a1ad426d84dd005d462e3138625014e49d240dc18d030e025c05c47358dfa197423e87352316206a9b1c48326c30ecc1f8535f8142032a9aec04b009e09ea9adc63d037608fa9acc65b0db61cd29abc425095611f29aaceaf049e422298fc02708724c7a9a9c4d109e94d462098419076d4d3e21684a2a5e301b400f81cea56f406473e847720353e867d08f3f031e3a0a946d19710a942be2c3865b0dc64a32452c381215d205640a88a4a51b076c2da50af8cbe1bec85747e5a5e21f9291bc6bf0c721c4e37d87128f77220c3dd47bfa46e4a321cfc39f256e1efa9a6d19907454d2e11192e28e2b1bec38a4ca38446328a857c713246e42ba40cc88310314d2645787fb07411ee60dd87b8a68f0aac165534585761ad29a1c2b106b20b9a42dc2cb0fa7216c44187d2a68308841a392e28f731b0c2c2863d050a087c1a88597047e216444b87b8a67f0aa417f82f2a3db47b434a533d91661efa99dc1bb1aed4c8e9918064a673098c1348340a66f019499180b2a0bb41742c990f4a66b47a43f9533389a613da41bc8371166211c2be53319106216a997c6570b651dde447877700c9208e4118064a65b1afc31c858505ca0b8c0da83430b2e1c4c995c859112e22a2994c153010907a613281e88f3b227c3ce531982b64c62444c8a711121a52993c56109851de63bc8064a64b22843c953238f021dd2990c15502714c7e1f984a68fb7225c3ed531d8d86222e44b888b0d291f3e45387ce9067223c419478b913e1e2a3c0c8a10f014c6e0ae931981de021298bc0f1010927ee4fd89f901091de63bc811710f21e5a411c777111e208a3d4c88f0f514c565118a2501094c460738084a61f46641d0530382be0212977c221069e0c928c8c70323211fbe19287ef0a994a4e26c83b507dd13e60fd81bc89e313c434e84f8a4ff03c40cf8081098949c615c82b7085d49b6382866b25251fbe3f787fd1081493e38286e70cc61d2a922c70106fa4ac291ec4270abe48ee3b89252a34b1b94987476b8e0e48ea112c221044a06f2394c7032475116622c872916de1dac9678bba8ed71dac5d08561176a29d422c829121aa41348c3c5f310df03bc0cf482ba5de1d2a408c89710551dae3948b6f0c361daa394c62f0e522eec3248bb516fe29d48c38ba1102218242128b8d248a15b45de84b324fe22cc43d925a90231ca45dd8bb50c8a2ea43248b7f10222e3425686530c5e161453a82210e02184443788b310f619d42e88bb10b9e21cc44188b90c2a184c8d283d50b8a1b44373923c9023461c5d08729177629d41108645175216145da87010c5e49142b68810a48b461c988524389a615528c3c7010e522eec5da864916fe109c2af84b302c6461a8d2c653095a184497b847890e3214440d4811977a19443088873110622e493847e781e602123eec7fd0fdd1ca63948a748f931f74399c88310cd1ca639488b311460d3c380862f0f9249b42b28b7e8e530d3c3f287288e5f1c041be92428e5308849718b5a8e371984061828504b511665da8729177a14b45b786fd0c5e1cbc45888b311461c6c39788b11166228c3998ba90b0a22e444188730e522ef43288459174214b45b786fd0c5e109c98186108e6711645d08729177a14b45b786470c8a2dfc5dd85630f911cbe3948bbd249e194437e92450e5d1c6e5bf864924da29d41a78bba88b31ca45de852d16de1bf431786190c2e1ccc43886450c921c6c5d48bb516fe29d4328822109a6156c0b0927f1166211c93888b5096615f445383830a621f9c19484ef064a1a141dc858510aa20442cc823b08b121c65dd8729177a14b45b787330f92228c4598870a15f22c43f28de38dfa1cbc346832090e322c4394887117791cce2698bb50c2e18642ad81610e522ef42968b6f0dfa18bc32887530c8a19245d48b7f14ea1614259822107061ccc45888b9116a22cc44188a710aa21ec43987e70cf218441928329089208d434285988e53186430b872916de42bc5d08de31776192438f8bb516fe29d4259834709a615543a0856d097a0da48894de3a15e2e843948b6f0e0218bc30c86171bc615945bf84d314ea156c1a7822102c249b445188b30fca46926f1d0af17424c542b68b8d1bc61ca45b787670f914c5685793119742134c30c86170aa94c1e8f488a2a607088453a52e38e020d94921454b8e020da40b18ddb0646183c2a547c98e0218bc3e48716a593132c2a252538e02058c2a450afa4a61d743948b6f0c921c7c5da8b7f14ea0d1c2598291223a42bc959c0f3098e4a6604182a4a4a715842af8bbb0c922dfa8d2d1a516b5376e1b4919c8e53186c30c8ddb0ed62eec5d085610c361dac5d09299171a10a430c8ddb17761bec39487410c5e378c95992530a914ace30c861b1bb62eec37d862f0c2e058419e83430ece1c5a94cc61b0e521d0430b894b0ade2e5c94c816106820ae409f8b5b06de04d47b852998c361dac5d087290ade2e5c26586191bb62eec37d862f0a8e494e41b88b324a5376e3b58ba10dfe14b45de87290e120d746ed864916fe2ed421384b30abe4b3c3a0833d02c2461e2a48771906e1dc442385809bb70d742968bbd0e521c2496787410e7a18b435883388ed71dac5dd87291296) (q (ReplayFast.packedGroup 6 0x1e5644787948ffb223c40547e18ffa1f823eac7fd0fa91ef63fe87bc905f214441747a590a21e9243ac88325d521664418880908b225c44a47d1912e1f42402c89710b11fc63f88804904b1fc4412480f8fe2203a3e5c8450f951ece42287b28f5b21143d647ff91421ffa3afc89f0ebd1ebe44f87ae8d2b223434a477d910e1a52308c8770c211dee43a861080cb1df403247758ef601923b9c77500c91d963b9806480271d9400947638ec6004a3b0c761002549e6327858724f120e61c1816306461a4c37e83250c1e1a34305925d116a229c41c854ca4a31bf496143218e020c82194c70106510c8e3808322864f1c0419347118df61c4238cc6fb0e311c5e37d87168a931bfc2a4454d8dfe15322a2c6ff0a89151e37f85468b2f16142cb45998b0a1662921c05126c148d60289362a467012c9af522f8b1a4d42915c04d264148a60259250a443014494951bd8cd64bd28d3c70525cd468e1039232a117013c91a4f598e064b327a6c58925213d1e028922e9a9301349564cb78e0e48aa5a1c70924512c36103922092df08648fe41e7809e079a0f5c04f03d507be02781ee87e701441f943f780a20fda1f8c05107e10fbe02883ee87eb01441fa474d8e0a1d323a5c7050e951d3e382874e8e931c143a447518e0a1d420f6c04f03d9073601e81cc9163013c8d145598e0e15622abc7070aad0d0638483408abb1c1c2ae45558e0e15522adc7070ab521ce38392428e4b1c0c39241b38b1e06ca1dbc58d076d033602580cc81a3012c06845cd8b16173209dc04d027504fe026813e827b013409e40cf8096033a064c04b0191032e02580ca817300e405c4139809a04e22d3c5890b4d16ae2c485aa8b97162c2e545c98b1617222e3c58b0b8d17162c585c4839700f40e541d3807a074a0e7c03d039d074601e81d087a700fc1e943398e120ce219dc70906750cf6384833c867f1c2419f47bf8df646f22d6c5890b591c9e38187268e471c0c39147218e061c823c9c03d25e1111638393128437013c94741c9981a30145f68b0f039218bc10d84451816174c5fe864717b62a2410f87bf07ea2f8c1ed879321891efe60586b9161e301432d86fb10e615b45fb8565084e1efc3884873961e1e4c86b44458436111465b8973010a302c5878bed0a82219c299917722ea08344399095049a44da222c07b088a17e486c487386c615b45fb8561257a2a222d2c34f0b4916a697b86108b4b058c8fa919c888b01ec4b7421b8c5e30145f686e10b0e1bec5878c0f071216a445888b31146086c60586b90ba61c445fe864717b62a248d38793088a433210dcc05161e1bec60785a9116222cc44886e118161ae46fe41c9981a169430e8c0517da1b845878c0b0d72352c6078389253622c445988911bfa30145878c0f07124a6c45888b311462c340e481ed1a9107266058c050ba62ff42e78b430df6086c0e488729a972c3c5f68c050cd20fd45f18cb707b601ec862915903da1d1c845824d225d21ce54491bd16b1215694d88b9110621cc45888b310aa161c37d86390d7e165494e861107721124211846917b52cfe1ca913c8b530e249ac45a5967e30145f686e1161e196c2c38c0d0df625cc09e8c0b0b4a1ae403d8d4b0be2162443385a90b6a218445988911bfb14cc377486798162fb42a0853321a116a66058c0517da1b84587865b0b0e04f4126824f0b5237bc6079359116222e445988831122219c37784ff0b6537be6058bed0e0a2fac2a085331d89352e370865b0b0e37f46fd90d91f322fac767824f213616d40f78861005a22cc1f9889122b613fc3774d49872a422265bcb0f17da30141fa8be3019e030c1ed8eb88ebf1d7c0094b3f967e25cc60585a50a8230142e98bfd0b1232dc3768b43212932de2c4907f16871b2c9484b3f961e2c360ea85cf18161e4c58645a99cde35246a58bea8b4b17e42d481ed027a02142d28b43167e43625a1cce518162d147a38cba967f04f40f685f926e62c3660285d317fa162483b85b1161a43122d2c13d03da16946728c0b168a4db465d45a58b4a2c3c3c9c285151116964b7813d03da17e46f78cb716861e4c2e985b11eca352459f8f7f06020fcc58083af0d9a169265bc1db196e04d41838f649bdf0c1c83f4b0d8d960fcc1d785a492df04f40f685f912de33946058b45197604d47a6496f83da17e44b78b0f2136093c76780e320a125be2fc936a8f2704d459a45a983da1e4c58685a912de05445fdd2071fe52c363c981ed027a25bc2d4cb11180e0a2c86c85d117fe16240f690770b6243141f9802d075e16942d486cd039525be4b793711eb125be9b7937122220bbc7cc479383da1e4c4b7936902ba3fca4b7c07926ea4dbc4b785d90ce62c346f78ded049e3b045f5c0c9013e2c26050862c92df25bc0ae9050822b019408a93250ee925be1458b088f2707b49ba813d010a034c9bb936920ee43646cf90a91eb6011c2f585e90bb2177c0a2896f17d62fec03281330d961dd42d288a109d21e4c08b8efea6ef4dd49bb85d905162c329bbc28b0a822c26584853322ed4dd69b59371027a05549b4867322061bb48b05371a6e24dce83b90a905de3d6a9b8d36f0ce6440c1778f88a6df426c33990929eb341d485382ef1eb14db60ed81351e9d3d1e09a81db1e8d3d360ed8f4ca6d70c1c8885369a1b2) (ReplayFast.packedGroup 6 0x302c975937597ee14cc2b09172a6e7302c6028bfd0be2174c8bb536da6da47529b8c16d17994db60b08c05260222d48c6816d179a0e0c4468a88a6d74ce4602856f0ad2303c5fb9301116a4a1c6059369181a4cb45ed855f084e494c9678bcca6d322d496f86b90ac21c449b1c64115114ce66028be30cb24ce460785770af2302c9b18c0d0ed619143248bfd0be212f45ed85d3095645b29b1cc0b260222d496f88b7108a22e4399933109b21b6c35c936117b64d449ac86970a1e13bc1dc83d117fa18e42ca53618aca4d7e31f8710a6b313648ea93510b661bbc1ea853110aa14aa9a8c5cf0ba62ff4961c64725854ce65f181c9180a4ce45f683f507b6302c2a0853322a14ce6374856b24da2fdc5e6842918164cde91c8c0d265a4cbe5ed84ab24794cb63248728a4731ae42b0834924a648e438a48a78956229a990cc0b180a2ff42f885d322f94c2635c863f0ac6110c7e1d2390e21378640c883c839307245878c0526123f0c9898de1263f19a48d3531398162fb42a0923f8a6645d27e1c4a9161e124498f8c0d1f8615bc363923f25de131a7e1cc0b027a2fb42a085331d8a3e340c790471f8603c40ba9313098d4c7e605931f181e0e2445088bb0eda4c845f685330b054c8645d876d0ad22fdc2b08580a63f302c2b7856d027a2fb42a08bf70a66132c2b08ec51f1a15f40c7931990924a1c2a353138c921c9a984cc0b161e30142628be300f6039c06181ed0bf23a947468ecf1d9a1bb42d88ec51d724bde2868540a47f03c491f52f58eda15f2977c6490e41110e26585630497109c2a241c98392110c3748b0f180a302c924856f17c6092c0618c0d25de2ff42f885d322da3b3c25580cf01a203845ed843325e3192423752ef84964bae60692e78d8a4b363228720a4932c3c3a4866917c6030c76680cf01c6413a125cc0b0d721bec60286d508860724587865b0b0e49245fe85f10c72174c8be856f0ad62f8c5fb80c30ac210a47678711019e22ac0728733049621d2924c443039249243748b0f0e9245ac30986210cd22f8c06184ab1d9a2f6c06780e107a211b2924c6cb180a2c3c32d8c0b0d720724221856f17c6030c2b58bf70ac24b9c92492cd23b14b9e31786470e222f6c455881926ad4b361e88bdb259312ac8b35249961e2f8c06185f900f6084c0678ec109562f6c32391bea38f4afc423857ea1b3083c0e95095842e17d259fc4290a892156083813888872c3c60783890dfa301445088b91816215494890d9181a110c84a85d3167d43666058b0f181e0e2445088b525be1ae459f85d317fa1b2c86c862f0e262a241a191c6a1b325d44b985a7041e492259fcc0f161e0e2459f485598162c3c6078389180a228445a92df11724cc437e88550c5e110c60686b90e260d0c86c86cb1512471e3df834f16b2471c5e650d9981630142f88bfd0ba6165c86c82351511215642a92ad8e52303242acc0b161e303c1c48c05114222e439986b9255a21545fe929d17b64b0e36592b187a2476242ac6db0cb6174c42a824b8b6a092c86c52ad98161ae41c48c050be217e410986cb0b5a0f445ed929d8c7e159494e41c9853a072294dc22306514a4e37085b30dde13fc7cc5291842e17e2947c6690e914a264088500a4fb03940675249810a03bc91fcb0f181e0e241ca90249bc3303c1c4923e90cf087c43a449f817a4922224c621093d07264ba81c90892302c5f68c05161e196c2c388670c5e191432485f117fa2f6c54485d3043e378493e917c9bc32fb4602858707ea2f8c1ed917f084a3784944486792ea07246058c0510ce174c84acbfd0d8a1c826f9d0950b6245426f7d10f0dda45d26a5c3af07e5219e4ba84491a96302c5f68b0f10ce15042998df322ee17e403d820d1bde093c84a4d4b92ea352a944c31710c549f62b68bf70dfe132c213855f251111264ba81c9180a2c3c60786fd0712228445c87290887302c9988c050cb6161c31786450c9217c45fe8bdb15121aec2e9821f0b2a21d4224844322c949263af8764a47f0e5489d51e780624cda8e5c6fb265946a6114927c8fdf1c043f7519b84220c620cec7010339169611085a497d7012c5f5518380364c7a300c707230517fe30085fea32b1bec8d451898dfa466a8bfc6e1261120ae382882a892b014424a4edf8e124622651c701239522ce1be91e6914f19648bf48a18dfa4d6244fc7092671225e3808ca2912b161c99741e9809e07a2447c2152631089601a8224911b1c0497748878dfe4b2227cc03509f1220e37d919491031954924487986f248fa43bc6fd256121b60b98ede90c303ac15243258e020c922cac5850b2916ce2c385b2838700d40e141bf806a06fa0e0c035038106f601a81bc877f00dc1df43c1806e0f02057c031015d02c601880b0815700c405540ad806202b2059c031016504de0228136823300cc08c40c5808603120efc04703bd078602381e083bb011c0ee411d806604721e1c0370785071601a81c483c7011c0f1411b8066046a08bc033022d0f7e02483de87c301241f043dd80920f721f1c04907c51cc637e87308b6b161c2da47b7914e1eda42bc8a710ad1df6459877c90a322cc43048279166209a3ebc8b30fad1d8e43c8762900721e440147ab90f21eaa3c2c8790f09203643c886c901721e44064761911e1d82400c88f1001)))) (q (q (ReplayFast.packedGroup 6 0x302c29986b706c62f8c9908bdb0d961b3c8ea8bfd16b2058431c816d179a0aac1a692d6a6270f942b58bed03922f8c6058533262630349778bdb097a12ac8b0929309a61dac2a0864502b248e427b9351875e0fba989c56b17da302c299924f0d72134c900932117b64c4c9c6932f89a64e246f783d1084215040ac84f6a64315949b084ab25eb4bd445652c98aca4b22989c2a709a60d8c4ba897323aa058419a810d179a4b5c1a68b5902d64c1609682b3260a13da96bc713260e0c8a956c8ad0eda15fa949c6630dce104c21085c4a473198c37385cd0b8a141e10685fa8903134427743e597c607242bb85730e0a1b9c331848100fa020404183e50b8a173420f84212472079c28380290d3a04e4295523983921b9c33185cd249e09d40cf87b9a08240e423b8e888a0f07242c592928903120460686c7090230345f18bf70aee0724373850724da4cbc5e64507890230345f185770ae6072460586630dce1c142c58b0f0a0e030c3dc85c70b8a14640d781e700f6082c0678ea51d9e1bb476247b9890230342bb85730392493c33186e70e0a162c2e792390b9a146497387b917f948e610692cd0bf512065f18bf70aee15cc0e4924f1816198c37387050852158435c9239161e198406192ad25f2205c24083d525ae171297cd2df0e2218e43658bfca5af07242e6820d0d9617ea956cbe3161e030c3308c0b0d7207242c592d70b8a4ab42e652d78ac210a44ba897307aa14642408817250e4b7c929871126c22f343178bdb06664b5a956c1c90b160834949c1e7035e134435a5239a4da48e45e645078cc61b9c28685070b8a173410681e70bf606bc3629200a2af22b438847b9961e0e341588b590f722a2232bc80107850f3e9438544839307241e784370cae21ca1e7c65717ee4c849b991570c8a30320e4c65703924a4c5fb93212746191c1e784310aaa11a434e841f27514a4e32b93212746191c8abd373255930161df87f100c9195e0e48081262604f45f69157181a301497c93510ada303c32b9301117222dc399884525ce4a4a9a8d31322ae30349c792e70be14c4e8ab8c0d180a4be42b48bf718161b1c97792e717b62ff42f89384a5f3455c60681c9010201f45f186c725de2f6c25e819f095641028abcc0518161b5435c92f917da14cc8ab8c0f260222dc45a884525be1bbc9b0938aa2af455c97c8bed181607242b6938f08424dd28abcc0b25f22fb429981c90d72301436a858717c619641ed91570aca2f6c9a8917f0dde21464288890a2af45cc2099156a5f3302c60292f90ade15a46078bf726d24c0297cc1c90a7a302c35c8c050daa02045f1865925f2303c2bb9301117222dc45a8733108a4b7c9b08bdb26b21a5c9d652f998160724041808100fa25cc374931306364be2989c4d10a7a020c040807d0be2482420d86cb26254eb626983cd09dd4eae823903909fe3d129d4c647079e476299bc645266d4e9e04e80c8a62713d429592eb81fe04e2924d2df11253ade0618eb6a2a3054c09c41c9a2a2072460592eb181e49245f693130a66057c8ba52498dd249229d2c15f0a814e8e5ed8be3097a12ac8b55249a6da49229d0c2190be945460e49151181e4bae6029301116a4b7c45b88450db60bf4605939f17fa4bac35c936127161bc29cfc6bb0ba61bc29ccc35515114e3631c8bfca2a30724602939917da302c299939f274215b45f183f5271a0f6c03c854122a14e860e4939f27324e3a9cfc2190bf14e660e4856f0ad62f8c5fb9399181a1b1c9778bdb0956157c25e9166a73b211441d53998ade2f8c2b58bf708521ba4382897512e61584605831524721b3c9cc8bcd0a920ac40b0936527370d6419f5399907e4e5e456888315114e5613e827f044e07aa9c1c22906714b961558322a56302740684def8c8e4ac20e4c1c900fe37bc9c192e50bf24e3c9c9c43710e54e0e6028def17da1b840e4807900fe302c2fc8533271a4e3c21b856d181e195c98088b9116e22d4399884525be134c9c18c0d25ce156c6a49292a7071ae49c186ef26a2131a9c7cbed181614cc6028bf7271e303436392ef17b64e469bb855f238d4e3e984856117b64d448bd538d97da302c6028be307ea13141ed914d22b612ac9c5d35117b54e26269938787a213ba99cc35d071937be0e4807f181617e499c917d1bde05748275339980a072403f8079181617e497c8c0f26024ce42b48bf726d2303436392ef25ce2f6c5fe93858abe174c8bd5339981e4c0445a92df116e211445c933100f213142bb84d90a7e4e0c60686c725ce4ce43b553838daa1ae49b08bdb26a245ec377857b22d94cde36291d8a5f34cdc9b6931f161e033c97c8be2a66f1ba42b7856b17c62fdc214938324da4cdc5e6532fa5de4cba9c1cbe3180a2c3c0f680cf01863a347528ecf0b621bb475c850d1d894a4e6058c0517fa17c435d85d325254e0632392d2a6ff0274914537d813a032a9bdc6190e414ce6277862f17fa0ee435d85d30b2907260e48c052672302c989932126da13446079301116a4b7c9738c0d0d724dcc9b08bf717b64de62188554a6ef157c2138886a6e715848bc536d8cd6469a972cbe3180a2fb41fa92e48497157c125536b8cd61d3a99cd33926d62fb460585410a664dcc9bb856d181e4bac6029301116a4b7c35c936d26c22f6a9bbc54117da) (ReplayFast.packedGroup 6 0x4d43729438961f0e2c5875447906a14eaa22c3151fed510e17f82a906a25072a20c63f0e2d50fe083813aa87b1a2ca1dc6090a894af61b992bca8730bfca1bc2a905e950d61b9821f04b550ce0b18369232950c661884ab184150be3118340a32b0d248ca542d8d9e1ad2a0fc841107e1f7445d941ea857199437583ed0b8950a621085faa84f06ec3618596a84b0e1c43b54238c1e0ca2651c8b5231a328aa10c3890e61507e1c1906b0e62182c3468328a6d30e2432f906a8e471b2439152f9a5f24da439147198c0a1c62a0ec1bb059542be31f90aea83718e43208adea83319ac1c58750a82f0d649dac2b1276a4feaa0ac3591685504e5be84ab17154fee1ac93faa82304b490f51df86a6477aa07c3070de5503619886b4a81740941978fa4a813076c8d254078e2249543985365a6ca0cfa5f1c74d0e9e1a9c5f154058b161bac35a53fd8d8219049fe5403812a00ba371c6e30db23392a00c6df0db233ca857c64115591f2637181db215e1f2417953ff8816208a9fec3570e314fee158833aa7f30dec63153f7909e1cc29fac60f0a91219e3308866a7e71b3c09684f4a7e3173c2e353ef8d821c529f6c8450de5096e061866104b54fae09f8d4902120cea9f4c2af23494f9e0ed9088a7cb030c3309356a7c71ae49b04503826a1b9428153e1855e0c8a9efd1f506454f760aa813c870b0e141bd8b20a7b71f5434a53d9885a15ca9ebc5cf0b4d4da6309861b10554be634b869f0e962f8e3118338961f19ac114882a83934be40e48b0f09a621cc2ab8619086e10c48c88be317b605d425e84ab20792c3e5879368a4c701f41e94b0f97ee4be436381c918162c3c2af8bdb0c92498c8c8835f16b20c541858fb1279305d48014b0fa7920d7c8938a89068e2f349638b0f053a0a1486953d580fa067a9e9c6cf025a13ca9e8c6cb07a54f3e307854ca79b134427953cb82b60c6a9e4cc0b16b20c541859106a78f1db444d53c580f2131a9e1c2b105c54f063748750a77f0ddc928523d8956458a889c15102710c9e0b6928483934da40e4923d0ada15ac5f186c7064d2fb60b691d2864f2fb460585330d6e30349908bdb0d961b3c8ea8bfd16b2058431c816d179a0d34155832683930724889875aa77b0d1c1108324a6c719b43165113839248f49b18c0d0ada1d042b58c0b17da1b5c299911306d22f340b69370a227444c1a1835d06be2f345448b5904420aac35e830b06421bcc96dc8450fd1444e5f191910c32186c32492db17b612f45448bcd09560d1c88953bb82ea476a9dcc731239215fa9dbc32f07214e6627b815d083215029b1d23d03921c2c9b18758a72f0ac435a53638e0e25d44b9856d0e722f8c9cb856517b6134c8ea936302da05ac0b38161179a49d435a82a718161ae49828b59069a0c9e38988a323d22a241108326a72f4e649cb84d30eda16042bf84ab0a622f6c8ea84f302e205e480753b5867e4ece1148394a7471c2c3ae4823904612e23b4c6d30d721da291ed23d26d14bae09492eaa6d31d6c0e453598c721afc38852638c92058c9318bcca47b2fdc0e4874126b23034605923d0abe2f6c324919106ba0d7c5e68b59062a0da40b1830b1f5e05d47fb523d83924d646068c0b0e822fdc9b48bdb247a12ac5f1856f17da471e29991c726ed48f62138581247a21245e692870a9205849b8c35d23ad4da60e49359181a1d04324919118160d7c1ae8b59062a2f34185836921d94d6638592f98eba07221f2c09f01a1072697c935907ca07242d28c0f25f24da45fb869d26e22f8c21b8554a6d3302c9b49358a5f30f9497c939325f20f949d1938d886221ca97cc1c907ca16946078bf718164da460692ef17b6157c8bc52d790e618643b545a58dce198c3a443e58b4a4d640e483e50b4a302c96b8c0f26d24e345fb52d78d6e1a5c332856f0ada2fb45fb84cb0dae14cc2b092f91052224c96b53b18c820d5438947698ed2151430186090e224ebe92a872c8b4b0f942d2856d086e134c6078c0b271a30343b5861b0e4a156c1af92db02ea2d6418a839106ee0c2c7fb538d87ca15b460784d3086e4e342ad53ada3661cc22d2c1c907ca19942c5897512e62fdc2d28c0f0aea0fb437584d10b8a17341068c0b26d2303438192ef0d6a4eb4295853d25ce17ea9d6c20d035e079c3818109253e04e404080790bf6131c32284a104e218b29b4c6d326d24a261bb87308b4b15bc5f685a5181a4bbc5ed855f26ee4afc4238c0b22e714cc2bf45a58ade2fb4265924f0e0a19942c585610b4a302c36b85330d724c245ed842d0c5a45cc317864725261c4491c88a907aa4a222d2c36312ea25cc9d68bcd0b4a2a229d6c333045a08bc1509200a753465c2a286090e594e3e9988594a5af1bbc28092cd8b9e0f542e243e597c60f9496b8c0f259a4d649b8c6b70cba1b2c3678c0b17fa2d6436986390e5a22d496f93610e262f6c1a6937123a94b365f192d7181e197460586d30e5a22e440c83e5039215e426c86eb271e30349778bdb084a12ac9ab847901860f5458786670b8a173410692cd0bf6108420d84eea71f1974369872d116a4b7c35c936117b647549c6c16102da2f341c1921b15114e2e29886eea70b134c2775375a4aa1c4a9b9c6670b894c4e0d581caa5af4c4c96b93598d8e303296bc3e50ad62fb40e4924f2626)) (q (ReplayFast.packedGroup 6 0xb4e02c8fe507f200fca518051010a083c7e782091fb6068c10a8ff7075e02bc80e83d309d21644a59405985a640641fe901b00b238741fd901708c603b43d8c3f9098d144e3d781de8a130384a4444c187f2408c90c840b080e406c80b80ed08c6130216ac10d0d69016602c82d4877b03e408b42d5a4320b4e057901d29460fe42a081a1815e527c80e405980b23f3c10981a10d961b3c0e941a180b23f3c10980af203a528c1fc8d5f1ac2068480c83fb202e138c2d182d50d6a06ac16981ce85ab17dc3758540834302bc80e94a307f2068428985408343528c057901d07f2357c6b081a1077a0b5435a43bd8a12150216ac0591f9e0b4e16a82d30779068602c8fcf042602bc80e8d5f1ac2068480b84e30b461ad43b0c1ab039d068602c8fcf0426528c01e92090806406c0738e7d0342072a3afc5150a81068604480591f9e02bc80e805f00c60fe46af8d61005a06840d381ab1fb61ad41278509203e0fcc22a85af015a1ec40ef43bda0120e747fb43bb8b4617ea02cd4bd202e0fec80c94bb046e1d7c1de8ee1295a08347ed81a304323fdc057901d2946017c02c805700c6407c22a80b30f061ea427c81bf05820eec804812302f23e74045876101fa52daa5ec3bd1dc202bc274901ca95b00ec057901d2946482480c83fb09d2405a3c3c06100be018c0de87ad0f321e1ca53c119001202aa1ded4bb0ebe08dca5194bf001e0ef480c83fb202e4bf4026804b1e6a39f407c80892959003e030805f0016003ca5343bd8ebe52eca518051046e52fc97e901700c20ef43cb94bc877b017c03187850f5602cc1de81bea97f0184031820d04323f6c7fb81a3058a0474a5481bca97708dc057901d00c2017c03183f9204648642039017075e13a477094bb0f0602ac05980090016110408b83d30f2e16443d581bea97702bc80e8407202e13a477094a300c21e5408b80f701f252de79a94b58a2a04ea3afc2370ebe408c90c840b080e406c80b80e71cfa02241d780af203a0fe427494ad29763b8407c85911e6a0f4c28a84bb26a11d7ea5f90170806406c0738e7d011208dc02f94b500f652fc80b84032036039c73e875f001e0fec80c823700c60fe40df8591077a4bcc2d785c1296e3f6a979c07b0bed1d7e04483fb203208dc02f806307f202ac3c1877f0f521d7c0df81a31fb617042fc475f87f6406402c805707f216441dd875f03464bcc7ed54bf846e52fc00480891cfa039c80d80af203a018402f84e91dc2407c08b84530f2e1e1405954bf80f608dc057901d2946018402f84e91dc202ac3c18795297b047415e82c506323fdaa5dc05f00c652b400781bf296b1ea43c180aaa95b02bc80e806100be13a477094a781561016a298116815f10241ff901b203202bc0738e7d080a529ca5644058812406c05780ed1c3a039c73e80f31fca01ec202901707fe40641d7840d20460fe46af8d610882116c23084bb07e216bc2dd85c10c5a3f6ca5a94b70342068c7e785a3039952d611b8fcf0b4606a40e640afa96a3cd4202901707fe40641d780510812406c206902329460fe46af8d6125fa08341098219042e3f6c7e78ff71fca068c17784c10882118c22d84611c3a08dc0578e7d091a0fc42dd862d013e032a057c05f00c6093c04480af03b91306a5384c0a95b10348118405202e0ffc80c83af07f20f4c2d18fcf0b22102480d806307e213042d785c101da03cc7ed8e1d1fca068c12794aca97303ec08b54ad846e077ca5681bea96f017c031824f0112077c057c0af0f631e043d854b587fe40641fc84092036101480b83af2042122428f83eea9470fe4a51901d07fe4064204901b00f2529c26254b39dc20b14a5754b1a64a045aa57c06100c60704a54811ca95b1ebc3d354a38a7e528c80d8403202e0ff480c8d4b0816408c2e08fdb02aa3cd40ac8ee101f2057c7fb807f00c2018c1fc85fb0b22168c7e782c5034604640e094a98f5a1e62a51d4a32952529c90c54ab9dc2018402f844108c63874044811728a602b2a54d4a300f201fc1fc84c70bf60f4480b83fb2032529e2449020a94714fc03c83f92946131480d54a580f212faa51c3f907fa100c80c9351202d528604480c4a93f1434810549d812a03840654de3a32e47a46f1549b8fea1fcc8c691971bc55266380869110ea1fac45c8de28d231a243489497a4ba46cc19054958d9e04b4a49c2e305ce524610881cca91f0aa417f82caa7ef15849fb52fd807e4bf2a46d23100ca1e84407813700220f72a45cb71068e29da550c351068a2a82a44c0950171521e26c8528a90b2114378546f905e226aa36d46d28dd51fe36b947ea9070d5454a54818d9e0a8427a547f8a661402a3ec6bb0da61bc444c88912662465c2ca947b8bfa49723bec77d112151e63468320a8ef035c7f4547581b239e2a39c07b00f20c72a38c153063551be1a48a9ea8db0d541a38c64a8d7020418d4d4b881e352aa34c845116d519e0d181bca8cb0d541a4835314cd4ece19f93b306751416372836f026a066c23b8504a8c70dbc812546182a204f2753c0e31d4d517e07180ce8f3f0464992879ea8bb1994316545b831e39f2a24c36f289151662558c76a8af07fc9185455871608a493686a70681514e3c28796a8a30aac1a28322a89f01e4151544d84520d02a23d231288d512e3698730a893) (q (ReplayFast.packedGroup 6 0x1b42fa4d2783d609e250dc0ed097d25e610881ce92931b0c2c982ca906b356c6aa82c51a5520362c4858b010217b603f85f48b8703cc26245238d8a476a28ec16b02ce00ba28dc365268213b699a83a480af1944369925c80a701140298e6e80ab184c30d827c80a7349469380471d1a012475c851b0b8613b4a6880531d9a3b12029c51d0b22148c0238e8d298e3a946928d2700923ae428d85c309da53442e08ecf0b5e015c02a86ed0bda203441a80532ada04ea28ec523008e3a34a638ea500923ae428d85c11d9e0ba4745851d1d8a1bb44a48a1b037623ba49ec1af057514760238e8d1a4a349c0248eb90a36170c27694d11d9913b60248eb9008e3a3428d85c11d9e170c2918d271a4a1a7c36594c705d23a9474584ed1d8a02bc2758eb3127a398a28dc0471d1a012475c8d271a4a25e40f58029035e52d428d851d027552d60248eb9008e3a344bc81eb00523b3476291f91d16148c36594c71d4a13b476784150bed13b636595670dda3acc4a484ed058a398a766c155296925e60248eb9010601fc4bc8ec50a2a0fcc015813a92f3011c746820b1d4a083476785230dda252417f89788a47012475c85230a3e3b32291d56d2ad61b3c0238e8d00923ae46938d250a4555b60a88e8880a7012475c805300ae13ec28a853b1d8955ae09680491d72104c20780810d9e13d4ab4c4d109ae04eaab3c6ed0b26286a49ec2c50b2624f2291c13b005653442e183f28a37146c29186b48a3b020403f851caacb082c0f55563834e072a2e5c209042e172aa3fc4cb28fd0ce615b822d067155862d6821323b12ca625984af165153ce35d94f2aabf03a4237555d81c64e9a941c6b325051806315822d045e18029f6c37110ee0c1c9f688b6aab704d47c755598dbe4972aabc58b0dd650b2391c35b0e4550b6268942caaab22443795553a6ea1cb29edc1bb27b5004e3f88012a2ff161c8bf555182a204eaaa7c6b30aa246141a0554da76249ac93d554b8dae1584299871124921bbaaa4c4af0c661584aa3c7670e2155162d986ef07aa14c4292554387da50aca9a852f0b9a48ac10695418052079aa9fc56b0ea154f609a8f40aa77054c09e5539a4921bcaa9bc8ab10b219d2941c55d087a4a0aa9ac3ed0dd61492a99c5df0ddd54c61608596aa5f495492852138b16484aa96d197260154ae3ee88bd24b946fe36591bea9f318f418581bb29f154a609a8f66aa4f53c437755258dde21442d95523a4ba182c19055218de2547e422887eaa3b0a4411f534786164d1a93dc63724f5546e2268242a7b7523c15493daaa33084c0e955178ca20daca4c55158ac22cfca89c83f115a1c5aa88c30706ca4d04a87d3350741543614883a0aa17194431a84b30ce954261108320aa0f069c0f3550584320c6aa6ac6510da6177ca6a925caa0710c421d83d2a38b0e1c8e254e3a9c622e2a80c3d10c8e16b416e84f6a9ff0b74278485790ae21f2a7ed485116d53ee2ef94f98b2e53dea7886f09bdf0f446f784f109ee1084a7ac4d10a8153ce2ef8594a9e3215c449538fa71e2262a77c15d29db03c40cf54eba32e4972a74c2b502420b8aa73c4d327a553962e88594a9c7216433b54e18d820d3438954dfa4d21cb2a6ec16d23a9536e1e884f6a9b305b4a6bc4d923a553569348674a9a70b140de545d87e60fbc90e945ca9a3042c08486b4a99f53143b2447381f20462235c4730c3211aaa66c2b7045a0cfaa65c3fb0756045c3cd83be83bf16c40ef54c9800a02b2a63c15304160c62a62c7af03ba092406454c38c3618ac23744a58d9a16b2224c44909491f2e331875085331dd43e5829894af0dd41b3836d17a51e9e52b904e8a27144c3d354c1877e1fc43c454b3a96617e2a5fc0f3098d52f603c85409be737cc8bb54bb81da1312a5bc083296701fc2a054af85a6131aa27c07f289d52b610a85f3063552263c180ac94af295ca4493d582ba4f549535489a91245aca55d1750af645e21fac41507e94d3e334934ea9471a5c35284f2a93f184c310846ea91303c493f928f0d2e1a940cf815d02ae13ca3cdc7f10f354a9e0ae85409f9f052ca5c4a57a63e413c93f916b1f9e0a44145936d263e295a90cd1e9242f1fcc1d152098ce645f252bc4af14ad40660af831aa02f020c03d84c49f9f4db49534ee1820e48aa73ec083054535868ef92bb0f6318cc36083530e25175609a94611f1913061d48677091721643fc44838d92476a169c45d08ca18b214fc1fd006a01140a2923083430864a14405b8346016c02e87b30fc61eb40f083110ba60702057c4e309ce1ad202cc05f00c2528c057901d00b23f9414f80f301ca03ac80d8e7d1c3a0ff420180892032405c2748ee1203e068422980ad0f061e5408b80f701f204ec79a429f80b23f94a5183f905a6405c20383fb0806408c80c901b042e482401c84c1098a122c246848308e2186c90b85c105020a7a260c2d3202e100c3d8901a85a701647f294a3007e0b4c80d83fd08164064811821724110b4e01f80591fca02bc80e94a307f20b4c10b8085009a012c79a8e7d09d23b8407c94ab098d0b4e90c82d3088201647f283f9007e528c0288085041e3f3c1048fdb034608547fb84c11c3a408c057901d00c2017c03184e91dc20b14a57811d0baa1e443cb87af0f0a077c0568249010e022473e848d0199) (ReplayFast.packedGroup 6 0x2d72b2dcf4d0b4e207c2d65659aa3e1bbab2bc31b05c9595607282a4aca718049418340aca316b4ab081caac9f0ddc83543cfa4de132c1e788b4ac9b1aecb1d92db27c1592e945887aac93419411d8e52ac8f173c33b564584522d0ab21c28b29c5590607f813aa3db0abc0b184cb23da4f82b1fc6df232e47a492e860b25c558f631c86bf0b2d58ee2ef961ea8f71b4c35c87f50fe64b7c8cb947b0e2558e626f851d0aae1564270843d005d137e26f843b0aa9587e36c961eac6f538c369839d2c6b177cb19d4fd00ad58b610c85faa9c7194431880570bbe538a9a3c345037654243e693468fcb0d14318962d0fca5422ac4c65106a20a44ac4563186a20a1410f935aac5f0d241119237260e4b8ab16c1bb044254723f7c16320d61cc430586090d161fbab15c41507dd58a692a9424ac4f1b0c2ef9552aa43548433b5559a8d2015a3ded35b0f7a22ba9bad37524b95426155834b2a11554e18086d90de152be07694ae8003011400053658e124d92a80c6332ab11ece0fe87b29063052c41841bf87f606fa0f0c1f903c14fb636993eca9f31b0ca7c4def8d9637ba397c6df0e5d1e1e20687869bc70d1c6f154b38da6554a366c6cd2a011a4621094b28c0f181c348546d8e1651b2997c6cb265d58861579620a91b0554a464003828e000a031c14900c54c5e0269316848f0524123559f880e567a2dec20d0b79568e20795a2a8cf07cca3341df83f2077aa69c1fd29a54e7e36a939eac4b03acb0a561182aa5842241c35f0905005e09280168777084c1dd55d1841a5742ac5c6e92b1553ce31894f2a2ff19648bf5623821248aaa50c0d5294154ae10781cca8ef0364a3b547581be51d2857c633215d506e319941aa7131b2c9c448958db622520f4c20903d121e63808878aa0f081ca8340538086014a3e5c6e70f954d463249190a46b103c9a84411882248d28d1c1a723453d1e2078f46961b00f4586472f86fa54ac397562184420df4190561d868a0a2cb0e55fd856a57f2aacd3752ab1587e18386f0a68f1af49a3561d86ce543cac7561b88621562b0cc5fd0c0a525a981c2152605585e1e980270171585610782a4ac27085c2fd56118a2e04eaa46c50b02751e8636585aa800713fc07e81368003523400180010f4204dab07c045028e1ddab06c47701b21e0c3bf87fd0f160f74b05c00d01895826073849126f9581e33684a08f0f08140a68776800f00dc4008777000e0efa007c00f0f0d018e162811c80c348e42f8405f80c2017c031560582ba03c497e56038f2a52e2aefc0ed2bbd580605280a30c5957fe07884c6abfb0acc01755fb8922039c25f55f98c7e109c2b18456a62f054498b53978e124e5aa88c3472a2157de0b4816524e957d62d08beb81ca2faaa5ec42508ad1a2693586788d0f10441f8427f80fa52f213bc27f0c4609da308c6890d0e1842af9c5870c9e4a2aaf8c7250e4e1b2422c45238c8a148aaf7c5590ab613642bc55ed81c64df2af5c4d90ad615528e2d425238a1e9445d55e98c665382aa9c6b92aa5453e761915f08ee453aaf3c6130ea10ef60a183bcabcb147c09d55e380fe578603d819eabbf118c05c54b1a962202216ac3ef2b420fca087c10f05a9577622995d981125762aedc5f1237f191c8df55d981aa02b2aebc3ab07f60efaaeac4130109520624c949c8ebf05543af40178046007400b8029290156660ae95988b7b16f42fc48318a7652c441855d383d6422c2e255d18b8207aaae7c15f2b5957360af95cb88421502174c6cf05d1572606e84532b8f022c05655c58dd215bcac855c389a6156aae0c15d2b7f038c0cf55bd82ba067aaddc15d2b5556e620e95b78922039c26255b58e821d5aad9c1550a8156c622783beab5f134c2ab55ad84320c72ad5c41d0a8156a600b801d010953060d582ba802b005400d8084802300440048455298202b2ad3c4550159569603c807d29e91ea61d883d2837f01241d58c0480c7018c11b800f037e1ea43d587830f2e02ac0048116ab470ebc6a583ef2b4319942e3409b8132026c316559d8a225672ab1c2072ac51de60198778ab3f0eac2d883deab3b0554a1f559b89a214baaccc03901d20212243c487092618b2acbc41d098d56561fd83ab07ba564e1df87ff101156463348750aaf71124216849d293e19b4abd558f868a0d9c44b558d8d721c4aac5c56f2831378e1b582211bc54c7e2b7931eab131b7c1b882ff261e49722d0c26304da18b2123c0fb058a046211ec23d0c0a091a1ddc41b07750ba62d082e88f67068c3d987ad037a0a140ee41e1808e10042d887750f660782a2bc035028e01142069456ab0f125c919480b89324df2001c80b2462000c1ee5585881e12649a85583813a49d2697cd2d1aea36841648d2eab0319cc6b3557f8586052408c4c8d8ba23232a33c2c928cd55f6070957b812a0322698c08b0155347e06f80d71a3d34b6abd8d31058234b2abdc2c3058a35daabcc037006a35e2abbd5770ee5529e3bb87730f064c94a535577a64a047216dc2db12f155ae209956aaaeb0204041831ca9ab18c4a6a5573974e174c5d749798b12163c4bc47cda3d21f32ab8c5931ac555be3a0875aaadb16242c78213039d55ae2c5858d0a1a0fcaab3cd831a760b146d554c7882e03b423184c6a96b22d4766d18d06453ace2c4858b00de))))) (q (q (q (ReplayFast.packedGroup 6 0x97c23f88710f8d489e38286e90d6a14bc91381552eff534409c49538772173c99b42f78db2011c022895306020bdabbec75b25cd1df62c2877d2a655dee8c6822306414b7631a92dcad43194c25796a0ae7f1bacb9f577990e65d1e30c9190ac4353c4ba3437d86fa5884bbc872b23555de6363837caeef0d141655775875e0f4a2a6d18d250e1532bb9d3d504fe13dc01f881a86fb1cac3ab837d063e0e4418390f1204a5dc6b4491fa8d1f1a3c125576f8d06092abb6c4af0cf15dae25986350cf15da62b0856515514e2e36592c307a2173c9c584eeaecf1584a03576580ae22dc42294d50af654caba5c047008a0beaa11c6cf09de13cc1e6974a8a9b508c2a65763821e0aeabb0c3d309ed5d7e20c9502aebb1c0432f822310e95d6e35d82af060206eca84834b2e6e1fa2aa9c6bd2aa55d6638082210c6e21d2babd4f32a665d561dc853109dd5d4e2559130aa671aeca995751908a1832ba7c4af096631b25bac4b316e95d3620c84f6ae9704ac0425749877213daba3c6bb0c76165aba2d2870a9120e6299857c8fdf20e48d987eea2ff0c1c17a47638ec60ef2289c5d922fd07060d1851303815d0e18383a2ac430df418383432c7e485a922d6210fba22f492257418eda46d2b9fc3ed0a5d4dee2ab85590d3a4deab9ec6eb0cce171a219c0b5086611ba44ac5d911295cee1dc9526a86f0c04a1b5619ac324dd2b43c56d086e5a1c9475739821204fa42bc5df10ad54063289500ad27198c373969289c304fc6a484e0ae6f1f441655679acf21732b9ac6330e215cce1f383b68e5f088439752cd884a19d49668478ae63083413b572fa9a204fa38cd18d25be1c64190572d883e12fa945c2232515549e2ef952729e51c8e1ad8b430c361c8aa9ac6eb07da54d4770852e8b6b076c2da572b8da64bb2937c65124dd5ca62c585f11bf51f4e3e982ceae4f19248ed5497870654221c0c3810cbe088ca4b5725aa7e1884af5528b8cc2109494557238e961d343348572aa47465c8f49522accb05ac21e855c914b0d3c11086411149598e0e596632cc9339e1b58ce6ae4357ac31096faae3f1ba435a5705ae0a4834b7d571d9bc61ed2b8dc1b50595222e18586d311155b160cf96c4ae3313642b5855ca76b05b49da5717860e5b42b8ac16d067e5c4e315855aac83476c30c95eaaa7f1ba4a9f414f829e5902b88c8ad26bd50d61429434ae1f058ca0f85468c0f1bf4303525b8c6e496ab7fc75b2dfd222e1a891888c1b1fa430646078c0e1a5444587dd0c1b22dca9146078c1a181ab86c2090535473e1ae816d239d5c2e382866b25b15c260b693faae0f10c4af557058dd215ac3a64e7d80fa39f2947c56d251d5c0e2aa86a50ea15bfe32496feae030d6419356ff86ba1c9ab7ec16d23095bee2b591a6adf30da419056f786d20c92b7ac2b106b25ba2b79d249281d4f5e0da86c527ad5bc61838365281e5bbe44e87fb07455b5e1ad96d695cf2b7c2e98ae6addb0d949a356eb813e129ab6cc30b2db15ba61c59382adcf1c0415786d90efa503ab72c6630b8959f6145967cadc7216442656598c9e176436a9658adc319142d656dd85165b72b6fc845281d5876185961cadbb195433c56db807e00f42d656d986a21a32b6bc38b2c8914963748524adab0dbc1d1540f8db2503ab69c30716995b46801836f2d9f1d047fb44e189c2474ab66c43108dd5b2e0b6822927351d8e3b18796a3df054c93245ff86921bec1b282af0dca17fc8f78712ad93189435a56c7abfa1ad2b35c4370ab111b6323846c867b08a41a0833d056e0ae4b358621087a10ecb34804f005d5b1601c803b03094e6e158939aad87102c3bb56c1843e5472b5fd30727615af60da823ead77013c02885ccad730a2c1d256b796020a1453956b595aa0a1459d425b86e6096a2dac64f0bb21b542da550da7624aeca8656b38bb21b5437856b1962e2c64a158b1ead5f0d8cae2550d86aa54329a2c02b005a4d12af9d5f310f55ab631e8594a5b74d0496d961ead570d949f056a989b21ad21e4c02d07925942b2cd65924f55a9e329950ead4b19242415013873a404ab51c0eb2ce91a3631b81bb0bbe53ec2cb868d10b55a8631885df0ce9543e256867490af53cc42b8674a7e30d1ca879508910319543e2885911024fc493d565f8c9e1764b2f569f825e14ba9f8c1d527e15a7633186e70b8d146e148851aaa230a44a88569b85220e92b4cd21927c15a5e11381e503655a563e585f0ad2707542e34447888e19e2b48c02b02dd5a3e087816ead1b211437c568b876210fa96ec65325b9214618381db10a15a2603d807906355976b2e8bbb05fe3042b2ec3072cb94a0e1c58229067918063009283067d33ae2ef8ceaad0f1a942ae568588be119c316544d87165132a7dc63129f55a0e31885df29e6215c33b56818c261884234567f883617eab3ec6550ced59b62e781b50b4d2d265a4966d15e559ee14590a2ace359c45de82ff182559e602883eb005d59de254846aaceb085c1524b4985220a145a456738bb2336ab38c30b060e2d7ab37c0f305494b86970862b0ab159b61458a62acd71acc198855aacd309e49148280accf489c915852eaccb17e42d351d9aac217e48ec5663aca2020c20d81cb0b4d214636a864f0bb216d442886f0acc318dc121565fa4f6547cb0f565d8616) (ReplayFast.packedGroup 6 0x5e4ba342d1851e2a6c1a881bb183e190c1dc859910be1f54a478bca85974cc444c919f18b10a3e1e78c45271a4754218828f07a2313415682d10596316c32493512d4a05ec5b58a9b08de18f425491bb0b061db442e42cb87a231344cd83cf188a47544cb83cd0772059c0b59275271a134c38382cb16d6539c0969305244a14e49d88a9a8a7318e445593310b3206d49d282e485970f441658c4c85a30f4462683cf188a4754269853129ce13cc5b5817926a2316c165c63906a648dc455933123762a6a156c3cf188a1b3c3638b6b18b2316c18583530c722c7cac68c5d115215ac422972918750a3e1e78c4508624754269899915364b4462d8355276222a445688af0fa221143b687fb2a8e1b2c3678c4d16d63164a7c81bb0616467c2f285e707520b2c1688539051e0ab43bc554789de13dc29881772cee160a968c6c70c924d4427b818308e1428e456876d1156204c269855b08465c427e1c3b909dd254e31f855f0d1619fc7e1824a88af21244239287232e092c3458730879f31641e78c1f084e157c968824b0d161324851884d10962124998881310b2211496f93e318b61b1c62b8a9b2eae12cc31a8291189a115c4a9867ca1470f3c60f855f21454fde2598c56a5a34afc42390a3a5a2315a84cc6c12a913f1635f954689835804b4743cf879e158462d96a516d62a6c62c93510686315c31b84c0963f0ddc9a6944a89831af418582912d7e1a341d484c1189a1fe430591bf0f765af21e7c3cf163e2f2c1b78fc518b6589c45688af0eda1fec2bf91df0a622dac9e984d109ae30ec09f81351f1e1d047b84fc597965a945b58a9b18ae316418a82ff05225afc85190012212085c765c0ef05490f3e62e8377079e10b45e58391284a3b2c80f43cf98ba150c6178577277e10a432e9049116a22ec1e792df0eda30ecb13857f09a2316c29886c726a23c6e0bf84f29d9722d445d92df0eda589c2c08c5b09521924b789350963f45e458f8c5d06ee0e4489c4b1fa09a11049fb84d10ade1ba458f866b17961d2c7658f930a2205449e9819f16d601ec17f831322153b2e84c8ecb031e3f140b981711cb63c6caec945fa8a60ef284cc0e304ea47ec84c82ef22152c7e6178b1f0186517c76553f798764fdc7c9813517954fdea30904ca2af213c93b93f720d620fc33f85fd22ad5d5604e816eae770d4c5b551bb87720f448dd8c4cae6f0c2c35e86f0ae5314cc8cf52dd85224b72b8dc6d30e595c662b09358ae23115cbaa857cadfb06c415d56f1830211bab6fc5310b055afe2e785df25863132b36c4312e31589e4418a9aa607106401f804b01ca4c0a9c7d39f0ba64e3ab10c6bd0fa22114a47966d2aa504560a580fb022953fe1a890e4a7134e342c4932f244a4e22a7dd6fd1dbd53de36782e6a7870bf49955363a7fa0d5c0dd973711514cae1ac812d25b71b3c9e14cb584524d8a644c83f2e212b3e2658b3e8fdf58f499593588f9f46fc1e894fe8ec721643f5469589e213541e944cd81f21de21d6c3492f110bdeb5f934085eb14ccb6f409381260bd4385831f0eaa0c1c18a8365072243c217ac0930d7232241be8365060e0d24bcf853129ce0bdca868acf05ea2b6a17bccbf19a60bd626585fe83734964ab185c681271a541be80930d7a1fbc5dc409399121a5404997a12de20d0c1be830703725444bbe8ae483730df41578cdf15e62ee496d93410b9e1fa492c87d12e35024e18382af0e021b642c286bb2c4253dc2ef80370de2224c44483ad055e0df435d86d90bbe1bc444887d705ee1c042c28893111216441b29511196a29e4266962711221f5c44987cf231a1b6435d94fb03720abc1b283452c9a0c8416682f501261d8a34ac6952f420d7cb78c37d2de2544466f852319e95bc657c852315c91a5634a84c92de11a5635d858506fa0abc38086d911121a5444987dd2c764d0457956f18d761b3c1be86d92e765bc41a38af299130c7c644870b0eaa5ca418a830706920d848725729ae523222bcfc6b9281e224cbc4d18d25be4b8c3028712ae53134435c83492de304b436784f30a625bc2644c37d19121d6cbcf86bb0d7a0df4b8a92e717595c561af8f588fdf544453c41f387061fba0e0c1f303815bb62c49728ac870d74b8a43c98c8e0f22b06c3752c8552361fe960ca84f18f4a13410b8216523276fc35d02da0cfc34f97891dbd533e02394cea60b1a7c982485b8696216a644c37d19125e7c1be875b0d8e13447ac92e706be0c1c18a96ed29ee337ca888ae4addb442c1dc845509ee060c72454f7860e1b64b1085df29ee53cab10c37d17725bb45794c958ba658849cf485b8c7a509c0dd885a99131d6c1be97a3192a3d64973835f19115e8e99697a186fa5e7e57c951119e95cee09693d309ee14c4b9d579d8c7a174ca1394f1273d5d6e2e98cdea7af0d0c9a846f58fa2211416593d70de9469e30991a6996b0df465a8acf2eb62e6abcdc41d097d32261be8b8319125bb455956e58dce5b92bccc4a908dd5e5e3a4920d0e995e56113838caf2717642e98ba6af234a1c443578fabd6470c921578d8c8a5b6abc5c075007a00ec039831b05bd1b26364835f2c8152f625594bcaf1318648ed57878c62547e2ef95332a3e5e0abc2c8490af95e0e32984af0ce95e0632786748b5310942d4447f8cc6171cb7281d507aa)) (q (ReplayFast.packedGroup 6 0x4d5c192d1d5191d097e0088cd104460dfc19287eb0f8a11fc2b596fb263e16943268ca919ca030c12f81db181511fe19287e90fb61fac3e2837f044600446688cbb08fe4a3c654871b15dd11fe3738c0b19ca076c9f4432586fe088c1248701002233442678ce50dce198c94796fb195219840618325191e12f421284ab0b524d5c23f8cdd102e20742f7876f04be07542e683ef004e034468e83170c862bba267c4cf18150c961bf8223002233448ea932d02c20c9467844cf8cb60dfc111801119a2076c43c81612d0e32a4061825f0f861f1c3ed887127d24f9465d966d191d09169a08aee80232bbc1228c5f002233cc2678a3786d621da267c24518be004467997b5059e5e7c5da42cf916a4634a4b4245af6a0d7400891b12f6a302c1ae8011176a1d6c18a82ff29fd0046bda801118be0d741228b452dea0e2c6058bb5062a0dbc17f8f7321b5091612497b50022317c1ae8f5926a22bbc14e8c8f050a157c60590d306da1d0485c4011af6a2bbc0088cdd0c8a120c11fcbb518160bfcaa14011af6a523c577834700222ed4b52835f191e157c89387412c164452008c347044228dc00892e3181500460dd86c3055618f41a382210fd61fa43f693310f761f4441f94270b3208fc1229777059e081420383090ef203ec26780110a8d523e57783472e2a4b9c5da8cdd0d8606ec60593410f9a523abdacaef2f6a2ed4678856127fa22bc3fd96f118155ed6678856115de5ed462f97b72dea5ee695e8b44af6f158467997ad06aa5ecabdaccf115de582c1a782210ac25ebc45191e906420abc60557b399e621dc92a97aeac170d946054f7386a22bba407c0650eee203c3c7960b07bd09766a48f7284af09743058256a563158c9af4eb7968a32a49588eb6af5f5ebc38b53e986f64fa260fcc0b06c60e2c60f8c5eaf6319a425357af8c822bbabd6c371181521de43b8c0aaf570d241a28cf12d4a2ed2bd4c6850e25463e370918ead8f1b3c3838625087a5b1ab64c7072d921572bd3c4370ada21cabd2c6a50aa21d22bd1c0b508e15e862c585890bed5e7e367978986be46aabc3c6330e250ece2e685c7076658aabafc6450eb95d5e10981ccae8f0adc1168340aa4b186c8c854eb8cbe4c34a9287f30cfe53aab9dc6cf05ce0b8c10893caae2349b414e570d879613da8c7c659231d38be0dd8e2eade30dbc8ef56dfa0324f4ab5fc097005d5aa638396a8ad7b0884b4fc34706415a3e367803d00760b92b2bc6cf00ea00f401d80732cad2f2e58685cd1796171a245c48b0749551618386310bbe5512b3bc6d52f0d589e2b291e2aab30d24bcf5547a5765b52983c3692e854a2e3ae931e911b0d3c4469307246d4a262c2928b10f64a22aa2c28b0caa5482aa1c34726824cd4b6a45a98b0a18ec2d49356a74b1b5c1ed8659274954969d892bb2619543e80f904d0e8241226fec6d71bf94a263299288a5171c0494554fd8daa551282ec30720b951ee861859320ad51e607282672e1951a6924958c864b0d24192544f8b9e0f54b7253a98da64ea29fbc383069e4dd29dcc34906d64dd29d4d5592a654e962e99524a5bb194436988ab1152228c42c8845232e19dc378839b00ad4a262ef950e933721644cd423f848a036c11f51bb869230aa851d2bf27510f9e1f3849c9f8b05b4b89939a9c371b4cb9594692a653386369928898b30dac62c4c5da4aa41aa62dc21f062d316683587310c1651e262bc07d0f3f02040cf45b781f2050c3cf42fb8b6e0bec1ea969e989b19448354c45826a067261dd3e5168930be2e89780983f0d249f04bcb882a084c2fd4b6b86921c5254dc6652a85266e1ce867693330c1ca3d83a290bf513c43744eda77a0d1c14284ec90bb05848ca47d5870e2f3a2f2c6d329fa5caa1e7c5d90ba23382168c37727710b2e25991e4855b10dc2b68554851f0f3c62284d3051e1adc1568c5b0d821afc5b58c4d025a13dc54d83d10c820d5460f856513321c5a156c28f079e311426982ad0ab60b4429882cb183e5a949688b6b07a21b0c62642d18d6e0f3c62284d329ce13cc5b581790d86148c62642cb879e3114165828f0cfe0b44617856d18ba0ddc39888bb0eda4fdc2c142d190ba2a6a156ca9b051e1adc1e78c4509a6186421b8431232230bc60f84ab05590b2e147867f0d6e0f3c62284d326f221cc29c8c1f09e613dc2f2975e855b217c3ea96df09e50a3e1478bcb0db23162147c3cf188a134c1478c1f05961b2c3638c4d18b60ab431d85650aaa10dc61784ab1f890b2e1478c1f0596316c31f856526c22664168817102f2403c096973a85a30f3c62284d30ab6428c21b82d0933322b43b683cf188a134c27989978a6215fa165c28f183e0f3c62284d305963134291885f0bca13ca42fc3431536307c1e78c4509a605e40bf855b086e10f461784ab18ae12f414892dd1f3e3fa444292290ff63a040c983a48bcb0f3c6228a9b0a62217c29883cf188a19142418b6b0a460d0c269855518b20c2c8cf8b1f113631743b6856d0b060b462558c2e85970f3c62284d305962daca73812d0a6213dc62b83b92a4e3162165c28f183e2a6c32183cf188a134c0dd835105a213bc27b8531059616642f281790ab6217e21b8c2f10bb12ac2c187d5909a216496e8c568bcb134c8c886190ab605c40bb900f08aa386a29cd5af10e6) (q (ReplayFast.packedGroup 6 0x262427b9191090619843d48343125a2564b1088b68b93261c033804d0a621f0c4c887c71092211c2e49287232e2624125930109925cfc14747c780a2012c2be91b5095211244c447c3930e019c034806f10e610dc4c484bf24790b2e0338051009a0b2c4c8877b135e180426c852f0dd60a3c4d389590d724e344c3837125391dee03385a88dc71ba426c833c8cb310dcbd844a78cd210b425342cb8596261c2b0806700a2012c29886591312112421684a9094e15f43348665108e1dec4d746598ac2019c29885c90afa12bc4d145a980d601bc2d485408b9310a4028804d1092211c9439197167e221c8e884c9131a26bc374852e8597019c028804b0a621724224898909560b2a2e4c53109520b2a2d4c6e909a20cf2165c5610ede5e12033c5310cb2262437189ab0b9226442b085a9130e254c0338669059626ba033c5310cb2262437189ab0b9226442d48987009e007400d8067003e49843e188a3257e110c4c6856f0a1e59e44d79301051d1f0e9f189a68edf4a1c96f824b0d064ac22d4c56100a2012c21689a30c661dbc25084a90afa21344248859250e4b7c3888683287616a23b7c42d0ac2184c3348665091e26bc1479301116a4b7c9ac92d31329172632c898900d601bc3b745a993460144027804b094212a433a85cf258617242d489948ef754b414742cb8c9a1cb416589a28edf15a42a046e38c02268c37189950cb22624298856f135e386c4d3471b833e3e82371c659131201ac03785410ade5df232cc65900d601bc29889a70a821b8c97389ab0d724c844c392c30b9e1c6c37788911136465c3b68661135e15ac4c885610afd1c6e36986d5135e156414746e380d6269c034806d12b21d6c0cf831b2e2d198632e971a8cb319644d78531132a156414789a32cee269a32cc9950a62269c35d8643a7da2562300c06b0bdf01bc2a045a98ba20a3a2acc6630dce5aea276d03308ee40ea267c6b90c66194436984cf09da0e5c1cc952089db133c35c86330ca21b4c02b9633133622e2267c6330d724b74ac6447f8516122cb6e43f78c82316a1edc6df06e24cfa19ec04d00a214ba194c6a72ccd0bee1c1942123664a6a167c4ff1f2d097e02895d484bb198415783650dca076c8c7886310d646343b787e1269649349254245885a0f1cb99419d802233440ce8c5f047e5374647423f833a317c0088cd1147228d4a7d825d047e0d8c577844100223344678875d0aca0d54bd9856d0489097611f836315de067462f801119a228e451a94fb02da33c4300856506865ecc1c597b8847f067462f801119a228e451a823f04ba2bbc0ce8c5f0022334451c8a3529f605b4bd6970919e233cc5da85650ada4ff465488ab10320cf461d425d95de11040ce8c5f0022334451c8a3504ba53ecb848cf1176a15941ab97b30ada32a425e975284bb067462f801119a228e451a823f82da594a0cec19d19e60e0c43b825d0022334411f819d19e633c43a9838310ee22d48e1918d25be091442e91d4848b32a464784bd259108fe1228cf1047e097612e819d19e60d7c57782cf17690976363819d2355091611f88b525be09141a78aee848b004466897af246e159466e932f191d08fe0ce8a3719e506760ce824502c200448ea8cd0833b09740ce801119a2323c12f856d0e8232a425e83690956406c9ea94e7047e2bba12fc24502c20044ad78cd084bb09140b0801119a215ac65b4245848a2d14111801119a209742b58cbb06fe15b465480c30652302a12ec2fb1976097c654847f19ca0f6c12e82450022334475b84df07ed11fe1228b450f960d8c2768aee86530abc62242fb848a2d1412f8ca90cc21ba460582af06f221e43f587e90e661f6c17d87cb063e0e3217dc01119a2136467286e303b60bea192c4d92a69097e0088cd1055a00442698cd084bb0674008825d19a109160ce801119a2091412ec25d0ada1d04654832504be475425e432580223344255832484bf0da47dc425d8022334412f8ca9065210c412e432980221564668425f802259ac668425d991e12f42558fbc848b302c0088cd1048a09742b58cbb026a0dec57784cf26810976654819d002233449c68c8f097a12ac3ae88730d8e40f430c93ba848b19ac0088cd10ada302c122953f19760dec09a825c848b00446688c0b033a1d74577954305fe2ed412f81350489097e6058aef26821fb43d28363032d09163648cba833b0044668825f168a06742b6968726d6058423f419d8022334412f8b450cd65bec65d8c0b055e0dec0ce81d5234a1f648c68244833b097c5a2819d01760ca40b08ca90022334433596fb1976302c51c8a350b52134c8e985570ab6323c25e8745087612ac1d996c719ca0fdc5da831507b60bfc87b45a98cd61d2c14086a52e250ca60088cd104be2d1433596fb1976302c09a82af06f611fc140821d0652133e3f687a5032d11fe0088cd104be2d1433596fb1976302c09a837b032e1e8c8c693e1183e51441a195f119e106760ce822115dd0676654801119a2097c5a2866b2df632ec6058135055e0dec0ce816108fe196467286e70b9a171c1d984152442156a23fc01119a2097c5a2866b2df632ec6058135055e0dec0ce816119521c0423f92e306865eac64784bd084a12ac9ab85a910e233748f98cf10aca18fc6f3877a88ff004466887eb1032) (ReplayFast.packedGroup 6 0x5afa10dc20904ce086a605c08b01b602aa604c08901552f7e13493a6976b044c6784b4b859204625a0c0dd0ee52c4e02381f90ee52bb62c78589292128dea328b5c9463002c05548f782a2067a3e0c6c30d822b8a32dc03b1975165601d8c0a872b174c2e8819c85b3012c027828084b30b641b7825885b30b642ca875685b3165460a825906c61874313865b18b60e5458982811306162460182d90d621a6c5478aef06aa36146df81bb1ae22d7c68e82e5160a0d022cac65b1462165432d8aef151e09642c48c0305b236ac6c18397037628dc6de45958b1630242c485951805196e2c58c090b12300c12c82d90cb616546d5839b1b39196e12c83630c3a189c3e0827916260e561b982598b120964601865b182a0e542e786bf0b1630245478c45181d196e1ca8259151e196c2e7858b181216246018c130daa53e451b465b872a09644c1858918060b64358858f0d362a3cbab82e116be23dc99d43958b160964604858918060e542cac5d318250e5612c8589180637141ca8c15151e165432d8d83037628de1af8b5e8cb716242c78aef03a20d6c5a0838e8b2b0b646d5825913061ac434d8dbd11ee0e7492682e0872b09642c48c030c721afc1ca8343246e22ac998963d0b2a06d432d858918060b64358869b2ace472c5af465b8772189430a81831bea3444238845517bd0e5612c8981130636f41a48cdd17a5096612c8395146e2ed4576865b15de0b64358869b06c20b940bc818302425a3c2c48dc7169609a48c54c5b8b16163c10481ea9697289452689af11f21afc17b4aed84b22d2c5768391176b0b6451b83950eae36bc1ac9670969728dc5a54bb3ad1e25425a5c5cf19d12d1669f818f1a292d06313861d0b1647e41c88278960b00ec2c7858d013a04040174aed8c3a189c13c87c11b89298e0b1856127bd196e51b875684b309641ca8aed06b2298c2c48b4105b2163c0e8865b16092bb612c8a37169616245a086bf164e0bdc5314a37872a0d7cb388b450b122b942c58aed05b2163c0e88d75146e17442f88daa968b59c42c482d90b1e07446ba8a370522364c51882d9176a36aa518cc5b2ce91f062c5858f041a07aa1cac7c11b620e443e082d91b4228c41ca82ff12a233721cac6b11b42162c34d82e105c647e41ca4a31809a013c6a047c18c2a1f045188955232229341ab834d1c3626ba518c7c111ef23dc4a88a79068e33745b948f786a20d1447b8cdd15451f0616c86b10d36464a1cad2eb1a8109662c5858f049207bc12c838f1b1a076c8d283951b620d1c57643958b16163c12481ef04b20e3c6c681db05b2368c17f8bb3072a0d7c67743958b16163c12481ef04b20e3c6c6858903b6336cb1791a484b334641ca8aef04b2076c2c5858919b61ac4313833f05b20d645d98aed0cb70bfc0dd8d7484b31ac43138395067e0d0c68c82830b16163c12481ef05b216246c482ff06ba0d6453c8bb3175a2efc10f865b04b23dcc3e043958b16163c12481ef14620e546c64a318492162c5a281db146257da68cc2491b0e362c1ca8d5f1b2a55741278d189b17092431386b1072a0d026c3c58b0b1e09240f78d870b16163c12481ef05b23624183828515ed35066a082ef1b1549365778d9ca34b0a3c0ed8b2685b3469416c808101063e5c18942d9862a0b648d285890b1a5a941e9524ba496375a91ed23d1ac946968d28ce98eae37ec5da85890b160674bad8ce8a49737a42d88d90a47b355c2d88d6ea443162c2c79564a3e71abc34d84ee968b260c51981db12490b6616c821112f21abc80c93f285b30b645a251d1842a59ba16cc6150eb24644357869b09ee0b6418a51b19bf637542c98d8499bf33446b74b45a34a16246fd8dd51b0a164c5a28cde9c37189c3588e1b067d28de66f8a371771337631386b119b946962c582190b1251ac2fb4df19bea18548c88de90d5e1a6c2bd8d6f1be205fc64784f71f7b10647de518f884240ca43cc21910f140ce10b97a09f87341c2298dcc9f7b18942c486150b1a11bc1e94f978d6216242c7835f29293dce96f92369d8f16242c582191d8d340e6818db308a236da763c41b0bed3ade67e8d59046e355270dc8f911ee57da6f3d4690de1367e1fe87789a3b1ac434d836102fe0b92686cd9b1b0208dc6864cf388c60f4a678c6af0d3613da1f9c58b0b1a14541f94ced8c7e159438b4ce5a69248da66ed5f7067d3346ab88d54997705f40b8918a9953189430a97a2983f163c2c68c1e991f185434d818123b5317e106821a98b716242c5807d25e53116327954c98773f0c2ca4bb58b162ed260fc51d0889302e0bc81230306462a5dacb450bbe17446764b458b12162cb398ce2967f19cc6cf4aef8b12163ca954a399ade56046ac4a3783762bca51acd810b26373a4cdc6af0d36263620c84f292a7041cac14887883a131243cc41f2f4121de20e931090e3521445444c38c66130a435cfd51c4e08dc7f948638c82563242ec375051642f240ed0cd20d208dc72c47ed850a0a4448b47c789a24a923e1c3490e2d1da626587688ef718fc35c85d92a6e4d7a321d1631d8e11dc8a9406780ce1dec4d742cba296423c2d885f922d1019e035806f0a8214c416589ab00ce5a944d3892d0d7a190a2e4c4d926f1019e16589ab00ce01bc4c385c90abe264443986c709a6470c29c89a70c32)))) (q (q (ReplayFast.packedGroup 6 0x35947a38787091235b23c3c58b1e8e02ec30e86251ace128cab58d690d5315ec6b545d78c4a185423743e383c216242c683e3082e31141e984410bae342407886a911ee3512354d5d90f061e540c783bd1aa605c469a45d7882e311407880bb007e2034219c0510d461abc35886a90d36462c09184f307e64d9a1f1c0bb03c2187431286af0b161a6c1f181e1086602ec312861d0942162431386b10b1e1a6c0f4885b1a6a5d5c0b98181191e35ec8ff8db5067e2ad2219c0bb03d210cc05d861d0c4a1abc31386b10b12162c3c384a11bbe34d455f898d088205cc0c08c8f0ab636d419f88210bae329c147834f157120866508ab7069e30b22ebc0330816036402185d10bae208c0a1814b1a8a37646798ddc8f0f187431286af0b161a6c7a384a32ad613ca219c0bb0c3a1894357858b0d36375c1f1cf47094655ac0f484f2801302ec0f0843307c617b400481e982fa216a004c0090bda37a4200862507aa187405d84a10c4e162c0f48dc30f0e316c9258d910502095459847879b8637a405d861d0c4e16242c58d9904fa09445978b310ba22cca0f4cd370c4a187405d84a10d62162c2c7869b0f0e07a492588211b4e2bbc6be82e5058a2e22410c58b13b200fc4cd888e8f0f37a402180bb1b32347c1018787104237940a580910ef2351c07b91509043056c31285890c2a163420c88208f0f18942c486150b1a1e1c20c815d10430f4c237878f81d2067a3c3cda71bd216242c58de50dda32941ca8c9e8bdb1abc34d80f10bda56f427945ed81e213360ab819e818b0544a76409182861332004c3d50836002406a80d70bda31148198d00801316242c6841b07a611041ea80090f061e3caec85ed01e231148198d010f0e03140488cfb101b1abc34d819f02e21e360ae84f28f0f09241278c5f19fd17b605d880c80131e542c483d50176163c2f68009011202444068c4519f605c40ba8cf910f2046cbab8d2e8bdb02ec1ea87870b12163420d83d30882162c062878d0f0202b440680f10bda067a406c61d0c4a128468586270d6216242c7869b02e6323c0c0817d2eae0cfc1738db71a6e2ad46be47878b12163420d83d30492317c3c38d91049e366410b86250c2a11bc074829a8ffb03c48fd478781e220340cf43e38b12162c2c68d67082e31141e98cfd088200c404480d5015a1e0c3bf878b018a09241f18c5f1aae093c84a8d5887c71e543fe80431ade10043c38d6909d234ac1de8d3f07c6356c0a482050eed0f8e9108d6f08020f5491e83e309f654ea3c3c40100861abc34d85310f0e13cc6ad82db1aaa07fcb0792eb1a7d10ce41084331ad5208621981e10c4a0f5430e80bb09521284410885a957f02ec42d48218c4e1ac42c4858f0d3605cc647818102fa0cfc6dc8d39292616242c781d1156a3602219c62507aa187405d84a90942078431386b10b12163c219882110b605cc647818102fa0cfc6a88d29292a07446a78ab585922d8c5c7834f14d5263635785890b1a1a6c4c683d290b718942c486150b1a11bc1e9806f1336196e091865a9043353441084a90c4a162430a858d08de0f4c20c857b1ad12086312861d017612a4250803f0c2a163c2c6869b17ea05ec69f91db1042278c28e81951ada357c68c8d709043189430e80bb095212842c7858d10b614742b0882090b7189430e80bb094216242c5806f00da013c4ec85f7247920860bd8d5d13aa57dc8dd44338c4a0f5430e80bb09521284357861502c2156c2bd84330aca1584635846f104206046834821956a162464c86270d62163c19f949518562e140e8834f267510ce2bd86af0c4a05842ad83d50c3a02ec25484a10b1218542c7869b0866326464e8f9723b62ad45c281d1037635546bf81811f7910ce2bd86af0c4a05842ad83d50c3a02ec25484a107fa036401f86b10b1218542c5858f0b1a157c41084b918da11bc2198c6f1942329c4f18abf0ba200bc0918c7303023444a4a8b8f03a234b415586c310b531ce2c4858b0be235ba637c6af0c4a05842ad83d50c3a02ec25484a1191e341a636c5890b1616341e98c6f18da31cc20d85d11be1208604881610c4a0f5430e80bb0952128406c88210f02064c05681631a0e34446828d0f1a2634663a085769a23189c3588181191e0cfc61a4d07968a35a46b68cf38a2215ca674cdfb167e37b2622c5890b1a105c6794c1382a250fa5fac04d020e304a5dac6af0d3613ca0f0d1f31ac607840278d8f00da01bc6e88dcf2ad6372c5da8d330c4a1abc30a858b0d3605c40bf855b23b62f642d897a11ba507860f08dd11b9e2ed4699803b0c2a1a6c67481230a7a49d46548d6302fa05fc32d8d071b66476cafd8c451f8617bebb48ab083c32ed469991f302b22ed469981e1088a05c46b141e18bde07825ecc9ff0ac228ba0f0cdd10aea55ac6e58d111b1e2ed4699814f1a86373c01d858b025a048c93a8ca903c2573c6e985b117b2375417887411b812f665fa855f17b107866d28bb51a66053c6a18d111b1e0bbc0a2803b024649d40968dd10ae655ac6e5861d0c4a16242c78cef039e35e4abc81a3197615046e684a1084202546e98d0701ba0782688cbb51a66162c2c791f302b207ac677c0830a8133a65da8d330076307a66dc04b280532ee0ac95aa960b012c5824c45847608e46cb8aef1af1304e2c7858d0072) (q (ReplayFast.packedGroup 6 0x161498e4b2f89a22afa582c03b007e13da576c4d109ed2afe2a084f095731dc49bb4ab58996545251cc6330e2d289e0c78f408e330abc1b783490d721c643fa9306935b3f2c1648ff492ef27744a382ff12ed26364c6807300e200ec01c803f00ea01dc278831b135a067c2a084d109ee1b1c50ac36103192776183830b124d26b601d803f0d9e5a3c4cdc6b309ed2636039803b007e01dc278898d24da150426884f70d8e1d724c6c03b007e25e634b86a509ed25be7ce945b1e69254e7e8903f0b2640a2474c2291dbd223e21684c48a370d1c28d487993261e344d4485b92d61e344be48578c72190447048358d72552a419c95f13ba0c04499480d92fa25341808a428f67291c4c0965701260ac44d6478d8d8a5e323b9c38305560d34b0c46a9809e012c31586210501103e20797748c4f099c1514247a9a652a412345e586ee0da4593449d8c824fda10dc4e509d61ad20efc5df0ca218e436992ed117252cc2f293312a6104860ef853b02fa04846b380d90d5104860ef853b02fa1dcc0bb8121168a3532090c58f0b1254ac00483b902fa0f7466f86b102ee189c0c1833f1aba185434d91db0b16086c24e83e3247a04841478ba5069a33623b9c1df0a7605f46ac80d70d533454091849d8072163c2c68cda83bf00241dc86af0d36077c277443382ba12720efc43301ba077c6b3815d01b621bc6cc41df81a656f420e843301aa034c0ef8d148d0f00241dc91f2886710cc29dc009077233c224ec0d3033d10ce67e80d309990fce248888687c712342c5858d0d0d0f7620f903283d30eac1ee41e180120ee4357869b024613da0e7d4532b8d051e2009230823f0dac3f240b18d764e3a004c3e30162002408f817f0d3618548ed875c823f57045da4119812a02740c540098f3e02c400481e10232047c357869b0f19047e0cf85890b1a01f424e4119807e185434d81e902fe05c4222817d082e476c32d8433039d02c600481e10d5e1a6c68a80b10836047c8198ec70232216c279411983c2002468a811f0162106cbd08d5b1ab208046b380df1a560524019858d0b12106c1e9804b007e189430a858f041a084c6ab8d55106a011c0a38d6908de025401780f702321e5c3cc92310f66485417783f31a7d051e2988bb4823f16242c680b108360f4c025803f0c4a18542c784e91ad214ec6b3846f0812038404a802f01fe047c0928d3f25fa55b40a381f10432083410b8d551ab6355c6ac803505de068c06f94ce8a7716342c480b109d235a420d83d30882162c622880d12de40cc67e85f51aca356c6ac885703e201241ff814d0a7502c6058841701ce077e26284911ad902c605884e91ad21aa46b3411186d60a3a058cd6f1ace102c695811119fa03740ef80b10292052c6ad93031ad102c60588d550436355c0d180471ade07fc01a803f0ee64c9441994b91a9920ce10d8d5701ca012c04e89531a7e533c1788bdf1abd077e6b3811119fa03746958d6f081602c46aa81ff009600fc51c8eb711d206144a980911a7d044669581110282050c0a58d3f1ad210642a085111ad90446025858d0b1e00fc04a802f01ee34ac6b38d6f016235540ff86af0d3621e406f8d590436355c0d1957d049209a4088888f02321e443d781df10663592447c2bd23de20d2088cd5f1aaa086c6ab81a301ee02540708d2b0d5e1ac469f811105e205eca628d5d0f222d2a43ccd6f016235540ff8d67081621e4025858d0b1e00fc04a802f01ee1de469548798d5e1a6c02480451aca34fc419c40f07e613ca058cd6f009600fc31285890c2a162c2c7858d0162359c2058aed1ab608144198d2b15de26340a48d59147211bc06f8095005e03dc3bc8a27072a2852419caed1ab635bc05884e91ad21bb45778a39033902c6025803f0d5e16242c6841701ce0f4c058821112f202140af94228163162c4068d650802311467e80310b12163c6ad80b115de07445868d59057a355c06d82391aba0b746958149023a4c9458940b19ab608142c5880d1aca100402485890b1a105c1e98441188a33f405884e91a562bbc0a48d590a77036c8f340b18b12163420b83d30882311467e86af0d3635a4279840d029a1bb45828d4d23aa022c0588783106614ec27d8d6d092215ca1f1c00907c635c242dcc45082e40cc42b8cfd1ab2036c2c4858d07a6110427488791a56356c0a480b30f061e5408e82bd2ada20d242bc5890b1e5d5c75b449d893a0f4a410cb3f1bf51276312861501e2557a1f1c1e107c653bc24e480d891a3d1a24ec41909d2263401f86250c2a11bc074861d0c4a1abc358858f0b1a4a9c692804b012a00bc065817302220fcc288849c8f3f16242c585f087c707841f18d2501c61e7c31286af0b1218542c6869b07a64a8c27943e383c2105c07884c51a4a12446fb41cf8b16012c0278d1b1a46348468b85b117b100260f0800907c6073a3c3c63110ad0f8e0f080bb07c607a4357869b09e616242c6841907a6189430a846f01d256f21f1c1e108ea105c07884c4839f162c23a8f471aca11dc6b38d6d0b12163420b83d30882311467e95d90f061e54357869b039e34ac2798185077a567469f41cf988a33f406a8031082e00fc2c4858f09d204b46b483ff07c634fcb0781f1039e3554bd081ff1add0f8e09181290176013442a918a801307842c5800907c6) (ReplayFast.packedGroup 6 0x77c1458077148623cc36980771476077c32f960d1116508450f894d11721b3c42c87ef807a00fcb6d85ab0c5e591a226c453217d112e15583808073108c01c803f08e22294226844b0fdd22961af892e8f7b0d7cbc541df83be5e2c03b8111123e0d7c0efc111122e044447d811100ee247c46081110f1a243c36196d9123501de3de870b0e5601c403b81df0882131c3a987698aca12cc8b341df8ed21ef458289c30d6e1b3c365892f03be26e23b4c07100ee00fc01c846b098a11d401e91bf007613c4385872b00e601d43a985410bf613ec3b4917d228e482caca915a8f7b067435c86d30222245c32f87bd275e4d82438c531233d1bc618586f08f7b239c088803b007a1ef43678917137e46fc50986bf114a267c8ee82b106865a3c142837510e11ef6088803d122e26fc4a0821f237e0d4c3df82850f7a284a49bc6b90d82251a499c2a9167d236e97692552e69235e45188d3a3d2465c62c487185fa3392419c37105224c3c955480d807a00fc32385ac8fdf00fc86047b38ca249ea31dc045012112fe328927b24d24aaa119c6bf26c10446438811112d608cc3d9807300e2256c1be898512a224bc4c089c7097e15844da816d2d8912fe15483010d764d8c46941119302044431d85cf046625ac2e984bf00e600ec01f807709e22d2c2a0942b13f912fe119896b0c7621c40388077097e26343d98073007a01d43f7883311e627840dd84ab0632203482c48338f664f8c45588a911464cc43e891970cc2235c1ab91b912be20cc15489488fdf24cc4a6866124aa4f8a31dc1110f6625ac36982330c76236c33089d311ae2e244f0856513ce1fbc36781bb1265236e088896b04661ecc5a588db12ce0df44c78951126e509ca78955292a30ac4b2b463b8d7600ec01f88b7108a2542088c96b0f66157c31d811112c614c4299898b0cc222ec4cbc76d23c5262e01d803f13c2273c363935292c704443d9896b0c76157c4b1898113c1258e8da91c90cc1044631d855f0f6608cc4b586bb0da600ec01f89f902220d8c3988457116e22d43e89287049613244cb86c71402510c4be411193f218ec2af823312d61aec3d986d3007600fc4ee81110b9e262c4f586ef0de214c44b184f50d9e1b1c40649638f6613444b149eb8f6625ac3698233007600fc44c889111364cc4851876d284e13245008997932e13d24c5d377273a37f2088c9eb13f21ecc4b5863b0abe1b4c502824b214620fc42388bb260204448b9898a940b1ecc4b586d304661324265898b141628149808110940b22e445b9331108a2812088c1110f65282e4b582330f66174c08849eb93f21ecc119896b0c761b4c39888b9116e22d49988845250e4634125937709921a4c50285cf0ba6262c4f54a058d7600ec01f94270dde14c427a8a018d9e1b1c4a6498b8f6650ac4b1c98b06fa258a4f5d6bd051d27763d9896b0da627744f5873093bb08a42af87b3084e08cc4b586bb0da600ec01f88b7116a2114943824b0a9213240b083410d3e0ac427a853113ba1bca4fcc63b130223ca4f7c30b200d18ee11987b30c7625ac36986bb2ece27ae1bb87b292d71ecc39589810eae21c44c08a431386159401e906d046623b40dd898d128d08fe34592ec846727ac43887b30e561bf40388039007a00fc03b896b1432270c3c686cb0b5a1d4c317823f098e08cc476496b92d61b2c58242338ca212cc72c9069228237ac33a844b0466592a4f3c6d3007600fc35c93e31152228c42292bf0dde37f429884f50992134c268824b13cd27ae2e7803f007a1e8450c896b90e226e44b58981143d25ae9f188a3232e25aa4e5c307074125ae3d9942512d521c63d9872b13021d5c4c0803d237e01cc01f807510e228144e58a1f12fa0c6c82e49cb8f6621c44e58769940a173c01e91bf0e562d2c4fc85610ed227bc4f58a132856176450749ef8b9e177c2e989ef285610aa4fcca010bbe27e2502c5cf007a46fc039803b007e01dc50c89cb072a28aca158abe939701c401c803f00ee13142354951968a1bba438c07500ee00f48df85fb130201cc038803b007200fc4388a4309e211ac8bd8541098a15848e18a0490e300f403a8077237e17ec838803b1e4226043d986d312a228ec509863910e225044c6c6cf160925464c0898d160a1b3c4068950931b133c3d9495180e601d418c911090e31ae416482c51bcd1ece01d803d00ea01dc4c68a47147e2fd43d989cb237e288c2fd86bb176626045258b050d9e25443a98f2120e20b241628871246d2606039803b007e01dc3638b8e8f67263451f807500ee282c3c685fb148e2fd43d982bd148e01cc01c803f00ea260418c830121e6391c22a91088f6726343d94bb3931a30ac5234a0b931a00ec01f8bdf12a21b3c5d9933314152ece5ef898d147e291c52586b917ea4ac44548845176630ae36c898097672544367803b007e1bbc378853105fa13d43598bb297eb01cc038803d007e01d403b85cf0bbe1e8498a4bdf931a28fc5238a4b0d7200f401f85652e6a22a44228bdf0f42173caa9898097bf291c51f844100e201d403b8a230bf6177c2638753096645b25dac4551cad2e3e2788b2fa9ea13da582c073007600fc03b8b2f16091ece3d989509713134c01d803f0d8e13da5a5c073007600fc03b84f1238615025a2c53109e1223e4478470967f))) (q (ReplayFast.packedGroup 6 0x26c426991d502c22fb44c488d905e70e0c44642d185e60b4439a89350ee622d496f87bf11b11dcea1289608e6b0b4417988ff0e6a21c446b86c10ee615ec49189c50da6198445b88450de60c044ae477385e623fc168873511ae1b0432e806b009a01b449189c50da619843b988b9130e20640b695ef06322574211830108fa3d7c0ca9251116a4b7c3df892311a921c639a82d105e623fc02588a70af213b443888d7924624c2438c4af1382136432396cd23a605b40bd8173201e0d5c1a688d08e6b0bcc378c04b0aca12ac276cebb00d601a402884ec85a30bcc378863f0aca0b44035806900a2012c39a84ab1d7613b60cf84ec8e6b262446c834f11ae1c5a378c2d111fe248c4c3895d06fa2712368c38707062562168c8ff10e20b444d886f100d601a447942d185620bcc2c488ff00a201342b2863f0e6a1b442bc89d122a63e3c36e84ff05a11b4636796a912c21b441c394070d72277a39ac2f30aca23fc45386f18af213647e242f38b1223fc02582f30d9e246c4f186f1056221c44e484ab084a5b2c490838901863af439a85790da25aa2438c8ff086205b4af746f185e6246c4d5838313c601ac03480510096067c1c892b685e70bcc378852314891bd627f914a8de30bcc4ef8a4506ba269c4a5838324a222d48c6950911e10bce47f8051009a0bcc4f189350a460d0c37a86f10a66274426c852b0d4e2584b21837d13111bc61a189610d7a191436986f08deb1af432286d30a622584378d42506020aa437a88b685e7198445b88450fb61b4c47f806b00a2013403686f1129e1af448f84d910e214ac375897f063228bc1c383012aa60aa437982f30b6243dc2bd90f8923f01ac028804b00de15e44fa85410a66453a378c8ff00d601a4378857911e7067c47946f18c8a1b1433088b7108a1b4c00f806d1246247c35e81cb0b4e173c378491f89b2198445d876d00a2013448f85310a561a9c494964306fa24b2491c4312701247e49884ab0b05246e3228482922f1364028804d270a1a5c29548ff8aee23fa489cf7d08ee3e12487c06b00d2067a47fc06b00d223fc0cf88f313aa278c481c561209123fe0358069033e23fc47989d491ff007400d804b009a23cc7429049144e157c7d189b1239a05ba47dc35d232123ce028804b207a3a1423b903491db15ec81e48a780a2012c3214247a6ee378445341a38346091a172c6cf05c9239e28893dc91c351cc0cf48cf81c647ea463c153027204f429094d0918349f424d8bea914b0e0c345869319461cc2445c23918150f061d583fb078121e61d595b08ecb00c406a876490af1c241589556907301f403d85f8901b055428585408fdf00cc0188e028fdb18c436b85332a3d1ede36b85332a651bee3298859103212b4966454b908a1f6c36c83012aa60bcc2e79692894b02748c1444b8c42134c2aa848f0cda2d243ac86212b86184c8c8829d02ea3fa21fbc4b326ee4afc423883886f318dcb6042e780321ab493892d885c708841a396f884470d1ca84830b24310446812839b200d01de36782b505cd01d60a8885480e308ac06380a6807f4afc8f4854a807b006402693288077006409686cf05c653a43599304807300dc22884031809006608882230032243c01e891a8033088c088891b00761afc088822311fe01d400c81e70896240c01c83ad1126587a01ec03b07ee112c088822312060d24038803d007e1294317837900ee1becac643f788960444111890306ca23fa111c22308960fdc467422387ee23b4111803b00e200f401f862f094a215a111c03b06ce0d2411180712b1a228c45791e90ff60c84153968f05fa0e8a1fbc44b07ee0d9c1b6895687ef0fdc142803b06aa112c3db899319ca255c18389a48f6f0fdc10f828500760d5432086fb2b1a48dc50c46fb80e2228c45791e90ff60c841d082a705fa5a3a1fbc3f706ce1fb21fbc03d007e01c436785ab0b9e203410f828500760d54320844b0df6267c4c286550fde553443e868125be1edc1fb951b0e2d1fb601d87ed10f20bdc4b9487980761ae40ce47ed807a00fc03886cf0b56173c142803b06aa19543f7954d10fa1a14bbd444b92a201c21bcc1110fda112c473403b80e21b3c01d803d268626044d48379068e23ca1bcc981148626044d4897d10f2044448f822325c647a43f98379139521e64c08111123e0a14479485b88ee456a3dece972176095483a465f8cbe3b3a3c6c6130e95197e89e8255213501ce360973480e30444038865f1302247c03987b1115e1fecb7888fe80e301c4145807380e204443f688e680e301d4039831d022201c4151898112ee1d74854465f930204444a688fb1282249c1b6893712ee543446340398072044449185cf0ba65a74489444b82221fb414588c0848718c494441df8d86507203bc1110446088446040398cbe00e403b81df0f7a112a0efc0770072197c0ef88e71116090c4a040778072197c3c681df00ee583442d887911c2222c121893a90b7077c01c960d00ee0df442d403983be06741ba8c4d0cbe1e3450c81df11721eec01c89a511da58c44a3824386b65e2a01cc19d03be0a2c32f878d143204440388075054600f401f863111722164b3e947b116a46343dd85850446563cbae89472f1623b41a1871f0072090a225c6d303be267c4a0844b0696239a32fc0771476) (q (ReplayFast.packedGroup 6 0x4b7c099892323aa05ec9a888f5144218dca7240678096014404880bf008211240008575086e581c250864d0022030498088b9266222d496f8133231a2164ae1816109a605b411989ab00ce1b1c8c8817909e508ce1c18241139218d41194241a322120c1a1832323c20aac47e42339242272425996dc82671b6c31993610266570c0b693b9130d04ce31986db08d20ee4a72892323aa05b4471849d13290306020801101220004028804b089215d421b84a10cca19344f686dd24de22d496f80c1145e4d844de91d502da239424e828e80230244020800100a2012c2248575086e128433286232c0e02fc35b867f0d0a004448a92ed11761db40998a2f23b60d0c1c08edf051d04ce35f82331422248c4de401180a2012c0488449008200042ba84370942188cb0380bf002219fc97688bb0eda1a1409986c10466241c49884d32b863f140b082fb130d08ce25985650b0104ce33f92ed116a463409989211dbe120c48288fd292e230a099c67f25da22e43dd86850d6e04cc8ed8edf09060d0c1c088d1125a4624163837882671a1433f95c302c205b417d89aa802319fc028804b0122112402092ed117221643dd86b7000215d421b84a10c9a581c05f846f01520044099892111ea18dc10f8287048219dc0da85cf0ba2169c51041338d7e570c0b0816d27021a1433f891105f62652008c09100a2012c22480010aea10dc05f846f0082581cb93804b009a473c0bd818107261b444b74001800202448e180410096014405f8011136e281c099856514124644241835d127223744c88383044504ce0358069003a006c025804d0266282447d823282671b4c31f86b9280e0e1c4b4401180020244020804b00a202fc008813311f601ac034819f0eae4132099c55f0ac223ec4e440118096014405f80110266109c0eb86d108ae160425989a283af058ca0f92528267261c0b1970f283e4fd445240118abe15844e4898723220d0c0f94001812210b49c0813300a2012c25086650c9a02fc23483b92c0e470c020847509f60004008891d12225cac94694f2802301bc03685f726d222e49988011142253cc5164011a6d222e442c87332662012c36d81d7002228720ebc6310ba249e433b824f1d910046a7985b512d90006037806d0bee0144027804b009a280c48c842b142e00441c485d322aa3b248b290971f2251f41fe80d903b6075c0a2800083b30d74291413381220144025842d09421994b0391c3008203045ec86db270201ac034806d00de07642b08a03121a27ec0998a0683b324845108a3d148a04ce1c497648183012c0288091017e04c2020c04b00a2024405f8041238628340608561149a04c63ad87288183024402091c305e619b4492804b00a202fc1688a4d257a23e2020c051009602441798621017e01044e684690cca03044fb8a33148201ac036806f1492207c2a085d90a6645c2060c0c105e618840258051012202fc02089cd08d219945198a4100d601b4037857b1492207c2a085d90eb645da060c2f301222904336892500d601a4036819f05460a2c7f4404181220bcc3328a33148219b449288bf0096014405f84b304a6470c4fb80410aca2934225876a808301440278041009601347c1908d22923aec098813303b2075c1eb83d90182127a129c09105e6290431a84b30cca28cc33689250c9a012c028804f141a1bfc2af8427211a452475d85b104a657cc33a42f38096014404880bf00d6013403684a1084618ac2168437139a28342af82d1149a29249f188a3257e494c2a489af02c24e6c4c1831912aa0c0474f818f1ec10b468c8806b00d2007400d804b009a0d74119c16f0e3502fe30986190941024604889e511fe02fc52686f1139a10c41199381144908ce04889e5017e293437889cd012202fc52688ff086257bc47c816102da26bc1b4888c817f024452489e500d2006c036806f148212bc32984ed0e6a273405c977d144a17ec2ef8bb50f0d0246119809111fe0b4425780bf0e6a10c417995ee877f28f49ac8a1685e705840b68a3d142e268c17988ea817f08cc04884af0ee62702048c06f05a2008404883d3046613b43b988ff009a0efc05f8f78877f01bc168802101220f4c23e8773046623fc028819524a222ec3b685830a62245c2bc86f5136502fe2a18051009a3e247bd83ab07f61d5c1df870b1002210c2b3409185a208cc23e88710e6a02fc04848a7948a0df44bf4753832a3cea048c051009e0104026806d00de17ec3a9916d229a3e24849840103f20242438c8ff086257bc39a87531e2e05c4820447d85a20084025806f1d8211f475883d30e6a1d4a23ec8ff00963af42bc84d9009a39ac0288eb50ee60ee423e91d308d605dc730860f81f2050ca65447d84661dcc32e88ff277e22e440c847d0c1e108caf7895d02c222cc0b689868ee708cc168802100de11041e984ab09da1104035806910e21dcc22a819f205121c6034801b01711dce0358069033e3882276c04b09d908ce16888ff00d2006c010806f13ae1dcc45c88bb26621db411989e30e6a26c41e980b913ae007c036887109a61b1c27b812d039a236449a81bb237211542278e2c90e301ac034858110e2067c815487193ae007c03684d30d8e13dc09681cd11b2114471789348e6b23fc21886492bde5b340bd935084671dcc45a92df0466) (ReplayFast.packedGroup 6 0x2a64270822907162a14289847f0d932b8c1b783530f825bc449087f48a272a141b7838b2dae2b8418a830721d913862b0855f15c64734555447fa82a29c212ecae10d9211fc12e8ad10ac21d9c571425d84ba2974542851309a656bc38c8555158a35242708619026a3d045718175232109765428513063e09243e18ad109a60e3415687cb2e4a2adc56e825d15891f0e364847f15c215842af892515c51b261b28a8488ff144c57080cf08fe2b440b186c9158a13444328adf0eba2b74363858b244e0fb455b8429095e48ea364c4cb263245ca23fc7c30d921c6452e970715be11fc55546c9868a0d2453886c915c51f0e2898ae1158a1b5c299917310962124429884525be1fecb948a710d9e1f0c5718adf125e0d0cb938aab096645bc2b391628f871ae45b5451395c2144c067874106d2249c80f977121d9144e570836909c22b8c56f876715a215b42898ab68ecf0da42af816315564d44b52834314e20c2c2a3d21928a1144e25780cf0e721c142b58ac50dae14cc2c1884d10961ccc3ed88450a265ca456e8a710b161b3c26986b5150a0a9c09a844a89c30da457086b9069224843fa892e832f1d9c3e140cf926e1384374931f156e15ac56880cf14ba19ac3a5836324da2a6456f8163085212bc32985470f46205c424819708f2160c09783d50a62499a2a3d18d25be4654a28892d15c5138649b8ac50a8e2b442b68ab715be12bc5428135128212f493f84e11e8925067c494612081151e0678a5d150a0dbc2a3816102c6515454c493ba8c23dda067cae1150a0c1c49d8ab70492030c4a08ea5019e038c8034941ad12033c8fd8e8892772a1449b856d263e2b4448f8ac4927315842698ad09243463496f89210e2924de3d38ade925f5d0c542454d8a9a1f62491c923150924b6b8a8a7092470df457049218aca15845558ad123aa53740b091951531239621d87e6902b160440a871690cb2b844908adf0bb2248c57188650fee21fc4728aab125a0d14b528a70925b2a1418396d490cb176436a864f10ca21142d983d509a2149429886f7124f0c1c54249238692506cac6492195be22ac454885912421764570492195c2211436a973714e24e8c57188e52d4a2aaa48fc3070a661b9448b850315c6209c35c95548e33247c571856b0dd2506454c8a8515c21c642b2938d1555247e2b58a852e0e2b7c570891f060e470c36484bd062a43fa48fc4af23862ada23fc635096611fa48bc8e3124213242658ac50dd2248c55584270abe245c9298a9906ba16d4538830b123d248649089259556248e9a896a506ba29c456f961d153124862af89170495247e124935115560c5456f829d0abe59ea48bd2bf108e16042598ade8a8f04d426581970f464a1c9bb8547155615849968ae291130dbc15486ff099604d444487d928712446a928b4291ff18d4259867c91fb3d340f344478ca20884148836b068e378c43b949910f6111a47ac8a30f8523ce04093c491e3084c10c82e491cb18d4259978091c318fca89937691bf5d3427948dd81f255fa46cc03101b648c246bc0e31015233631a8859088e21d245fc371269a5092033c34d00cd0c9619291c091670a441428b2c914b2284398906b107e50f2089c11309e5228645d8c4d2896067244bc693064521de110865105225c74b304871813602e2431c3a5266a225a421c0b729851f4e1b783a4847b00c401a8291047916d61ac85b48b3300d401988c511be233436182ab0fa600d401b86c30b31006600c88769037006466e48018032307a3f3c0192d8d097e00c825e864f00641934773803253ea39ac0192e011c6e00c96388e1f006498b4701803257f228ec0190a391bd600c954e8de300649b246e380324c1236dc01910351b4600c918a8d1b00648c24659803246a2326c0192509188e00c929e885f006421742a180320a82302c01924e917de00c920e805f0064017408580320212226c5f7089a432422890c0889b115422645f79c7a38e42278e368123051404845d58d5e5d2400445b5803233741c445698e0a5c7a2b3c27f2b2d0b861ac82e08a87161436182a9111113b635786a50d561a74b9744db98ba5e1a24fc019083a1f9a24ece89032a3d1223ec15b11c10ca6359832888e71aec9d244578d964e22225c6d922fd0fde2af83f688571c2465a43b38c420eca192c569064906fe35d81be87b3050c23941e987f607a2038c43900e10efe1aa8862848b136c12243938ada19621c4c6cf272d0e0636794e885c31b3c17043798ad61b8a18cc70123d90c061b2964c85f70d649da42f38d7a1a32168c4fb0ba90b1e3758a9a84a71aeca93424f8d7a5b62120c6372a3908ce35d9636837f1b4cb1a41338d7658ea060c3712c7d024601b81be8073006421082172635001622880070f0602b4002800d0071019e96f918d055653843028320808300640b6954f2ca5004632492128003012c0288091089202fc02080010aea10dc25096070c4619343328011123227c42158389114222dc45a87db231a4b7c0338a3d1dbe120c4d189452a1223aa033c067246e285c4918ced1381019e36e838900ce030434294090391030638583bf26c24e044e040678aca1c3c4e094dd11d612744d14011812201440258449000215d421b80bf00ce11a41dc846f00821284326801101824c0445c9331116a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1acc417d4ef27a5208609681dd1dde19cc77387e38a6a1ebe1af875c8dc303b426384c5258602d4334897f03520a8403681cc8b8b0ad409686cf09ee175423096010dc514d6a0886b30701081e263894d040d13d609686cf245613ca1c0c12d0d9e0634a6384f683bb0e041af81dd0eba41421ebc0ed098d0e060ee900503ba404a103c41d09e9028e0b7838d013a028c13d41e38eba1d6caf3919083bb04b415e81dd07023c0c0f1818102ea391c7d9910901b603ec045811b0f2e1e14ae395a70882114c879910101e225320f1c12d1e06013ca0882df21c61a9c35991a3040e47e40f185b30b8a3d8c723823901b6258c043808901161c047518fb307d257b21c0c3d7025a0e041af818102ea14d437083bd0f2e1e1414887af18161d747e347af83020d7c3ae8e5c8dc33c84ada8f1c87030f5c0ee804f025a50441c082df0d4e1acc15991a3040e47e4a8385c50b661b8413a87af077a1e5c3c28291052e0e747268c091d511ebe1ce8f088dc30a0c09686e10a6b1ebc1de87970f0a0a441cd85348b6704b436788df0b651ebe1cd8f0c8dc304b4367892f09ee0ebc01745359ca2302c7dd43d7a6560a0c09686cf057a0f5c29a8149023a1e5c3c286e106be06040ba8291072220847098c0b1e511b860f1839d1ed516ceacc93d28a6b34ec69e898f1da90f5e1cd8f751b8a44f40a8898a8623148c58641e382a20e0409c41dda6560a0c0968981131a078c781907d03ba43bc1c891110e8244320eec1dd21c606440ba8fb283c726341418981057a05144c883bd01f21e443cc879d0f5e1f8c148828b052e0e7431d899305de04dc18881e30dc20f5c29a864f0b6621a4399882f11321bbc3418500932742040c081751c6a3e9c045896293234cac096839b1e1a3c841c887411e3907761de87910f5e0bc412681dd0322002c7d981731c8e08e406d8962931b04b44c68d3b1daa05444c58f20931b4cac15e8993131a26424c9c29705220af41cd8149073a04743cb8785132626547b5818102ea384c6988f28932b0a0c4ca499f82a256fa4cac151104204e41af838090431c143678151027a04e4374928b24fe1d74a68882122d9264e99583910eb644f24c8c6cf1b5636b48778f63131f05441c8813d02721ba4a68498d85220e6414b90e3030205d47238fb31a6203ec3c187950235262e3678139027a0ad426b85690eb52616776863b1e851d7e209875e9307011c0218e76930326044c1820303ea41f24c1c98120e607e4853498183ee0814100907492ff0b4c05c479b8f360f02407c04308ee0ff4407497d82aa097a4bbc2052d8525ce133820903cd25b685290ff0ce64432281c5330a050ca615c832892d7067425984af18e125a64b78193032239924b3cfa3144e3a124b1d45f0155257e0a4877888a3257c2288e5b089e3952228c45108a6450a4afd1411cb211548b3495d83fa080482b43e78cd215bc1f3495b895615f44258849108a4a1cbb786f2906f14cc41b8ace92b30c1caa14957860e20ca4aac3c7005d25462578f6e88f312bc32984290ac211e495c9734882b17c420a8f4723b1253e1e585aa929b105c2634949876e00ba4a3c34f04421904bd483209283058c95f91e9279e467249cc5d929f921f6a1286df0a8622d20ebc55f084e075a173c6b105cd1a3e268853d09e90c5e37f84b3084e19e443e92870d1e0c5a00cc04b0031070e1ec87970f0a1eac0e281c300ba28c249bc1a90395187e30f862909411876312861d094124be04e80a304f907ae0aa820b04be07ac84596110b8924b601994a6924f107c26245a38b462c32492d4d12aa1248e269977290c70d9c1a2886290a700944294921835e07aa48fc1491da1245e2558aba922306bc2e6476b8ed61864ae148e981ca0212471c5a32a3121967048e45058a38c242ec1b10462214e01182ba902f013c10680848f8706ac0e847678caa194c3278b30847708ec2c980ce8e1b50c4364c4b3095e305a326cfad1f7e19cc7e342d98c36184c16c44e1806e00d40188e2a805b00ac01682ba84bb180c341870d0a89033e364825d15c6138456884d30f862a6423f8363019e2b94471816d29ba156c3268aab086e0d0c31f8ab72a5e1c5a364c25d15c61f0c3b38a9884bb138412e8ad089c31f0c54c80cf09c246b457144e1819e2b9423f8363114220fc3e18a9909c249dc0b0881714e20ac4364939a902f1f0c54c84e108fe0d8c0678ae5114a22d436083531241097612e87c3819e248c57247c18706058c8ab47678aca24e42b08aab17da2b4239ac43b087a00ba391c2b303991c660b097448b6b06c4316447f95be11fc570435b86b6244223fc0cf15ca2a141b8837d060e2a6423f875b21e21c8c18a447f950a033c572837d153211fc18386df06e2497c45a92df15c61d543d8950121e229c41a194ad05624e0c42e8a5c88ff033c35c86bd15c629c43ad872284bb2a644718772819f033c570847f14ba097454c88e30ee6245c56840cf84ba2a6406785b514e20ac4a0a86c986b208b4a4a45b595c60d4c23f8a5d06e62b8c3e089210fea0e8c1858ae0819f1c64568847f14ba097454c80cf11c61cec5428ae10d92247c5388ac509a216d238cc25d1532238c54286c90e6a29c2289c84923c511fe12e8a9908fe2b44474825d153211fc5688a850d925b2c538447f84ba) (ReplayFast.packedGroup 6 0x207203bc2bd1cba3c8406d80fb02361e5c3c28d31111608dc83882d7225900f6056800b050602cc326803b10d6056c09682bd030203a401e867304063c5c01980fb02361e5c3d580771f12050c043810b0422097c09d914c8217448478b86cf29ee08d48344087807a19cc09680b3015a3c5c03b8f89008a00cc101800b0506193415e9161081a0a5c08a4077857a00f4339812d016602b478b800b0506193407d811b0f2e1eac435818101d200ec026808700ee084408585b280ef448478b94f700ee07ac834403d90d603a40c080ad00160a0c059864d0076056c09682bd1e4203ec08d87970f56200c0a3803d22da037c8bd8f99078a084412f915b07fa21e431d914703ea106411c43c5a25a3c8436794f720e208d6359823528ce237c11cc5f726dd00f60a382bd025a02b40598f2100160a0c32680fb02361e5c40187ab10d603a40c0803b02b6013411c917b007a0f14108959912fa10648ad8879228d0f168968f2129ee01dc83881eb856608d4a3381eb26dd00f61fc83fd080600f42fb915b228e084428a95a300ee584211cc0ad016645b20a3c0ad016645b48bd857b22ed04ee14b8146816702cc005812d0f5e062a059c86b025a1b3c0c080e90eba5a9429180b9004a525435984f711be2632043c15b2ad24f4a02fc4d10275002e01d886b02b602b4096817502e6002c043867304063c5c72c912101b608e442a8f890c76258c1fc84010bc202248a6805f1d82014483480e304220212043c2bd1cba3c8406d916d22f644b4229823901661e0c3ca83d902363e6407b8138801721ac0b981750076056c056898b0016021c3ae875b2d4a0f1406991fa878b148c10186730522033c2f085df0ba218ec5578ae91c223e0c22a96e5081e3de2043c00b0ce621ac0b98175015a04b47838f131c0e08e43ae875b2d4a148c06785df0ba22abc57484552dca103c788400b90d600ec0ad898b02ea02b44c7800b01be1d6c0438295034f12d431d40879ed60e647ba87411f29002e4c7817302ea056c09686cf057a395c88f91651316036c11c8f87077a258c3cb8087001602243c287ab09f23afc05990670096038c22a8211010a44fc1fc88df078a18ec26b81a703ea42424c7c175025a3c243ad83991e3a1d04786498b8d9e04b42ea898a90d702b4903886b131e23ba4c8c21129ed263e04b803b0eba5a94b4480b8925b036c31d48ef825a230e3d7818c90d704b43d78186901b40fc822857b209513d606f903e815b02b407891fb00750b562ef85d115d1041e11b80b2815b00ec05682d706be0a0c09682bd0eba3bbc27a8107001e080c7a28fd51c4e21ac022814301b6070c2f0892c820f13d408382d489eb00ec16a815f083a04b436794c7165d041e20e812d101a061408384f490d3010c73442d5807604b4056886911860b5c1af82bd0eba3bbc16a811d0f2e003c8238f451faa389c06d9456801f389406d800e9187054c09686cf09e60614268943e90d3531c278482f81ae036c6ff413781f204da007cfd31e8638940fd8237001e18ea1f7c4010c750ed691a83ef076a13da376c23918110e060448962834f1c0401781a729ed0b560a581431e7902b601d87fd01590776148828b11850466078812d0d9e0464417894c823313c427b841d09a24a9a056c03b025a063407680ad083a057c1c084c70d664b0ca7b94950422007c04240ad825a06340c380972bbe13c201dc2d503ba19cc05691030f5e077433982d5015a04b437680d301ae036c74e8e430096046401d80b88ddb02b416a81dd0ce64374a0891030a6a1bb40ae812d1e0221a472182392c46067c7af80e312c6022474e48698d9e04b4a0886b311be13dc07487e3931a1d72376c1dd0ce60b540568ffc828f01240a340ad85aa04b415e87e301e21bb4782910b10d206040ba8e491f6a036c07d808b02361e5c3c280ad2b4e11044a690f48ddb1bb43f1482fad4a1d723f1c2d50fc6401a410c0db1c311b8633982831cb24484445864c85ab0b544108149057a04743cb878503ba19cc141882f0dc205741488297073a1e3c477835f02ea1d743268d311cb123be72580ab033e022475346e1905e0b544108149057a04743cb878503ba19cc14193d30a6a1acca08818102ea3964370864c905f0b5407895bd05aa03c40ee866f0ce604b49e994a309e21acc1dc8417129a0b9426292c3161a5684403c291019e17443c38ae88ddb1ebc43446e181b60a4469842d583ba0b5433992050f5e263a29ad3d30d661d741af941085ab20840a482bd023a1e4440381dd025a14d41af82d5052e0af40a4811d0f2e1b843c286ed09c61d74713904d205e115441748d99c1a387c203863a8ddb052415e811d0f2e1e1436784f70eba389c14880ab016602242208e8901ce25320e2c5e103891b86101875d1c4e411c20686ed11b20a4447742d58a6a0d7c367812d0baa531c07684f109ee107435586b30d4a135426884c7098a0b9496184750dc22c343ac8fdf05aa40bcacf9038931f0e74805482f852202ca103c0f1040d208614b812d03ba19cc4c7835f10421d7478b48219042263c0ba818103ba04b407889911c163b5c018808b105e1acc26882e52b7613c478c894d029a103422092c3015a2c343c08b131de526463d7898f90420774339812d10d20e74783498dad4a148cb0b4869a822)) (q (ReplayFast.packedGroup 6 0x2c1d78ff28167002c05984cf1fe502ce0d080a3025a086415a922b0342133c059817b0a0f3e94744818f1e89133e0d083af8f5e02ce03d806d025a042c05986da8343002c0d083af11de59547f943af825a068426783af0a0e0f6615e8eef2082389c7a2904d1d120f64a2995dc8a0f133c0d080a309f304b40c2959d209d0ebe267966f075d133e09681a1118512d67f48ff11e6211be205863a88371d4c80d43c5abba102c0228145040a4c8a0d0c00b0072028c0d088611fe50ebe0058ff283431ebc80c81a0863309fc36d41a1825a061c04b81a084cb51dca3a8e90847325ac2ef974e846b012c26741a1825a1b3c16f94110d660acc27b81cd25860f2c2d986da81474f4c359800b025a028c085835f03420866107821505c9042e09689912821028e00580a31fe6028c01c823502160d649e984d10d5604b4a5184f129ce1b3c2ea829d2cde0a9407280eb030a08642ba94ab2081086633587490e9613042b982652b4602fa085d3d30d6604b4278818d030e53dc10c8097021508d6051800b0be63fca051c0390f5e4f4c359812d09e206340c394f7012e028c10c810b821601f41e686da843304b400f8069292a4b0c36d410b89aa021415080b7038e0f4a051c12d031a13c404080790fc501de3728318807301dc10c93cb00720a740058ff30f5e028a07ac67d0bfa19ea051c0a309a201dcae6810a814701dc10c96de80ef00e4367812d0baa002c15e807706be0a7405186ab0d66135426b84d111e20b941dd84f1084217ec2fc85910b3a071c95382070eaa42a477f90c3029204743cb88030782431402885bb01e9081e2ac866301eb0ebc01740a3807201dc14e835f001604b436793d309ee237c1dd80a300fe08342a08235030205d407a8207202e1b3494b85f0846b01dc108c35f001606863ae8ff2814704b436784f707760b9415988df007201dc14e835f001617ec0f383d1014606040ba820701eb1d748548eff20ee39047d690cd12ba052402380dd01f612d43bc40a38eba0a747f94039825a03d421080390d6623c42fd85f90146406417240a3825a1344210859d038e4a9c1e2403981ea11bc09686cf09ee0eec07a85d500160b7c11a82e506be1ab4051815d0eba0604af0801b007205740128421049217ec2fc9605002a166c33380e3027609fcae884fb1d32431486a90cd1c825234aee40a3825a1b3c27b83bb05ca0b7c1af8235265603d421081a100fe083410b85bd241a1a9c356835f025a1b3c27b85d50276028c10841a1877604b417286ad046a03d421086cf0baa17ec2fc859b0cce13e411c40f5825a4f4c27886b308360eec47885fb0bf20b942cd93cb0c21021e148828b14b500ee7138eef12c63d12005c507001600ec10c93cb025a13c4005803b083658b42cd810b0f9e0d0c10c881f07760ee42fb84d3010e5c543088a610342159407a46118d665a5c1e245f7a7a6141e005803b08df057ca82438f80d60c6a12fc88f098d00ee01d800b09a2097c21092a7025a00ec35982e5001623c412f84210bf6071c2ce85f90d5e1aac9958087078a0774150846f030a0e3c04d446fac020e3e331838e878b1abc35286ab0cce0f1415083af813608e6b008184807b185c314846e807700ec12f815d00164cac04397150b9e00f411c819f071a493c41c4239875e2982115c2910516297a01ec12d0d9e00f401d84f700160eec17282b50d4e0a9c0ba825f02ba060421085312656021cb8a85cf050608d4013801b045601c411c8207033e04e4069883901c6199c053827d08461f9c1b183430a0e17dc201830714f62a0c5318a8c8bef0a0c31b881d0ce21b2411083210fd61fa43ee9759108a184434086ee8a0f25ac14891672ed22bd211cc6cd2bc217ea01dc03d010e5c5401d8a610686002c12f932b025a1b3c27b83b907760b94353838f071a493c3a585f10d22207c33491bf2e42405c0d0876901eb22ccbb440a3856a04b42838239030a006c115809d0b8a09ec07a8816807700f4005825f0842021c141803b056a1ac4356932b2e2a04b436784f7046a009c2de920d01460844b0085f70309028e09686cd016a17ec0c2820d02d6028a2dec12d0d9e13dc35886e1042216f40c284f9012a5cc22dec09d125e16f413b46e1825a1b3405a85f1030a199c497403b801604b4367803b05c908e636682390dc508d61dd823505c917de438809b0b6701a438045078d9a02cc11cc06d078a17d211ac2350be208e440f42358cce08d2256caaf095a2af227cc6a70d5a17ec2fc83cb0cce0f1404d8700899f02cc284440d9e02390c74e83811ebd100e7828f651c920e0475243c58cce5aea01ec00b025a00f416f43af96920a4414584cf14bd0e3e1c7811085af40541ce900684bf002c09693d30d660b941dd84f0847301b41e58700846b1a9c20d96bb0e020ebc1e585070b99021e3d780868423166c32541eb8096027c0d482a08343298431987171156204c148828b14aa296c25995f8827708ac584827a810f002c09d8086828f035c740413b8216068408ac91b0eb9042e09693d309e21acc1dd94f681670ad435980b50dc502b62fc85590109021e3d7800b00ef04b4a0882df0d6604b401ec6cf00770eec27b400b850604b415e803b015a002c059864d007a01dc3398f171cb203ec06d811b0f2e1e143708d3105ae) (q (ReplayFast.packedGroup 6 0x3aa02ec05d04c9068627c853481d70504035807f016a118c05b875d0be65c9c911835d01d61f2c6a5957b293a068439b866b03da016ca3a814683431f2c9ca81ed028e0a5c1324147806e07aa075d22307720024382873f0e765a1435a81b1046209bc017827300b6260c07b85e3081651d43bc40abab8a1ba43e58f470a5d026e291875c81133ccc1cd8f3480b31c1439d832b0d6900de05590311e763b9c1f7903e806b00dc00580890776573c01a81fb04023f2a01ac089077600dca63875d0a1201741dc800909ce106427184e90016026c03d827f107217ec37485690b5e148c2cd81d902f603ac2e081af11fa14bc15d82490e8203dc0d080591f963ccc76e8e7b1ff600d40a1880e80b3010c02c8ed11e72247c6cf4059828a01647728e5f1db200d440740598c760e6c02c40eb8cc61ba42e6850d12cd026e1dc80090e0a02e436d8027004a008c38f820701361a44334873d1e8e489a044c75d0a12531c01b828309ce106427184e900160224a3992230772002403d827f0ad203ac2078107a6264962075c27f0dd201742978741099e02ae339864a81130ee4004870501721b6c9169617004602641ae871f24b218b439b94c10d69017606f8146806f002c044841909d2531c0f883b900121c1401b805d077617ec40f8fc90b36198c0fe887128e63f8202ec05d1fe207acab192108113022420c84e9298e00dc76d8f31034e3fa201bc0eb2d4600da044c08901a6565c28496a304c9022606995970832034c2f580378eba589492c9616801b101c2c98311020d001e0038671001900169118005028a07147fe959701ce39ec80181952d9d00160228005001a40ecacb84bd01ce11d40448e82801b00dc3bb878308aa569c0068c048113022401887770b8a1e0c14380aa8cf7385c7f38f31230204647f446718f06532232bc32f06c1192e4c283fd206d12d625480dd096918463e181d10bef163c35a45eb8a1209922f1cedb0ce63bb214fc4a9130a19cc25a41c59fc219cc80240639fd2488c79d8ee7207e3f4416280630f2e0a5c14887ab038a0a7a2eec85302dd17163b2878b294116f68c0863b1e75127630287050d6a5c2c1ded6fd0c59016ead194c720623cec7738ffd207e3f447ee8401077a18ec16282ef00b61e62023c049008e3d2201cc4a92302261401c811d11b218ec24e4309828a0c242de449d800a3cda237c1fd040a3f4a021c04500850f0e254918120023864802849d1f963fe422987830b26195a032c4e1095208d48c080650eee1fc43c1846f0bba17141e180051c291776711800520550f0e1e185c59c3e577473f45bd895211ac79f8e0d1e863cb479b84530b262dea1e1c593089e0f0a2ddc04f04120212205c4a92302102c1fe95a3206d13e64d682c3058a3f321e2c4f91dd21fbc72f8ed11c063b741e28eec8a6b21b476e82c11db113e606c8e5e893b400470c95dd1cf511be8258e872bba38921d8c3b11f520654792441b9d323eb40c78f5a8763064c0c78f528623195c3c14219896612bc4d84211893a4092021c0431cc907fe33484c083f300ccabb41eb9db63f5c7f881f9096906864b4841b1ce104760a481431e6504660a28004822b17ac2f185dd19ad00ee7448e27011200ea051c04b11d100e677391811dba3b447018eed1dc6051427c400b8d9e04b40d080a30072038c08a811927a613c420b86b30d561754005894d098a1184248848703d60b948e890d6822b002c08e81a1022a433486a857b21a104560d080a30072038c08a41a181460574adf8038823b461c051411b823645b4200914c8237102c1fe915a80730684051812d04323b2c01c811b0e1e105c20e84f0823753bc08d812d09e2105c078800b057a131c22081151d323bfcaec94530239046e078800b1c8204568fd85348073028c10c8ecb0342002c096811b031600e49e986b3282207fc23782bd00164f4c2688c13023a1e5c3c283b10016056c9e984d11826084408a819e84233a4c748857b1d29045603e82bd001604743cb878527a6135409684f12bb2110408a83d283ff38f471c857b1c7500e6051815d025a068408d818b10aa04b400580390146068410c8ecb0236062c0ff82111dfe0ec43c18795077a3d6a108c2192032046c10c812d05be50441598115039907fe0ae8e3f1c82215410881f903fe38cc71483110eb9046e05181a104323b2c08d446f9df23bdc2bd8efa823b0ef408e814b1ead046e0ba835f001611bc01c800b025a0af43d7811a8b67063c7aa44f9840a00121ecc031008657643c1879507b23b4c77b8efd1dea05144bb446f8eba39021ecc3bd023a05247a8411b8c9a3bfc07d811b0f2e1e141d84211842238121d8ce99219a0ebeaee90d4843301fc03d819f014508467008e3f1c72383c06c846e8343028c07481812b7a4f4c35991fb282102ce70b80dd1fd1028e01c81a1025a02cc0c6835f0146061404e821100da1b3c09685d5053a083c10c86ad0d660ad4371870109ee253c1d8864b0b41028e059812d075e063405187af09f10ebe059800b11de3fcc0d080b3075e04b40c2829d04321ab403d806d0106131c80b866d07b1167673c80d51c2d0f6635985c4875f04b4059859d07b108d61d782348b3b04b405988c2899f106c74043af81ba03646ff42359c42035474040b3825a068405982350432) (ReplayFast.packedGroup 6 0x11ac009800480e35e9c382853b03fe0612009c0370eba1c7c36380350e821ce439e835d001e16b401c853d0ade01c4b09801280e3405cb3740398be60c8a009c35d001e11ac2f983332dca0a7436385ad001602548c0803909ca048c0bc801300860194025849700e21272009c46b09c240ec7108fd11e7640a44a98f9f20621154022847f011603f41d583c116f606dc0094065896e08e48168e251e86046480240398b5a1c1429d8185007258040329228801f1b1c38283b909d2138c20c8009030a1ad4087960100c609fc2a0807f0be6019491a84c5001e17ec34883cb1222081a02ec05d07a5019638297a703fd018e2b5816e801b1154006403780160c5401b405ba0363ff41cb900a800f051422a80068087010c1e1830900c9011e05980df01b63882007c1c3001e19cc0318ffc807308d42f88095008e00e42de4047878a3b9a01bc1c102760fac01b804702f2016c65d40478eba1b1c01a8037031a1c7c0238089883a13dcad2825e808f1d7401a818d06ba1c7c29d813b006e0cf420e81c107d61f2c382800b09c602ac132827f1a96159c2a084c5094e050433484a5090e17c4007816f019203dc13880470111003e7e990051fe23bb4162800e811317c4911829f1fde022414987791dd50a4e06d8821052638547018e1d05da0b145324037838204ec3e585f1006a0cf401b846b000b460420583bd0ce640a47108f3b01b6001201bc33d09d2138c05587cb1a9600da19ec5f3067900de2f89223038600dc06d84b71c41009e013969087df17442ef8c0687d71f2c01a818509d20fac20e8cbb0dd25714acd8751248612f4309847087d700d40c2815909d21f2c2f8846b08be0cf614e866b0ea21ba4191c27f2532150209dc1c1006a1c14005873b0eba1b1c19e8323084217ec2f8806100f601fc10b820d0b16572c268973f07d64804262813b021e0fbc203441185162ca2203c705006a1cec19e86c70e7e063427b871f04ca130209dc705006a1cec19e873f001606140c495af09d2048c38f846b02764ce40c4413b8e0a04ec15d843f0b690cf6363835d232206340c4861509ca0cd435a43238e0a1cec19184e50eba1b1c19e81792322185435a800b02460fbe29c85dc877b488c059867b1fc10cf600580350e761d74363832309ca13a40c4871f0246118c39f8705080e32ec1f7833d2b36039c3688411077a1ad2231d69d127a4802203c035064613a4235840708bf102c7f786732079102e8c08ff1205a38947a184f50009101e14e826912cd0c8e3ae86c70e761cfc0e080350e0a06342ea81850e3e043cb00832309ee0fce269816e87df107412f4323830a17543829601021e138c20c816f04cb540c2aa41c183821f2c13284e301561d74348925884cb1f2c36587a10b5a1a4430993c08387488c1328fe9096a385a0e0c73b0d96162401a8705001607043ae81d90c8a070c2d68159015e06140d7976283871b2c92c86452b96596c2e0959a83831b2c0e0975f0b59070639d873f0b1200d438284e9015e061419a810d0eba49643229601038201fc29f881f0b9a48d4bd3816e83831cfc2c4803509d20614382818d0eba19141a181610e7602bc0868335054e10642718363237e1b2c00585412b360fbc2d7973f267209241f984bd0b22070414883231c423ff47e88f3b1dce0b140e143238d9212cc256832314d229f4b1087e883833f8476d8fc903823f5a1f9c283097a40f41d286c91d9a1fd20e0c2c503810fbe38284190a825804bc7816e8667104c97b4311885a128214fc5e10bd2176c66b427384e643ac7b782ef210909ce1398f5f05d63d2a139c2ed05e241ea08ac2ed05e23f62070c69f1335033602e83f0812b17c42378115200901762c69344806b00d43ae86c700ba05dc0bd84f726a20c4202ec05d0e82002c04a957502be15042b7949d04dd025602e875d0d8e1cf43a0803504e60254070850926a219240c184f709a2101c1f9804b09ee0a84268844108d218ac21680cd04f2079424a8691053e099425b90291e76183c818427380ba1d04137405d80160c54199805d02f606869a8875c823b05ec0bb81a080bb017419980350e0a1d7436397270c92060c4bc85d5293a19a421695910c5a09ccabe405d866600d43ae86c72e4e19241ae818309ee1754268840709aa060c4bc8705001601742a0811d00fe488c34885fb0cc646fcab1893728ba173202ec421083a017414f411d89a2101c0c18979016a02dc382854100d60a8408e84c50cd25644bca82d2823b010c234805d1dd64874813811d07dd101e43085f319dd0cce2848332853f0a7c13243ef8ef218ec07d8f22853f4604911829f0b790cce01a875d0d8e259c0bb817b09ee0c46ad286da81d717e42f882132dc1016e37481e2808f011402340358e0a0ee400484e709c603ac39c86b5006a1cf4b4281b108ce117c05a846307a2002c3ae972702f60d7411883150e0a0ee400484e709c61ce435a87c30e821064274826f293a07ac13895c509320184911805a84df25bc4b48e71032a3c8a02dc05b096e051a132c5e31dcd07ae2d0829c81d700d41e380b50772002427384e30e0a002c07586e90ad202ac19e873f2d0a0ccc0d8885d005e09cc086896681d700d41e884e70832138c274854100fe057c2fd80ea838b0bac79740eb87a2002c03f81d3078e)))) (q (q (ReplayFast.packedGroup 6 0x3362598b608093011402440b389be009a053d56b0c39027e10489208137134c26f938d2ec1022e150809e8107177c2ec8c8280cb0bfc5f2405fad0a25e202ac6f70cfe1be201acfef07364082007c2172ca90036b2d85bf035e1ad2002c00b062a0624374853d09a2003c075800502ba002c02f84eb09d205f40b880350e821cfc045959b033e21bc3ae807b01e2038c2919351232217ec30c84a300ca4a0c02a800d028a0e744b6406582ba067c03d85fb09d61c14005813b01990156044823916520a2c08c4035801e00d404d80b2806b002c00280eb001e0624374805f09d605f40b895c50106048c27484d102ba1c140cf886f0eba078c93f807b00d2038c29193512322475c28680650cb6186430d80550ad2029c04a81af024200d202fc1890a7a003c075800502ba017a059c0132d29027e365970d005d020e08796e4802b56a400a816e80bf14ec37484d10016067c437875d00f603c407180e90d8e148c9a891912c82062c2b484f70bf6074c3d4840f07a6184c1dc959b2dca128401387411162015402f8767016609cc22c81472d062d5a02cc025013e349a007c0eb000a0574005817f033e14ec03e807b01e2038c0078669031213442b7973f0eba128c9a788390d8e10d42b484f7020e0f4a021cb810ac22de2007c00502ba067c07180f100f601f4437817f02ea06041a180eb001601643ae85fb2b4a1b1c1ae8def09ee238c0418043028a003c1488a75060e29920a2cfab0b663a42021c15d033e038c07880d310de0514021400f81c603c4069800f23ed0516148840d061605120a3c2910516293a041c5cf0a6202244b586bd0d920c2c1b496ef0df10166002815d033e038c07880d300f601f40bf853b10de06041a180eb0e0a002c02c818909a21ba43ae86c70e3e0d742b484f726260ee492c805d08825b3404181470522299c0678a6f14ea29940b18300828f3a441ec8e388107020c021866f0522033c2068787028b0bfc54540b3810602cc021410f8a1a1f2a059c66f100d0166002815d033e038c078807b00fa05fc29d886f02ea06041a180eb0e0a14c4005818909a21ba43ae86c706ba15a427b93130772496402e8843293e0164b72850d0ea20d8c059810f028a051c36c951104a6033a0a3c4af171905162578b508167051405984af05fe2af4aa18c32828b1af418590a5074619ccb4687f6816712bc5f240598eba134429d86c70ad24c4c92c84f707721ba47a389212b3609ec3a0876701660164087814506d2421c85d8fbb1e1a418c14881a2816706dc0a382ff0165051e0a3909c816702cc5888a5116164d1c58340b381660a2c5e79683179106de1b78373162229441278b0a83134f5400241478ce60512087c4af16c500d601a8273021d05167518f63031e3eca09dc4e50246118a02ec4e300b904864b580890e1a58745944035806a05f40068121068a0d4414785d9153d0486880839d21950036725911f20be445c88e90ad01b6003208cd05521660b04853410f96b62d5c5a78b4d16a2090c57d40f7af26177c5d240eb800a05740cf87050eba09fcad286c70a2e4bacb11853b015e13da059c28b10c5025601782a1076d01c6b71867880bf09dc11c8b2908221ef2002c00525d6017a01ac071006a3c1c162905e8107440483382c51e29017e04189790a7600140aa87050eba1b1c27b94d100bd020e00281550832150428b84e707720024382977e80e300d416182c11de101662578b870bbe2e32021cef7213e0b148294037879e33ac66c4035a0b23c0416490dc800b002c002803502be466a01ac005006a1c1400580370e721cf4021805909d613940ac83330eba558c30885cd012901660058705006a001401b873900861d74070853b031a1cf439c87050d8e020c38f835d244a558c99b809500e210841da85cc80870ee427484e309ce00240c6818500b21ad201bc03702b2010c002800b01660fac0bc81e30dd233bc0e94037806e001400580b30eba020e36381d309ee020c03f94f4816700dc00280430f9602ac99b875c8157108497d4095a66e108407540438016001402184eb09ca00dc045c73b0e0a184439d87050b121ad40d5875d0c8a5942032c1cb0ec217da021c0370e761cfc01a8705031a14ec0c2832f0eba1b1c38f84f7021e58041f94037800a002c2718419008602ac01b854100fe074a01bc4e9006a00141dd800b006e010c3e584e30156352c8fc83d11302159c023814680b3043c0d583310575010e01a84e9030a06341dc800909ce138c002870500161cec02c80af021e530201bc3b900121c14b0a820f01ca558c0e5829d2626089c33580af0e760a02003c20b124100160058315006e001400381a10115001e01a80370e7203dc27584e509d200140c480b302b20ccc23581230e82002c81380070232004cb72809500ca5e9c2b7854100de010c04e9755092e0ce44a44119800a026a003d029207638847fe8f3b000e3ff40fe8fd081671c14069823501660ab49be40f7800a00d40c640b381a6048411a86b5021e012c04e880b2eaa0adcac3894880930124434408b8ace15bc25e4089895e2dd2007c40d046e4162002c0370e7a1ce43a080350eba1b1c38f835d001e16b40098005083a022412f817901ce09ba009c4210bf6018403f8332800b00d401b87390e7a1d7438f835d001e) (ReplayFast.packedGroup 6 0x5dfa01dc00d0a2209c4a77904e80334bac0c2400d84e2006405a803b03025704ade817f02ea1344005807b00d2034ca398047019620e4a1486cb09ee0eec2cd841b061202441f68665252e5cfc30f84a1001a489421c808b05720d82048c96b0522097c20140478076002cade947300f605d40bf95c10302006413892e7038100ee05a801904e200ec023817b0a12141a023c00b2b9e09c4048817904e2573c02390411e8a3fcc8038eef0402069a12fc30b01110246023818509d21144827850d0121073e287805c816b006413880b5030257040ae95bd02fe05d4005807b28e637bc0e0d4290197097c0e78308816b0064138803b265a14fc00581c102f6060c05b80b51bde12d406585068383134423584e709d20f441b081850be21bac04e403b803209c45fd401984e21074a77801907ae565c0738ff30a0e05e401d40198032060c274846309d604b40bc845f04e207041b0904f0a1e489419584a4838300640bc82710526141a00cc01909b613441d94019838205ec138853f08ca117400c848d03e240e47a290511c4e3fcc7778401125911960e0817b04e20a4c22ec03b1fe5070622f841d04e2061422e94bb08ca470c0e0842b00160f020e0d57d1f4207047f944b5a85212d42f844db8be250a480b84b5841a4a5a256c511079512961378491091a566a251c65109b50e3e036838e893f15843e044478c6a111a22bc6332f050dd61ba94ea886b1c1c22b4137828604da1f3c43507cd0b2e2d782ca893b1aec3be44998d661b8a24ac64f0ef5121e7478e67032239ca23fcfcb046e3862237d0392b2a40ba233d32d0a11118e30b862908e1117e138932c881b14f428b805c84cf3c7c133910e880f002c1b0429381ce221a138c0050eb50276384940c8123401c7f98f45207240bc10080908077027401d4267858a41ba0e7c2670c9a0a4c13894b908a603740e743cba2d6482486b43c38aea15e4196c4372b85017e29d8709065a0cac02f80af2d0217321d9c6cb29b50e6e5518093151d00d601a900283570ee42748009030a5a142844083810606aa199c28b0522296202fc5b900bd0b561ab834b18490b0e39a95c2835f013c0d7810e84e7537c33c42658c6218dc06741ff8f6249248cf41ab991a321a080c20f0f26127a07dc421252101260248f1f020218ec07d8f2a835307048bc415985aa033a080c63b12be3d92064c0c90e99004e00980050f4d03263a786a7285d029e31986892f0d0276417859c802709940098177013a0f0c009409d8ace0994009810102b2001427584e5035215b413f8333014e0274baa81ab0191029e2b6866902021c1405380bf094207fc315816f02f220ac3a28038835705e458741a98026159c1328159000a572c0b881a90b120eca0d4c265002605c40ac95cb09d613a42b3800503561d140d4827283570994009857302e205642a084e50aa648bcae5860109d613a42b380050e0a06ac139c5ab076506a600981590ae6150494984e504ca154c91795cb0c0252dc2b380050e0a06ac3a1812d23f2072c0b8816b035259a473e8bfa8357139427586b50356147201cc7050e8e1ad419a84c0802700e429d827300160f2c3318705296e004c1e28647237e057e49b862c807300e4132800504fe52dc1cd841d2b7615040af817b054a0b0a1cdc005296e09fc01c826502e60a945fd427384ca09fc0d1803984ca001401c827307360f2c92783cb08425824235840709c6561419a92390b3e48021cdc26504e600e4b04846b08324a9c1cd440baac646fa203c3cb0dce198c2c58705002611ac323859f2d9a1302139c03904ca567400282732b760634996800b07e7195c10843d988c2139c260427380720994139818d000a4cb400586570072001413282732b3a0842139d2a7083211aa01cc567000a09fc1ec95bd007209ca1ecd3d500160f6450a43eb9c4e4134229904087b309942b393d5000a0634197924f00721a445fd403b852200ea1e7c10d001617721e5c4210bf2084caed41e790b645b20d6c1ad03cd0f1621893d884e3050c0a48f6484cb09941e280b7001647542b98669000a4cb438295bd04e2107465d94c7030e25e41e5972284e3001413283c5016e56f401c91d50ae6070c13843cb83060d8429d832d295d0f1613283c327aa06121e1ccbb09d211aa1e0c361030d017e351805e877b060c23542eb85e20bbc87842359eee3d3c1758f648327064c7938e75032a3ee20c9c193046a39aa0c9c193031e3dba132c26527aa061c0ac95cb0ace0e6a1d9d041047241421cdc00500722fea19ec9c90abe2822191c55f15b10c267608fbf031e3e22180c1592b950b5e134927c85870b5c7f942b79f4a3d140c89024853f408c7a181911f49099601c82648527390472e86731cb10996002856704ca0564ae5817f17f5099e1338efe84e74b9c138c01317f5099e79086731e2d099613f80052b7a061428493dd0a0d04460888ff284bf459c86a867322f5090e1099312846b064475642178932099c2e642098c9e0a3a103c56111c107fe04e80a72c01078e79f81951d05070e2169380838329842b08086836f10b497841a3812e02e20c4d2330ab90516ab183b280b30164065413b8c2a1894234412187363f8a08cc6150c4a11c2083c107243d043e21789550129041e39182de81d744c488e839721f9)) (q (ReplayFast.packedGroup 6 0xf7211ac23505da095225bc2ed1f250e161c281c8896b15dca6b8578895b3e6c73d818f1e651296078920a89430f14250449b9fee0bbc7ed42eba1120bac7bb4497a25244942bd912085e30034009425585e241fa01ec03d217a41dc12a8e98892714ac20784ee87c30eac1fd959307c1024604893cc88cb0c2c5e7422b84560672048c6970d3a14a2032c465012201920e2c1c51e65051e0a396b6891b134c279448796a60c1c5cb44698112504a233d573033911960488b8c88c327bc0ce415faa32084c323815e88bf31fc2558c9a88bb0bfc1858bee88731b0c9ed440d8da60c2c155836b2a46485a201c4b3157101c6148863700e21602200c36505fe5a621f9c3f318d212cc64b43f3895e51621eec5d92e6a49ac22b43d99bfa20d444986032f210f5ea278dfc879f173c1ea96e5051d0f2e36986b911b50f0618582f2877722cc55643b1850a2b221ccca5b16762bfc59e824f16710e5e2ec830706da214434287c886470c8c5aa830717410cc635c86c1172d0cae372893286530a7485e432386162e8417f8bf886130c1c5e042d7955e0df453e40a9aa2e19e405484232f310b363b196dc839f089c0e742a986ca1ae415795590bfe0eb427e87d908950a7e154854a8227132408982cc852718d437d4281a46e1c4c32080ce84e312a407a426d84520a6a135c36b296a41aa060c0c105fe485a131c37306d20dbc58342618dea156a12fc8f329d9097634a92a484b32a7c2998a9484a3020403c84c4849b42e488a839d21d9055689a8f8b03223f02090c155201204847fa41e383c6407a122c0b1051d08e6bb483230bdd088e35284ee84231924b66420f9fda08447f442018402083a10dc431086e12f2108c57b1fd5083e9fc81c884030e1c0e441eb953a0d5c5b641e58bb20a3a047d01d203e15ec80d408d811e023443a41cf83ca09ea08cc11920910406080900e83870da45e941c18eb61c9a0d9c6c10945046e08d904c83570204a5241a989a6069e1e1855682ab05541cc83971fc105567fb839d1fc9046e823857b208104664769042820340342bd900a81f730d42558c2481cf039cbcd40f3860e22fa072c19d18c6024c60740d3801211542278d0a81970da411140c78da60dac1559751233d02d6a8491b3289502be3ae9710814f141c248857681473dfc7cc85b11e9d027e1b480670fea5bc2048c30706162d4203dc04b00a2112201bc63f0aca12ac40a40258e2e097438a401985fe22fa006c0190c2a00341388728801b00643128615001a00241dc84690b1200943ae96ed263e08e46f640258b12162c3ac8ded004a5bb2006c00d00322bbc1a18037000a0d0c006801915de1d6c01b4049ab2a359201bc41d0b8652fc8e183dd095200241dc85890b161a6c141931f25de09643288dfb236200dc053807b0d7215846634023a34e1c8200cc0230e060064006835d06be0a7429e86c704e24b9c9969613009209a4a3c84672e7a027c8e1805f012214442879225079e01742288083053d0246006805f0121027e011800d053a09c402482690d8e1c8430c86130be6027c287937f0e96570c2bb409f801a21bc827404984e201240bf8179013e1444283409f809205fc048c271209d012601182710d8e14f4973932d06be13441ae870309ee073c006802304e24cb429e92e70d8e134427b9613081e0d7c94a835d0e06006408d904f02ea3b2c206916b03e212dc0244023801a017c0118091013e143c286853d0a7e002c05a804b01ca126c24b80a30b76083c14e8263018e0d8438480cb02ca0cc40d980af0129032e38482630096227cba382b903560252048c00d00be008c04f85110ade1d6414e82690016195c28340258966020a011c75d001a027c28780b500960b5c914937f01221d2c0128023058615da05ac00d013e017c288800b0eba0fcc02f875d0a0d027e3ae800d00be413a048c26d24f9017e0ae886e807319ac114809f05010066006841d0b8652fc21680190c9200e4ae2853680731c0c14e826104d618b200cd4ef001a10742e180192b8a1d6402f80392b72084201cc00d083a170ca5f94ef0032017c21680f30072012c2468493012203ec961853f00160914acd85bb02021a8435395f50c360a741b081b3018e0d040b2802e81231bac94b85cb0c4d00e6ae287590421006600c80050eb10066006841d0b8652fc8e1805f08ea110427d94ef09a2413c287850d1ae600e4237832f003101ee31986891471017e006841d297e170c21685110a2a017c3818649053a07ac8f5405f801a10742e180f30a2a144428b850b297e10b4a77829d0cda47ac063826300be002c1b08329013a227a02fc6990d3e25fc10d8ee10309011e97a8716807b4d5412682511d1900ee1d884868073413cadc8506801b09c4006858b0b1200e42f88ce88073003400483b904e210746b88181023257fa00cc4e708c20f6401c848f0aed00360068155027200ec006851104e200f400c85170a7a008c6fc94d10d9617ec03d80b8803300340aa8855001a0554005803b04e20064ade807b28524b9c36581390a2e53443848360807709c401d84ad001900f6006851102aa00ec29e875f04e21724996803d0302011c048949d001605ec0c180b7078237bc7f988170be206a402f82768123070c25a40478a2209c41e5403d82aa145c235803d09ce) (q (ReplayFast.packedGroup 6 0x3f47f981491eb605c40b98eff1c82050c08b87970f0a054474c84052bb24334220825e82a33fcc86a95c12c1243442bd90cc81fb3fcc0a48f5b01fa03e42c68fac829305442c58151133e23dca7690cd1d3203a472081490f060eba0a4d2eb1dfe578ca3890a90292580a2c6c1711dfd101620295dc8b1721547d645899d4243fc23b90fa8af3244c73641ad8cca4a5c2258f4d035915a6005819c80b301649ca45679f42078c19b80148abb0dccb5c4557ab6a1d048d545559f0a43fc177908e8a9b3a341778e6e8a3b14cc0ce44b5826a142a156c6692d0e5e94156445f893248aa20ec499027d0f9626886c709d50be614f87f6855312d4b0d419ba3d2058c1b48897128104ce1e884808227148c06740bb8522044c55980bb02662aa42b584d9033605842ab419b8522044c55980bb02662aa426c819b15221ba453e88d504c229a447295ea82670a440cd8a9102c629f4130813283370a440898ab3017629f41b7828b14aa19ac141838b24ae562c55284bd095e406c46796f521d60bfc53440bb816a0a441548aa9099629f409a836f155e02ec54882af02c6153420640bb8522044c5598aaf14fa0c1c05a86e5026a0dbc1458a550cd60a0c114838b24ae09e405d81d505f21f7c3d2819a85530a4453e80b502262acc00983e515222abc15781350552103455887e10d8e123444e812d234229a21f2c29114fa0dbc1458a5502262acc0b6838b14fa02d409a92d5289a15b415c84bd154a04fc4a841138522044c548800b14d229f41a2836b0181044e148872b07ca29f420e88b7108a044a099c00b14d1044e55781130266033a1f2c2911562002c53487b11146465c20e411386ba4a02063d2ff07ca031c1bb80b50dba1cc445a918d155a4d045ed40c787ca002c0638b7f06fa2d3a063c377016a1b74363845f018e14c4089445f8dba2abc9d6949682270aac1a2860d0fa21af418581130c0d0f961bb80b50dba1cc445b83e5108a2d848d08c2287cb002c610429f86de0a7a1c3c3870dbe1b041a996290e2617f492e88bd0ff6477a1cbc13f02121472033c383069a234c03388a3116a46da1adc3472d3502d62aa80b518f62ddc5ea836f1ac231da05acb7706b602d463e435b872e2cac1ad8c19154e032c63c435b86ba0e2c1ad40b58e5602d48d68c18816b31e41b580b5154d0e9e62691992d350e5e63b8c7917aa0e5c63a86630dce0c1c1b6828b074e1fe44408aa686b7117c1f2855d18322a9c1aa835b18f515761a38aa68aab002c63b43e58aaa31e4804977107c9117e22f855586de2f5222fcb7708be0d44553445f98f22ddc185831521b50f9686d830717a902861f280a101a1104622f84b3095e31aa1ddc411077612ac55d82851665154e52b85e48a971904389453b8d8e14e404d409381262d7a29ac3950391147e30986450e3e2f2ca7b409182ae0544048451da5d654ec90f410d8b0a1b0c086451987061f5228ac6410c7e2aa2287c35925b507ae1a481ea86572db461e832b189d142e36c9436810f021cb5a40a18142112a27ecc51060e2f220afcce114e90026004815e813b002404e44f98012249227ac009118d13be00488c08857002421544eb801215a2260c0090981139e004922689cb0024b85438980120e22271c0092859126600494d085a70024169448780121962082c00902091176004851888ab0024912444b801218b2222c0090d69107655692ab14f910061a4840088330df4610440d86de112a201c1351a923d02200c03f11e90f8e49c828e872b0c1c0ce431788ba121a16dc34508190b562af840284c30d14200423b84c24b8211cc34919cd031e1a280c6842f0d1c43b41cf8cce073a0f0c56324c24bb433f84270d1632242a2405d883201720e6c55f12b504ee37f887c823b18d418b410d8dca222203bc37b00ed039e15a849881a7199410b404982e60472021c10d0bb9002634d86150c4a00241dc8049008614ec073817f02e205f48ed844508e20cf2021c0490c2a1a6c069804309ce476a069c5ed0091010e400879f01ce012400483b90b12163c09d853b025a05fc0be881b01a617bc0e8804305aa138a073c0490d0e05740e68df50a7605fc0be886f01cd073602485890b16463c21093a10a7605fc27540e789ca0b6c275404980120ee42c4858b0b1e0124036804f00a23acc91e8d6f14220734668408389f61802024c0090772012465481e10c0901262c4858f18e6173c29d812d047201240e8823a809300246b5823919fa1154343853b010632ec27d80e70b2a11d41f1804884731a1c6b58c730a76020c65d84fb083a04b440086150d36286c0c1847523b6206c11c84ef0b12162c2b2855f19aa0e5466744ef8d3618548ed80092b2a010c16a8db52ad636ea041cd6b18e613bc069808289df35ac29d812d1002002430a869b0306476c40d82391ace357422782d50085139600483b9146a13921cac5d31991020e2c58589010632141ca8c8a89c7175c00483b90b12162c68184e31b7a020c642433d867a15842b289b689d736e46d4839d1b35139e0bf853a89cb162468680ce89c700246bb85931b79039e20e84c501ce01a42ca423b8012162411d44e18a3e04f226dd4651542522a11dcd551aba33f411d8d6e899301bc03484c687370e6c57b43dd89a64e6424642edad9a169c1e942558d72) (ReplayFast.packedGroup 6 0xb2e6f1887b0f6503f64f885d913e502b616580ad00960144224804d01fa278c4878967062626240b6890313a90c4e026804b00a211244b3801d00360c7c0b7837913a2100c4b040fd809601440268579059601ac027806d0b52149c8a7831b0626452c2aa80fc8627012c028857b0c850b2e056875684330e0c92840ad895a012c02884490626279402580510892277c4ed855913b21764035806900da01bc056804f05960864b528935063a0c2c886431380a2013c036806f0eb6156418984af09d20b2c51643138ab201b40378051009e28a416584ab13825a944a2831312e913a6035806900da01bc056855900a2013c25782cb22d2177c508838f8c8a1b1400f806d2cc6038600f802100de0d7c48d812d071e0384a4a44cd91960a444a24313857a01ac028804b00da0bfc1898588895b1cac3ad414d80d201b4124828b0299129e0b695ae8933194cbb64493a5ae134c29c80052549121e58c8b1b26122c5223fc30705fe00fa237c35f007d117e35c853308bd0bd617a88a888bf5bcc9b043b187622cd222dd6a5007d11661b293f0884710b4005842288a3002c5d5444f8d9e1c04222443f8096014403d84a70991108e9618009237d106ea5b9018859b0b34ac74375a086097c8af4287872244ca0cbc6b9007d01c6257865300e100fe01f804117761164394404180822dbc1a48287174200fc1ba816104722ef40cb87dd115e48dc5d497a7171a5c8401b932f16fd0dd60208b6f06920a1c5d08375177a234c45191d519da2dfa1bac04116de0d241438ba1007e5a1c5c6803723aa2dfa0cbc041032e2dba143c04116de066e1a4808982c6066c45194330ac247d2020c03f08b2252c0208b030a5a2ef48de8b0f24da121c272834306ba1ba45d08bbb172e0f141038b7e808301048d68bbb177a0dd453a404188b223ec5dd803f0112010495480028083010401f8373204a1d14124870908b213bc74480c3171a4a3c5d08561257a29d211fc28b014b0a740014089849200fc0ce828b10be000a020c03f0f4e067201fca75033a1d6c20d823f0c6e00fc5b78041174211644a582870cd613941c596e92506108c05283390d3e1a9c15c82e702c2188c5bf80892d1615245c69651107a194c5d48859052619d42e88bb0850f2c0c14380411742087c32a811d16fe068420dc03f16de10661ae875c847f00fc5b78041258a2e8210bc179289900fe0208ba1007e4b0410b836516b5085e9d18bbb00822e849a8834314ea0674b4d819b0fe500fe0ce803f16fe12cc3b8803f16fe01045d0842724a506ae41e88b9047e151201fc041174206741b481ab007e1fccb4d8a7483574e8c9eb8bba832f5aac5ad4041842e06ac020856d0ead010610b875700822dfc5c68217177615940cb884d23c5065e0d5804116fe12ac10b8bbb0c7e159422c894b10324f945818487032e2dba0d5c2170eae085c5dd804116fe1594bd38b8d0956458c0d594ed2091010610b894b008210645b7404197da05b402095b52c35106610b8bbb0eae0da4b8391d5265e05845d4888d14e9085e0ce894b0ee62dbc22c83690d8e476c1a18a752d361fd48c6934116b502a63288637052208846f18347042e21ec054440583b2311a1d7c343235d0e3e9a8852307a50e1618a9002856f1ba426886c70046001429492eb279904c680d87412081029e185979c805b0e14098871f0c8a192436380a7005a106c9e6817f0252048c1c7852107220ada1c7c139080906161158002826300b409840a7805a1b1c053875b0e41029e016838f0aee0e14286853d075e144427d86490e3e029c23a80bf0a120614274845108dd0ebe36395c10eb64cb439095ff017d0e1601691ae82071064648402d8d8e1ba401693510a460284363856f005a4d4425e8725071e346429183e5083613ec286853d0a7e018400281b10392040c274812d06de0e5418a893d21da43a4875907921de439c2d8844f07c106c60c3878f031500b636386e9083613440168741265a4b9c05085110a1a14f4178923900c20d7c0e4838d033a1b1c973932d0e060c54308805d072a13dc0bf8183095a09a48888ae708fe000a050d3cd25d61012016c6c70dd2117c39e871f07ca15bc20d838f0e06120c050802d03920dbc1ca83150a220ebcae08ff6805b214c0168481279a040c0bf82bb127a06c4b34844b070a10fc22d808e8143214c17893cd25d6040c0bf82bb127a06c4b3480a104dd117e3c68720883746b4363835d23ae1d04392440589a2124a1d7cfaf1eba063c74d438fab5e15ac177c75b0ed50b1688994610dd21262160c45f0a2e4f7213ac75d2379088e1b5835a82a31a5c111408381060e3c752413794c2000a08bc79b022d020e027804d1cde1534041815104ea04dc7314275825a0544027804d0a9a24a20a8c01f00da0af40a881cb1d1506461ce8002830301a403784c70001054616282c11cc63aac0bf8e888107013473780511d7213fc0418ec4829b0a8c00141378b6e04da0a4c409029a1dd207ec4ff12c9000e07e8ff30006052420d80e30999000e7f9814901fa106c7ad8fad032242f446790a921ae3bfc0a88e4103025204abe90b5218a09d446e90770f220bbc3ce80032b8243420a8ceff1fe6052407e8fad21ae106c07195bd21aa067c8688fcf01021e5cadb87852b92433207ed0d721aa))))) (q (q (q (ReplayFast.packedGroup 6 0x6ba0f3c6cf01ce5e220d9c6b92a724ec2073ca5300222c640738b230a662c8414e82910026433c7f5856d162e49fc0d940e79646004458c853301ce2bf41858a5303ce2c8414e82910026068485041e79646004458c80e715fa468444891970dae2c9c2a98730804b158401240e780222c6458d8b230a66079c59284870ac2039c2e792c3163a4ab4b8c41e780222c6459196a5162a0fdc59040119642002c0f38b2514a62c841488b23053a2bf41278b1d0c8a004429887c7232205fc0bc802d1fdd00460f38b2500222c9c5298b2115fa2c8c1278b1d06a20c2c35e82910c6e1ba4b2c828f0cc606e42e780551132227442c87fb2f060e84b578b16835f4fb4583401180222c84591872b0cc222e442c96a1163a079cbbe8b2480232c840088b23035e22e4b9541af83ce2c9436384d11646176427d93310e66216444a950b2b2a2c54a799351163a00349c34011962e2c8c59081e7164a1c0c27d828f2d621bac192866507da4a5c2e7820d2e5622e442c950b09a21b1c58a84452a8219242168011035e130401696ea83cf2c843198b230d7213440f38b1b0ac21c4445588a911461ccc42c8845232e5cac5938239162e15bc11882c7041108e62b086b908f209541e7845684631ba42b782c707c5079e2688b2316421ae40f38b152e0e470c5938b170da65cac45c88b710b22114b50938b1639079e5918b2127c6159425988ab114612548cb828f0dd60c9458b8661164e198c14941e380da11520eec2910149076e2989320835721640d540f781ee00fa0e2c369074506ce25790c683434a5423e8fea830304d47b2416f86b20212087c6b9021d053632882ca822b0da41ad410f860e0eb41a487f52da903f60da824081cf158435c83d88003000422740e1800208ea056c0010585025600080948117000404540a98002043a053c00105cd028e00088e4810b0004193408380021dca03dc0010e3501be00086f080db0004073406b80021a32034c0010c45018e000842e80a30004150402f800200ba027c001010901360268115093501360e28f348097194413940218c6230ba00dd175059e4562000c01b00021cac028401f8c9202a200ad1e50e590006000801500361cac3ab806b00960134a768506802b013c00a801f0042038403d801b0e560004034806d00de13143ac82a5085a000c031842b13460a44468404f8042038400d872b0002013c025806d0c26186c3ac966f000609ec031402180020084264801b0e5614da03dc33d02da26ac2b289868043006c00f872b000201a4027804b00da01bc26287592cde000c03182770cda4d7419b89ab0042268a031c1dd11d60a1448c401f80361cac00f80518a6e1324000401f8036229c00d801d82c208e200ac06b00d2067c00d872b0096013400a816d0722078a00ac01d00d601a4036806f002a01b4034804d00d6012c03785670e12006c39580010aee123c242904d089606043248758803b243c824401b80361d6c00f401b80c6007c000806b00d2014400e801b0096013403784c5087e0e4c3a0816f033e09ba031c01f00d2000403784c70832068200fc01f0ab21c14000806900da01bc03180830cd24c7c263932d145e28f44fa8013084601ec5104083800201a403784c480f717d42e8808280c70004034806f00c64c7c262406380c60004034806f098a15644f68051009601b4037839313d217e407e856122f5018e27d800100d656ac028804d121e4eaa00fc0631481000600f800080c701a403682a511f20a44001402180d2013c025806d054a000c13b84cd06c60d4c0d9401f803e028c010806b00d2007400d804b009a067c03d904f0a0e018c009811a80f701ac034819f0042007400d804b009a276c03d856d02de141a051c01f121e029a041c051009e01348ad8df309fe028a010c0ad0462020c0ed802105b249cc484402183b602b404185590096053401089d9018612bc75640218ab201ec334856d0ade27fc01089ed137a0fdc516414d815a0534041804f27cd076e0568231029a020c2ac804f14524f9c48c40ad829a15641c581e7145224640ed806b00d2013c05641e780d201b41c582a303ba000a0a6c97503ce0e2c0a6890083cf25d42ac806d00de08c448085f903cd020e041831106da25d2188c08306c61564036806f0bf20db40f3c559009e012c4bd831112e1020e1b18083046224741b180830462246416c89090ab2079c48a42d980f619a42b6856f00422434485890707ee2472118c6a905b21392041c55900a2013c025804d00da01bc11885f906262454041819501450c4e036855900de0c6c2fc823106250c6e118891d06ce269a189c31306fe268a189c36306fe1564027804b120a0a3c188c5d90cbd079e036806f0bf2014402585d903ce020a118c36300d2013c025806d054a09da05cd13308ee44ba056c19f1fbd029e02580510f710086028804b094215ca00fc3110eba02b4034804f00360084025806d00de029c00f875b0ab21d04070838f054a02e41e9827703ba113446a8931049e26ea00fc75b2d4a1924056870300d2013c00e801b003e012c03687410e7a4d44152841904ee0aec11883e5078a112a053c75b0ab228a4070838f11d625140538a16862302b43ad805100961d0439e819d062612bc25989df06222712189c06b00d2012c026819f099d) (ReplayFast.packedGroup 6 0x1c14162409182ba024201cc38b007103c6078870b146e0d5c1a68a7a81e32a345e8834b16b903a689c84b72215035611a82ea818b04e409e84dd021213aa022d015008a03147b680e91d5603540c7820b1c9d03a602280e92bda05cc72780dd040a4482074c0e9225603c4a4e8491092d03c60ab818a808b03a424b912b202a0114252911a808b07a40749125018a3db40ab8f0b01f2050c02283ff0ef24054078814b223203a489280c51eda13fc1ff81571e1603e40a188312996045c22085e72e5a44b20f4c0c501d244947b681f1223613fc23a81571e16095480a80f101f2050c022877902964464a5881e884ab03a489283ff223607c6244912a8297105c0f8814b02b6013a074d12b04aa096c80a95c11d56055c78580c51eda017cade800301d20a341c08e4e84ab096c12a9121018a3db40ab8f0b01f2050c022877907f20ff488d850d254e405212dc43320290956a77901482af40540ab81711f6d055e80a8157018a3db40c795bf1d55082e0b98fb6818b44ac4739015018a125a0fec4f50d9e1a5c105915109c256b401495d2829743940fe814b20c10816248912a83ef018c236414ba1ca07dc10290830b4644b2019c14b006610245a04247883e12ec02742418c8e1b2c1e89561258647f4985423b87120e4200ac565002a19fc99042398cda112a118c377074d089e32795208413030c1458653095e126443d933d248e490412d41e5a1561d0485840a786ba029cb7440fb885a10aa030c40f2cfe4dca02ec3070a661b9409a858310961f6c422840d0d0a1bca02cc0fb00c2017422082090e1a12f411881e522be14cc1138059186d079602e80610882082438684bd0462004c02c81e484632f3c61f81351f0a518481e420980ba089c10497a7188d082602e8061044e1104259801304125e9c61b853306e90826bd38c4880c3017403091c30412089e2af90490882578c12f93cb22c6441c259819d060e2f32030c05900ba0184104c2b7188d018622084bd0e1a01742af916280bb0174030856f0ad603ec6188c47084a157c8f1802d0e322122030c05d033a01842b681e5987a311c040c5332721018602e8c3100ba30f40408849250e4ddc030408180ba067429984ab0afa157c030c059188d017602c805d18922a7c2af806105aa30fa030c56f00e230ca02ec05900c201743ae84b308821b1c0058081000a157c1fb8b650ade4f3401684bd00f705c481d406183ca12cc03d825900c22a5203dc4b300ba1ce4335856f0ad62a4c54b807b0abe4aba0f2c2bd06160a441a8824f03ca082447f8885041b1fec1d4420980ba1d7439c866b0b9e176414781b9187215ac09741e5896614cc030c061234103ee3ae805c80031364b3280008103311c0058b6680bb03ec02e808103ca08245e8830709f6578c9ea853327964412104cbd1026a079e27d8533208e4f747a241e580b25c5418a92e703ce03ec04084fb08821ca47ac802b0c5e0d0c0f284fd03022f220f2c6d7041a08240f28a96841b1aec5a68b6316da299c32983070bbe0a44a904209841229ec1e08bcc8413132c37f86d70a861f64a2441e781f60204156971525ce13ec7ac834303ce1bfc265937707ee20ec19581c883cf2a5c6218b6703cb0c8c1798c4681f701740408bcf18ca1b9407d8c3303ca1694bcb828f0d2e161c54f82ad18921bfc26592e72e2a1c94628803f068610e20f2c56d18924ddc41d87db2e2a512401f40fb88ea016407d405d8e16016402e41af8d7214cc99040fb9866312404084fb048e0a3c2b985a480bb017463280811892110c41f88ad0ac651b4a20405d80ba03ec984808081f70204625845f178d020607d80811eb2017207dc0fb26da5c14040805d06be04be016804307c903ee5e28c3f0102310402c9715186e0c542af80e7860e442a040c081187e1594b82931f189230cc3b785128103020498f93e3115a1db42b284410e1a1602040cbc527c60c1c45787fb29065b52020c6c10d7215a4020402b829e4f7409f813d09da13cc278802b01024f4202ec059189631942af805d2516471c620405d80b20174625407b8c6a216414981e52d4d0176632805d18821ba42688c35088203ec2af842723c62134425884910321f6c42292870a8a1524341869317a2503c2068531025e063c29583d508f5017622080fb186a157c41b405988825e9c073807b0ad601646328c4101f61b5c299805d16e2048e8cf8061a78e160a02ed7a701f6310438286cf025a539c1ee82c104fe2f44bcd81351e7501662b586c700b204b41af892329cd01662b580590e721d0438286c709a61114bd3866b10a6017409182bb127a089cb34405d862a134c27983dd002607241ca96d080b31b1c2b597a709a619ac38287250ed64b9c0bc84f309ee237c1da8541296e09fc02e80612dca17cc3a2805880f721cc30c97a700f6120c2498315097a1c340e4839521fd01eead78bd118ca0c1c03d84db062a4f24870407b825a134c36788df29ce21cc03d809b01460acc0e386e908360b92073d7a701ce30cc07384ab0aca18fca36881481cf1c2cbd384d327c622bc3fd80e7035e30a437495eb1786028c26d80652da906be9f188ad0eda589a073d3e3115a1db42b291728023004458c8b230a66039c59381e715fa1af40d741e780222c640738b27164614cc0f38b250d72)) (q (ReplayFast.packedGroup 6 0x15436382b70f8e00b40bc852326a2028202ac0430072001617880051eb101360d08fff230e4282024c0430d7a0af4185804d0a661b5c8d08899113a4cc43fd804900aa01841a1852304ca033c2ef8597057e020c00786ff09961272030c055057a00e4021801306160134299835d00c2403202ac043061601348d0889d0ff6015402488910fae01a6a248a7a80ab0d140e2404d809a020c185804300721af402a8a95068a0da41d187f7108a5acc563829f01390156185804306a2032c127804918721fdc32286c52c420272026c30b008600e435e8091009a032c148863700aa01a4373828e809b2b0c0268a9480ab1af415e80cb052218dc1278049186e01a461c87f90fee1fd41478859108a4a1c33181b90b9e5cdc33b80f500aa1a2c304857b0a8902765e280cb150102461858043057a0d740ec9351001e02d4259855f062a400412f90fc80930d4414883a88087048c05f80d3009200e41f2830b057a010c2b78315220e400c2af95e301223b2c98994ed0f1e429482d81b7054a3912021c123017e034c01c804907ca0c2c15e809d008600b41c295e308fa0244765931321c21e3c852905b06ba05fc43282371539027615e834306a24d4455684bd0abe047418a90fc80871b1c01c80490dd2048c1f284d106160af418a81c900860dbc19a809d21b5048e02484d100720c2c36397a70ad65c94b20853909ce0d8c1a18aed03923d1c17c83a280930c2c01c82bd02925e9c091834506d201241d181610fee1dacae191d52b5e211410d8741062a46841f990ea8247134c0418c3d0a661b5c09184a90e1a08449a8817b23a505261858039017e034c0a480bf187a468444887d7289207220a4c2bd06ba3d6418a81c906de0a841a88ac9021a044a069c2bd080a003a05fc30b0196013456a408787ca0c5429a812f00863ec2034c6d5029100e68d6803880c311f486f404d868a058c0244039861600e48d78343009a0184065804902c62b6a030c0392efa2a8c62a824f18c501368d783430d8e0c2c01c84d305de05840bc84f70772012402687f72daa2f4a026caa3100a46e4bbe8c5480930da42a3403986160ebc58f400f837e06f40ef91ad06ba003c3a08f58801f0c541ae870306724be439c873d009204842f9829d25065ba4114816902ca215434f802f2e4e0aec959841107ce01a4225803912e6003cb2a80d3009a52dc00e81c907de203201cc0bf07d200e2024c35d25f21cf439c833903a20c54af18ecb010e4a0cb74822904f605a40b280490d6609e4af6960911ae06dc034802f116201841db408786460c541cc808706e642720efd1ad06460c541ae90e1258e0d441cc8ad5019e2b5c1238a82837f08940df822706960aac1918bf903be1f349a04227844a06fc9a3824f06ca2fda0dfc31f037d089618f82c280ef2b2c5458077153d015e163823300ad06fe1608b9c837b31245b38c43188e093c54b41a5853a021c00141498bb2089a08fd589003a047c5e74057819e099435d85df0b320ddc02b94e329aa4ea40df88b9116a0a5c14a830b2662463453388c90b2e05243d68225037a069419042c785220ddca7142c58d8e12348ea817926a10b0e1608ad706160d141b482db07462b6c3fb8845273e2b4c14f8a828583310c66380cb019d0aee14e85f3256649941c5886f00b50ab61b487e48313038caf681888213042400142a5846e2ab2151c00b14c90a86870874121b50a3602c801080031ba426f8000850b0584ad78163173d09ee335925684ef05e4a5142478d761b64aa241ff8812583a0f2d35116c1055e3248156823b12cc48b407182e6007e1239380803b2ff45ff801d17d21b5c0388c010a6607fc13d401d80e230045ff86b9023a0074601856b0ade007a038c07117ae19245ff81e523225a9420c80cf16ae032c5e441e580e24cb45eb407197fe047400e8c03019e0a145e4808317e60fdc2af8be900e215bc5f0411d803a300c3d3827718020a34585828b0caa00746018bff06e6033c14e821f050a2f24041835d17e6079408e835117ae5a945ab428d803a300c13b8c0117fe033c1428bc906ba4b1a142c0cb04f7002c5ab4277803a300c9d187a6803f2f84aa48bf2803b096c067800b003a2f24223801f17ad096e005801d17922d5c600825b2bd100763958b57003a30041ae80cf06a209ce3ad804484b7228c8cb86512c9d08e61bb84a2803b00745e4823904b62fcc0b6832c84b7158400e8bc90e56096c137c3771149096e45a884f25be0584a0b8b570f7e033a11ccbe104722fcca0d932684732f8400e8bc90e5605b411c825505522f5a12ac56526c2265c456401d803a2f5c11c8254803b1cac24f8bf304b60074154425b893e2fcc1c191c317d21b7439888b5231a4b7c4a380ce84ab4d8445188d3069e033a11cc6b917fd08be06b86ec845b4af456540958c5608bc116809483fb3c3c164906482a7054c0fe41a3a4c6068a11ac4d109d5082e2b59721056e1d72102d35107a507c68699127073a441a07bc0f708cd07a680c82de831729a45be8f5906ba2d84a888b4e817302e47574173a5860f44323938108e2107ca5d4157885a08e20a5c3b909524c2a0a1d563022d04f62ba9178801310b496191bf001219941204137853a04da09cc36109b6011208bc5cd2c56171a000c7070001042619983b081f3) (q (ReplayFast.packedGroup 6 0x2af4619835101822f9208ec047007600fc08a82a902c2020c02e9251116a22f48c687fb28a22a7c1a8969b03390456023805d0106047408a84bd0eb60a1a08ac083007604540ce803914e62db44ac81c8822b020c01d8047022a049c01c8b6302462d82093cc231866048e31a82090519045601d8047024618dc14880d3022a146c15587f910b212645a84123823a011c25e805d02461b1409385228263458c3a09130824f0bc426984931e3604c2091c03b023a011c0678123007e29ac3f6820b14d9048e0678265008e00e416683450d862af45578a5f0cd6048c0ac86e705262a2c3fc847f2da9048e0238abd019e0994bc1887f100a1b1c26980051875047601d804708d200e44b5403b80760d7cbbc403b80765e7a06cc11d154a12bc556403b8ad61b3c023870301b2048caf1927f2d4a3b2cb8a84830e7a1ce430d84f90282049c0b8819f01c609f40c983bb0075050648d835f2bc64f2c08341238ad60d7cb5294e7025a0c6206cc7412e29022e1a38653095e0a44245925a80bb01741af808b06d20dbc5a6809d80722f3a045c35d00bb017436797272f3e020c1b4826306de01645e0405d86d2017401c836906de020c5e7405d8a460174023808316d2022c5b1856b16ca2db43f6803e80bb5de41ae809d06c60174b81866b04c502761b18621013a1a5c38e875126f605b402e409d86ba10f4310862b0c320d8c023805d0f96098cb3491f92cb60272066c36f039101761b783770385011ebd3805d008d012e5b98b6d052218dc118804b0686033432481c080bb01748e1808305de002c0b081c918c6471461e409b80162a7202ed1c301b25e9c02e809b00162b240e491c515e5017606c97a7238601745368a7905de05848e28a6481b35e9c041805d01b2002c110834701165a6c3fa918d01365bda06cc05d23860da41a3808301b22ee465f835f03920e441cb952881b30d1c92281c880bb017406bc0390339011e02382ee80bb5e9c02e80d70556034c177816104c22a3a06bc65105560d14135809b82c20bba034c75b0005017602e808300725e9c633405d80ba0d44118405da386020c54a926f116e1f6c03440478106011c02e808b86ee0da45b9405d8072048a023d3930aa205848e1979f01061b1c8d7834302ea05e40bd88df09e6150429881410136022c25480d9007e035c0238b9b00ba2d7a06cc75b25dd035e5338a7911a6211c2c1409ba35e0d0c0b091c3010600e404d8acb15ee2a7c36e93ad25c9026e01c80830136319c15580ad81a6067204dc039235e0d0c118819c81175e7c01f8531235e05ec108834302c2020c0458a6714f229a4462815f1192234c8f088bb0fe6211c58f87a5074a160c186819901ae12cc258829881175e7c01f8531235e05ec108817902ea0d0c0b091c30106011c5c1875b07d5011e063944b116a22ec8c6876d0f4a4ef45b2892b163e45cc2c18199061a114c06c84b103f2380a000c70b01361594000872b01164a8200ac4ab0cba0052000c09b029218fc8e1856500021adc360848d007e14c40b18cad18ce12ac023834f15ed00068e19361114647a40568c33000232b2056d3611156204c2b2863f297a0ee40ed84f08117026c2b291c301164d8445188ad232e1db40ab408b813615940a491c30e0e1adc33f86bf0d8212340a1803f0a620ad415980ad0a3205ac398808b11765d0464f41498c7e470c268816d1f8a0214ad7803f068615ac36087130aca228c45691970eda05240abd1e3284a2f920a4d1e31959026e8e1809b1146465c0a494d902da31c4ad7856b277e324a0a4c09b114647a48cb8707029247549c6970702c205ac0ab86cf00da050a0abc8a323d2465c01f815718ce50945e74157869a048c9724149a38631c46118219192600062b59725196e00041b18161007e0d34972409b89a20524576809b07a2055c5578c230f7e0d3c01f8bdd248a324c0b1c56b0001055e7e2803f0f7e2aba0a4c6cf007e1efc0a494d9155d052636786cb0e1605240ab8c5082931b3c01f86cb2836538204dc70709a22bb446f9503013657ac2ad814302c205ac0b6814902c601b428c8c2324360b5a0b1c03f02c6019c62841638e16055e26d92368293319c6498ce300da18e4a70803e82871154246412386ee0da4633411f8d824d8445787fb115a1db48f196f117c9045e8df92c3048610d2046c35d011a004414894e3023e0a44a71846e81bb0a44328822129360e92046c35d06e20dac1af8b4d0072047a008c01d00220a441b892ab117a1fec1aa83a480230074ac4845100221cac046834704e5023614886510e560074ac492ab117221640058b692ed65bfc5bd40118ca20d0c008808d003a56243978bab06ba2da2046c35f04b64aac45e87fb00220d7c1ac822318a500460088343003a0a4431b86510dfa12fc41992ab0dbe0dc418288b9116e4dd43dd88590fb61a04342823d2cc2496cba580dd119a02344bb948880230044203835900220d0c12d89572b1200fa008c21f04420874328835d0022045c92d887b232e47c400e41178e0612bc2598c2d02ae307207ac3430462033a069c2e301974cd408a40bf85fe116204ec4d30a72237c29d40918816045a030d1bf25860f44055883909e2249c1de4055a37e0f240a1404998ae0972021c4f3031a13c426a81a2807300e402486e90086) (ReplayFast.packedGroup 6 0x3c148800d0eb601a478d932d2566046a007c00f01ae024c01f400faf3e003a010c0090d8e009c01084d10dd2008cb52800b025a15a4241891b0712313c57688df179a18bc1dc840f24720c1c12240238012009c0108023008e19249a8835d009a012602482b6808f1344363804700ae013400284810f8e3c6c0b88523081e00b429240578dd21b1c01d81d906ba0c54af180a11d9600140ce81c90a6a00e45be8b9f0abe441c1b7956f0499011e02b856f00860c54026958b0a6a0a7402390a480af1ba4363803b00ae07640508531000a06740e4853500721b645be8b8b039a2e7a02bc4bd0e1a013400282910f8e083c08c9295005a55bc0bc805a809b067401c8b6c80931ba4363803b0e0600b439e84c08047009c00480210d8e00ec967812f0045008601086c700ba01340ec92cf06ba00141489727016a0c5c18a804900ae01842ab812109660aea030d2c7053a429202bc35d02e24a0c9b8829d2ade4292024c6c706ba5c9c12e807d18ae1b6a010d6a5001604b41af8c3d05625cec01040278012009c02b96a5025a246c01093d50091015e01d804d01960d1c1108ddb05c60aac5c9404d833a00e45ca4027863e1b1c268804d025a0d7c48d93d315da237c102853f0076009c0d8404d863e00ec097804d00720c7c01d82b7050a021a026c3e5054e02b2021c56f056d0046395979f00221cac8d6803b0eb60674996803903162e7c0eb8b6c8023002400592ff0ca200ec008804316ce2d94148804d084e5dac2af81aa809b4bfc3638b6103ca003424083d10119010e1a3836b01b900463288351009a08846f1836b029a1f943da85cf00860042026d2ff2b120272021c0fd24b1007614e8108801f46b402b40098012031c007801d2efa010c9bb883d00722bdc0ce8ce306a20a4407a4043818e002400e80390a6e324a00ec0c7001e002401c801d009a010c1ae9351190e04345ee4043807213ec02180cf153e1614361834500ed010e01c819d00c2010c62840618072067408682ad179d01360048039033a031c16a800e803b00e40ce84fb05aa076401c819d00260af4030804d003a148a030c1d900721c0c3348423009b2abc61180438556034a00ec3d1237e05cc0308151028900260048569007d002600480c7001e020400e40218d8e0d7c48d812d030e1b6c13f8042803b00740078b7d1236321435d80c117b50076299800f09f60fdc05d800b1706062c009801d06c61d0486785f3256621bc045401d801602ec00e901d230e42da00ec36f169d0026b52801d00424b9c38180090eb61b9c33186c5079213ec04840218a465a94030870300110076b5280c700422eb422d8ba70a6613ec00980cf0522013423f801c80435a943248441018e003c053845b0dae14cc3db87ed04a6226444883b910b2209ca3f83fb075600841ef88090ffe575a010c6bb00425964254930b14d5029eb52803f2d4a031c00780a7235a024c5b940a7ad4a29cc2c285330d761b5cb528649014e02c407b86ef1132226c998876d2d5a052c2c140b188ea250c49f85330dae192422084cb01621f1405f814716020dcc07d86f31bfa0c3418785cf2dca5a741ea81d528fe095c40880bd10964ffc2c140fb913a1fec9eb83a4818314cca07946f0a0502fe07d8b6d2dce2d62053c63d0996161429986bb2d4a192437f8b8b085211cc5d786630162219c5808b592dce029c5b640b18a661b5c416889907ae1402007c03b017e003c32496a501622e74537845b173e0a4436b85330f6e1fb42ef825311322e141dc885904e24c2a058d6a50181003e05f803b01620af400740f58f7621649ad860b2ed502c607a80bf007602c45ce8a6f16f200fc5cf82910f6e177c44c885911fd02c627d856906be1d6c01d9191001604b43178cc5020a4b2ca5184f10a3e50441dc8ccd05fa02c2082c03b198a31fc1af827f296e1b6c08381e9254e0bf40da9293192a333207ac0f5020a13ec01d9715007e2e7c18a83230a66004c8824105857a00ec05f800e81eb02fc01d9715174600ec6658c8115b60af40dd8cd309660a4400192b321b241a205fc0f5020a045401d8ad7033a0a4405f8bf8822b04143228483007d041601c80f50c8a00ec2418a6f173e54445aa40f5820a076401c803b12362d9a063c0f5018d041601d81d9189103d632284ad0e51031e395979f01ea00fc29986dd25fe04549f6811d0996031c125883f0209047629986dd022a4fb401d8b54822b1a1435d80cf16d20dac110873123665a7a063c4fb018e03d497f93d703e62d32082c8a106d62d3207ac6dd0dfa00ec15e80f5068a0aac1b5860d0e6222d48c69497019e2cfc26581be81eb1cac07a91ad099600e4628813b179d03d615e80c18076003a047c10529821112045c08f2ade0462041c039159501765b28039187d015e5b9803918cd012e66180391735011e0a38039045500ee08a804b2e0e192401d8057232210c43248047296e09fc36384d325a20f448ea83c72852221c1e681d302f60bb202bc2c50229012e0608039022a1924041803b00ba022c02581c10eb629cc973805701e9012e0458ce1116a46343698039022a011c1548161010600ec02e93bd0095022e01c8047010600ec02e8a7916e62e440458bb88183011c041805d0182319c57b8cad01160672060c03b007e011c041805d023a)))) (q (q (ReplayFast.packedGroup 6 0xd600e8013862a072429a8180800b001400a8013006a011c29980730c821a94353869706aa0164bd38bf90ac24af458884f3042e5ba202cc0470a6601cc3528be5156a2fe45f694e717ba00fc2b2811e806b1ba4353803506865ba402c91750e8a44dc19d93eb1f1a0654823955d1d89016635396e90dd21ce439d913506764fac7c58195208655747614035806a1a9434b80591e36411a02cc6e90e721cec821946102ea055201ac0450e72448a014c093200d004e00286e900260722002c6e9000a00a49ea808d209d00a60028047006a1cec974873b008e1ba434b814f018a04fca9d850f00fe00a40e5923f04ce00fa01ac005006a02349b54035800a00d402c831506b202345f1405980b21b9c03481ef04ee0ce2034c08d01a901660028058806b1ba4353869701f20314a9d8d4900fe01e4a26829b0069016604680c8800b1ba43528697000a053c02c84f2800b01a41ac83150e721d1400286e70dd203a406a856100fa07bc0f69747296e09da03ec359062a1ce4353944d02ea05b4191900680d31ce43a286e70dd21a9435396e906720cec6a481ef01aa106c9e9831480b3237cad94005800a1ce43a286e90d4e1a5c02c806901f203146a4807f00f20d04136811080d3016400287390e8a1b9c35380d523f20b84049836f21e1016600287390d4e0c541ac96e90149001604680050149011e37480590dd201f402386e900fa020435e808b0dce01a401c965f00cd01f6374801d0dd21a9cb74944d06b20d0c18a8317066205b40ba807d2a8e2f9c2b0900080fb1c542a5856115850166b7a801d811a007201dcc2300762a4402c8c2706aa255c610405998460c2402c80b5184614cc01d86d70d721bcc44992df077e2a4202ccc2300b2306c01d85611522220c1aa88af0ff62f0418496d480b33084af584370862188403e828d00b2305a03ec437086201f40438c1680b302bc02c4087843610dc218870d00fa021c2b280b11852004c8ae8533186502c631080af811a5bea03ec437087a0924068821b08621c3402c80c30ad63af202cc21b086e10c4386843d015e01f405a856500b20a3406180d11d7502be009821b086e10c438680af051a308c2998bc1005604d47c040af843610dc218870d086e10f412480d10186023476040ad86aa09ca053cad50ac2009a052c0910149028e2a780a2800b001413a40a1800a136a04ec005015d024e002965c81230014530408d800a1d72045c00517e1021e0028c348107001457a4081800a330203ec005188101ee0028bb680ef001460a4073800a3042035c00519ed01a60028cb880cf001465e4061800a303202ec0051955016e0028b4680af001467a4055800a2be2026c00518c1012e0028360809300145df4047800a2e62021c00514ed00ee0028c2480730014566402d800a2baa013c00515e1008e035974701c20d0421d843d057200ba010c0050eb10056002801500462a340168a890c66009c8e18a830042562c2008a7a805b001400a8023151a15942b08a7d2e0e2a0a00ac005151a010c547803b14f600b454080391506470c53f8219116a4b7c9ac80cf00ce299426c93d3025a14c41d9801514f9010e002803b14f62a34547806714ca1b3c0168a8100722a0c26c87070aca470c53e82a926f24f4c0b581e2807700b454080391506136401d88b525be010c5f68a7c8087001454693e3151500ee0168a8100722a0c5479301150e0c949df8a7e807300145468561151e010c4519359019e127c53d802d150200e453f803b14fa07845444043800a2a342b0919704dd00ee21687090d96191c120842b035900e60028a8d0ac2130c544402d951200145478a8d24de22d496f8039001615942b08a6514fa2a0c03394dd14f5008e0028a8d15022a240118a83005a2a2a01cc005151a01cc151402d8ac21ae429992ad2e69008e0118a88804f001453f8a8d004e22b43b6800b14ca426454180230ad613649bc962714f9009e1518005151a1b0484c9361150629f4b838023800a004c54694e72f4e2994360802323aa045ca6e816114f603c414088a323d20da49724023800a29fc5408a8d14fa06bc5454021800a294454680210eb2008c541800b0ac229940398353115e1fec2ae4023800a2a3431982092f4e29fa010ca89047e2942008c0050271003e3658054801b00143ac813680130a740c2400580125a94002800d01ae29ca004c005001a00240088aac80130014004800f001a15bc0ce803914e61b3c1af812d09a2148c576840f09cd00460078005001a067401c8a7306be00ec56a855f01b2004412f95e322ce458c3a093cb01d50046002800d00762b5425e80d90abe40ea002c009001e003401d80110072008456b8aaf09a20014021855f09664a9425e82b700f600b2010c6490012003c9a8932d06ba0122008c00d0016002400786c7000a010c2408a6b077212bc329801108b60f443c380ce802300340058009001e010c5358653095e00ec53786c7000a12041dc84d1254a29a425e855f22c600fc016878702f2044a004c00d00122b240088009001a020a008c00b14d9003ebcf800d001e00440108023007e0d140f9402380720df45324021801a46b454f80392f3e299a008c00d00762b5c01c979f14dd003e006979f14f200e457b400d80425e7c00480110042012c8d784d10d8e) (q (ReplayFast.packedGroup 6 0x191c2168241270211c41d98665126e1aac169401b803610b48df92c3042604a400f401b802e4cbc00c91bf2586084c1e886cb08820f24b1580250bf216bc0138571004245648a283e1029e0c0400d40278dce198c0074025a37e4b0c109801903960f440038421083e11ac0be8177030653340f58100803346fc0e392c304260f443238019076613c435584d700a21084031938108e203b404c804f0156484c1284019a37e071c9618213024a04ac0318070802f46fc961821307a2191c3658019004a0ac40e38857048217e405584150d1e107c00b809501520b740fb8097067d009600c870909a24b0c8df86cb026602ac12194048033134436591bf25860f44099821308422bb429f80ab025a013c37580b708c6023a003c061000e01340ce8959004d001e00c806106de00dc012808d000e0112012c03d006201ec019806105fe0064012838b00b65574046847d263e0104752403d806201ec046831508c100de018807b00c20bfc1b7801902ea0cbca224033806201ec00c816100ae00841bb802706a201140ba940a80630094367835905621344a08812d0216020200cc02500321ba4018807b0d9e0d64158806e806300c400c838b00c20af417f80330e820a74048920308fa4292019c01900c20bfc018838b00b60d8c012931f00ba009c0488351073e50d200cc05700c2505c03d801906a2009a018d3fb00f6009c1a8803100ae00640304031a7f601ec01286e900c20bfc045806106de0094ae2805d00b60a7404880c3213a3f944678e8e801b1cac006402580ce14740ce81c9026a02340f393d505a1001e8128343000e00940b880ef23f6017c965921e804b40940b880a1000e01cc1a18031004a024c87840258686001c018833900e608540e5802500862184b244031850659141944007800601fc72980db0062012c8128037226e056c6e491fb0ffa038c89980531d5e08bc3c1877f0f121e043c58825227600f423a80b9000e00cc0ff8f0f1eee03fcaf240079b9207ec10181f520ca44f484482e90b820fd4003845c807b102400180db006252841458289007a12e40ff815308a63e4a03fc04b204a056c3c7404b832243c2020c0c300b900de0ae9689033d00be0468002804b07f4022401d801600260468010800300941bb8009003a01cc017804104e6008403f8037009608ec09694e7204a00049ea403797da05b455781a7238200dc55e407f804a01cc07980148083134c004402f805e1a5c01283770012007403982730042012c00a8391008204b4812800107b900be0128009003a05b40178359002a0ddc1c38041007d00be35393b2804b002400e8073004a05b41cd4025ab5e0f0c8e094d7158200dc5594009801201cc03f85610112009402c87fb116a09bc0398021008a2a8c1ac808714f10026004802f00e615840448059109215fc12c8073005e009404d8084804b2104457802481370014045c08d24d902163fd8073010a00549e196d4810b00bc00a8073010a1f4a03ac07300e9021eb788014810b01cc0a3856100eb02149f7400989a21ba40178073011a01d404e926d0712000c00481470ac24fbc1859547002901d604686e9005e1c1403980110016138c0668a9d054e298a020c073133100be03f801d803a01cc00a8087005e0dbc03a8041080654f48089021209e5ce4276804b0e761b3cb64407582c6021c017801d00e6012c808402f810e0074045838d0136136437491c32cca0624ad7816700ea02cc01794870a5e104c02f81cf07e1026e0438015003a01cca308041026a3da40ba95ae811700541b78087003a5c94a3092b50081021e00a801d00e615ac045804b00221d04043836f28c23d9c09a8a95013e29b2045c0a30d9e022c07c801500e60dbc052813500da3d9c39c809a814b15ac00e80408147022c03987410e8a011404dc0a302ea570a045c6cf0ad6005400e870501361d1420e87410ad6022c7a2409b802a026c39c946281371b3c2b58705083a15ac00a801d06de3cd4045c13500832a540878040810f0dbc8044085a5765bc200ec07302de0074bd38a6b02de00dca6e8a68803b05b401186c100e60054b7887f70fea1f6c96f94490e2642bcb83801c80ff005403f8a6f15ae0bfc36080732daa1fdc3fa884525be587cac682810b9e4b0c28a407f802a01cc03f8a9706ca2b5c35c8307075a1fd41d1407f80e601e61ac808d008901ce039807f05621b3c03c8355010a5bd40468009034a005435c80c1046a0072042c07f00f20d54042800b014d0216010807f00f201cc1a1813d05621b3c096932b02161344040d01909e501fe03c807306a60d541a1803f14de158403f8a79079629ca03fc03f00fe293c0468b0e80ff09241b9950f10be11f412681f10e82039c00a407d8262459a03cc07306860212039d46506aa0d2404d406d89f604d449d40698f7e00fa020cacb17de01a461f808100820bda034c08100d232c42b0806d045a2cda036c08100f25bd401f835300e61fd4b788bee80d305b4034806d166e008e1c5802280db02041b98acb06aa4c3403987f480d301a4451919700d901e603688b500e602041aa8aca80e74b7c9438081246e00946598cb1265e33b405a406d998650945f74069810201b4034803e80db02041ac80ad159501a63df8aca80b34a1c96f8024808f11148ea816b00d9) (ReplayFast.packedGroup 4 0xc1406f8409288e132c10385051045005e003801700ea072200bc0070ac2003a009c00f0032001c0e480cd055e298a007c007033a005c0e48023001e043c61e400f8036072400b801f001e47546a4938d09a61c1c09a808d019a004c7bb86cf0e8a011a00dc0230392008401382010722006a011c00f29ba007a007c007004606740e4800f0aca043c01d400f804a007cbd38007097a005c0e4802b0046003c0ce86b90e2222b43b68031187a0fcc1bd807c806314cc09a955b0afa3e4c018870c804b008c00b81c9000e00840138033026a15940158f928047005c00f8025003e134c00b8005071205b4015808d004600d2019c19d02060722007c007215e001c007941a80631d041bd8f70803f005c657819d000e1ae40e4801905ea007a013c19d002e072461e837d197d00960b681a8803701b48124017833a072400b800700e61ae418395470035005e0e480170ad6129c00b808d2e09005e00b800700e6067407980e4802f0084003816d2382475425e819d28020c1c17d8315002e440c885857b0365006e00392370e26331431f801a803f001c91b8ced198a006e0078c7e803301cc00340178002001a007d2c3237e006c1e8800f015613c2007c01f002e006400d800f0c4205ca007c3d112f2003a00fc01b003246fc961821307a2))) (q (ReplayFast.packedGroup 3 0xa4400185f324ca004400281dd0686002487883a104d24edc3fb87f50fe63a947da87db25be465c0c7800f189a012403b850b00d50026004809300365e9c191819b000a005a004c0930026019400482550031002600f94dd0011007e049801300ca0c8caa48006802f005cb69803e803759c40498013000e01cc11c401988fe2d3c1858bdc802f11fc23240138d82065a007c3bf00d10016002809b005e001c048829100010016002809c800f004c00b89a1133a006400780070392033400d4017802e006403c4017819a00640078007002e24fc4a181c90037158402c87a30fea20a442483a3074a15fc2c08303060e) (q (ReplayFast.packedGroup 2 0xe40ea96b30b9e5cf4016400b800a00040064003852202340018001011a52b48c3800b00510006002800100e608c2004c00b00850016005801d000a003c039875b00120002007c0050eb60154007800980120112007c07300920d4402a400980260d0c0048291002200141bb836f00ee003c10688ae8027) (ReplayFast.packedGroup 1 0x7000a000400180150016020c0048307255622dc42287db06ee12d41ed86bd2aa6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36011 : (runProg 6 (evenMask 217) (s36011,get4 s36011 0) p36011).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h48 h64 h78 h86 h91 h96 h106 h110 h112 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u16 := (R u48 (R u32 (R u15 Z768 15) 32) 48)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36011 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R (R Z7440 u16 16) u110 110),(R u1 Z5 1)⟩,⟨(R u4 Z987 4),(R Z4634 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1828 4),(R Z5497 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2723 53),Z6719,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3829,Z7595,(R u68 Z172 68)⟩,⟨Z1181,(R (R Z5093 u86 86) u91 91),Z1181,Z1181⟩,⟨(R Z2003 u47 47),Z5686,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2916 57),(R Z6940 u16 16),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4196 u91 91),Z7721,(R u65 Z418 65)⟩,⟨Z1398,(R Z5204 u120 120),Z1398,Z1398⟩,⟨(R Z2210 u47 47),Z5982,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7122,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4366 u91 91),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1568,Z5361,Z1568,Z1568⟩,⟨(R (R u48 (R (R Z2478 u16 16) u47 47) 48) u64 64),(R Z6386 u110 110),(R (R u48 (R (R Z2478 u16 16) u47 47) 48) u64 64),(R (R u48 (R (R Z2478 u16 16) u47 47) 48) u64 64)⟩,⟨Z3373,Z7278,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3690,(R (R Z7458 u16 16) u47 47),(R u65 Z27 65)⟩,⟨(R u53 Z1032 53),Z4688,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1864 68),(R Z5528 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2744 117),(R Z6787 u16 16),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3868,Z7638,(R u65 Z214 65)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z5113 u86 86),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2026,Z5741,Z2026,Z2026⟩,⟨(R u121 Z2935 121),(R Z6989 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4248,(R Z7758 u64 64),(R u78 Z472 78)⟩,⟨Z1469,(R Z5231 u120 120),Z1469,Z1469⟩,⟨Z2234,(R Z6086 u110 110),Z2234,Z2234⟩,⟨(R Z3205 u110 110),(R Z7172 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z811,(R Z4407 u120 120),Z811,Z811⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5394 u124 124),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2601,Z6494,Z2601,Z2601⟩,⟨Z3427,(R (R Z7303 u16 16) u110 110),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z88,Z3741,(R (R Z7478 u16 16) u64 64),Z88⟩,⟨Z1099,(R Z4720 u120 120),Z1099,Z1099⟩,⟨Z1924,Z5557,Z1924,Z1924⟩,⟨(R u53 Z2762 53),(R Z6828 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u15 Z295 15),(R Z4122 u86 86),(R Z7663 u110 110),(R u15 Z295 15)⟩,⟨Z1299,(R Z5147 u86 86),Z1299,Z1299⟩,⟨(R Z2079 u120 120),(R Z5814 u124 124),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2953 57),(R Z7026 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z546,(R Z4298 u120 120),(R Z7807 u64 64),Z546⟩,⟨Z1499,Z5302,Z1499,Z1499⟩,⟨(R (R Z2293 u112 112) u124 124),Z6194,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3247,(R (R Z7199 u16 16) u47 47),Z3247,Z3247⟩⟩,⟨⟨Z888,(R Z4500 u120 120),Z888,Z888⟩,⟨(R Z1736 u42 42),(R Z5419 u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2649,Z6570,Z2649,Z2649⟩,⟨Z3538,(R Z7389 u47 47),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3784,(R Z7530 u64 64),(R u4 Z156 4)⟩,⟨Z1157,(R Z5071 u86 86),Z1157,Z1157⟩,⟨Z1962,(R Z5582 u120 120),Z1962,Z1962⟩,⟨(R u53 Z2822 53),Z6895,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4166 u86 86),(R Z7694 u47 47),(R u68 Z361 68)⟩,⟨Z1336,(R (R Z5180 u86 86) u124 124),Z1336,Z1336⟩,⟨(R u121 Z2128 121),(R Z5860 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3013 57),(R Z7073 u16 16),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z599,(R Z4328 u91 91),(R Z7836 u64 64),Z599⟩,⟨(R (R Z1548 u86 86) u96 96),Z5328,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u48 Z2351 48),(R Z6316 u16 16),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3321,(R Z7244 u110 110),Z3321,Z3321⟩⟩,⟨⟨Z941,Z4546,Z941,Z941⟩,⟨Z1789,(R Z5458 u91 91),Z1789,Z1789⟩,⟨Z2678,Z6647,Z2678,Z2678⟩,⟨Z3579,(R Z7423 u16 16),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,(R Z7444 u16 16),(R u1 Z12 1)⟩,⟨(R u68 Z1002 68),Z4644,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1836 4),(R Z5502 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2728 53),(R Z6745 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3835,(R Z7604 u64 64),(R u1 Z176 1)⟩,⟨(R u32 Z1187 32),(R (R (R Z5098 u86 86) u91 91) u120 120),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2008,Z5697,Z2008,Z2008⟩,⟨(R u57 Z2920 57),(R (R Z6945 u16 16) u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4212,(R Z7728 u110 110),(R u65 Z427 65)⟩,⟨(R u32 Z1406 32),(R Z5213 u91 91),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2217,Z6002,Z2217,Z2217⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7135,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4380,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u15 Z1573 15),Z5368,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6406,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3380,(R Z7282 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,(R Z7462 u16 16),(R u65 Z31 65)⟩,⟨(R u117 Z1064 117),(R Z4696 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1885 53),Z5533,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2749 117),Z6794,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z228,Z3876,(R Z7642 u64 64),Z228⟩,⟨(R u57 Z1239 57),(R Z5130 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2030,(R (R Z5747 u120 120) u124 124),Z2030,Z2030⟩,⟨(R u121 Z2939 121),Z6999,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4256 u91 91),(R (R Z7765 u64 64) u110 110),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1473,Z5247,Z1473,Z1473⟩,⟨Z2238,Z6106,Z2238,Z2238⟩,⟨(R Z3209 u110 110),Z7186,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u65 Z843 65),Z4414,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R Z5405 u124 124),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2609,(R Z6518 u110 110),Z2609,Z2609⟩,⟨Z3491,Z7334,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3759,(R (R (R Z7483 u16 16) u47 47) u110 110),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1129,(R Z4728 u124 124),Z1129,Z1129⟩,⟨Z1929,(R Z5563 u124 124),Z1929,Z1929⟩,⟨(R u117 Z2787 117),(R Z6838 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4127 u86 86),(R Z7674 u110 110),(R Z328 u79 79)⟩,⟨Z1305,(R (R Z5161 u86 86) u120 120),Z1305,Z1305⟩,⟨Z2083,Z5826,Z2083,Z2083⟩,⟨(R u121 Z2979 121),(R Z7032 u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4303 u124 124),(R Z7819 u110 110),(R u4 Z560 4)⟩,⟨(R u32 Z1504 32),(R Z5309 u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2319 u47 47),(R Z6230 u64 64),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3258,Z7220,Z3258,Z3258⟩⟩,⟨⟨Z905,Z4508,Z905,Z905⟩,⟨Z1744,(R Z5425 u91 91),Z1744,Z1744⟩,⟨Z2662,(R Z6600 u64 64),Z2662,Z2662⟩,⟨Z3543,(R Z7399 u16 16),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3791,(R Z7556 u64 64),(R u68 Z160 68)⟩,⟨Z1163,(R Z5076 u86 86),Z1163,Z1163⟩,⟨(R Z1971 u110 110),Z5654,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2846 117),Z6910,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4175 u86 86) u120 120),Z7698,(R u68 Z371 68)⟩,⟨Z1340,(R (R Z5184 u86 86) u124 124),Z1340,Z1340⟩,⟨(R u106 Z2177 106),(R Z5865 u120 120),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z3037 121),(R (R Z7078 u16 16) u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4340 u91 91),(R Z7840 u47 47),(R u78 Z633 78)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5334,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2438,(R Z6330 u16 16),Z2438,Z2438⟩,⟨Z3333,(R Z7254 u47 47),Z3333,Z3333⟩⟩,⟨⟨Z966,Z4592,Z966,Z966⟩,⟨Z1803,(R Z5475 u91 91),Z1803,Z1803⟩,⟨Z2683,Z6666,Z2683,Z2683⟩,⟨Z3593,(R Z7428 u16 16),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3671,(R (R Z7450 u16 16) u47 47),(R u1 Z16 1)⟩,⟨(R u68 Z1010 68),Z4676,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1851 68),(R (R Z5506 u91 91) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2736 53),Z6758,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3858,Z7621,(R u1 Z186 1)⟩,⟨(R u32 Z1197 32),(R Z5103 u86 86),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2012,(R Z5704 u120 120),Z2012,Z2012⟩,⟨(R u57 Z2927 57),Z6976,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z436,Z4232,(R Z7732 u64 64),Z436⟩,⟨Z1418,(R (R Z5219 u91 91) u124 124),Z1418,Z1418⟩,⟨Z2222,Z6022,Z2222,Z2222⟩,⟨(R Z3179 u64 64),Z7146,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u15 Z717 15),Z4392,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z5372,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2560,Z6426,Z2560,Z2560⟩,⟨Z3412,(R Z7288 u110 110),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3726,(R Z7468 u16 16),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1070 u86 86),Z4706,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u117 Z1905 117),(R Z5538 u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2754 53),(R Z6803 u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z253 u14 14),Z3880,(R Z7649 u47 47),(R Z253 u14 14)⟩,⟨(R u121 Z1268 121),(R Z5136 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u48 Z2041 48),(R Z5793 u124 124),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u121 Z2943 121),Z7010,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z500 15),Z4268,(R Z7783 u110 110),(R u15 Z500 15)⟩,⟨Z1479,Z5263,Z1479,Z1479⟩,⟨Z2242,Z6130,Z2242,Z2242⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7190 u16 16),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z854 65),Z4472,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1692 65),(R Z5409 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,Z6534,Z2623,Z2623⟩,⟨Z3500,(R Z7350 u47 47),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3763,(R (R Z7488 u16 16) u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1137,(R (R Z5058 u86 86) u91 91),Z1137,Z1137⟩,⟨Z1937,(R Z5574 u124 124),Z1937,Z1937⟩,⟨(R u53 Z2808 53),Z6854,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4136 u86 86),(R Z7681 u64 64),(R Z333 u79 79)⟩,⟨Z1314,(R Z5166 u86 86),Z1314,Z1314⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5832 u120 120) u124 124),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2999,(R Z7038 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z577 68),Z4310,(R Z7826 u64 64),(R u68 Z577 68)⟩,⟨(R u32 Z1511 32),(R Z5316 u91 91),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2334,Z6254,Z2334,Z2334⟩,⟨Z3263,Z7227,Z3263,Z3263⟩⟩,⟨⟨(R Z915 u86 86),Z4520,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u106 Z1755 106),(R Z5429 u91 91),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2667,(R Z6618 u47 47),Z2667,Z2667⟩,⟨Z3566,(R Z7405 u16 16),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3803,(R Z7566 u64 64),(R u68 Z164 68)⟩,⟨Z1167,(R Z5082 u86 86),Z1167,Z1167⟩,⟨(R Z1975 u110 110),(R Z5660 u124 124),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2869,(R Z6917 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4180 u86 86) u124 124),(R Z7704 u64 64),(R u68 Z378 68)⟩,⟨Z1358,(R (R Z5188 u86 86) u120 120),Z1358,Z1358⟩,⟨(R (R u106 Z2184 106) u110 110),(R (R Z5869 u120 120) u124 124),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R Z3074 u64 64),Z7089,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4352 u91 91),(R Z7844 u110 110),(R u78 Z679 78)⟩,⟨(R u32 Z1560 32),Z5338,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2448 u112 112),(R (R Z6346 u16 16) u64 64),(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3341,(R Z7261 u110 110),Z3341,Z3341⟩⟩,⟨⟨Z970,(R Z4608 u120 120),Z970,Z970⟩,⟨Z1814,(R Z5479 u91 91),Z1814,Z1814⟩,⟨(R (R Z2713 u120 120) u124 124),Z6682,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3613,(R Z7432 u16 16),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,(R Z7454 u16 16),(R u65 Z22 65)⟩,⟨(R u68 Z1016 68),(R Z4682 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1859 68),Z5523,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2740 117),(R Z6782 u16 16),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3862,(R (R Z7629 u64 64) u110 110),(R u65 Z207 65)⟩,⟨Z1205,(R Z5109 u86 86),Z1205,Z1205⟩,⟨Z2021,Z5726,Z2021,Z2021⟩,⟨(R u121 Z2931 121),(R Z6981 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4240 u120 120),(R Z7747 u64 64),(R Z464 u42 42)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5226,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2226,Z6066,Z2226,Z2226⟩,⟨Z3183,(R Z7166 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R (R (R u15 Z729 15) u16 16) u47 47),Z4403,(R (R (R u15 Z729 15) u16 16) u47 47),(R (R (R u15 Z729 15) u16 16) u47 47)⟩,⟨(R u32 Z1608 32),Z5388,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2585,Z6470,Z2585,Z2585⟩,⟨Z3418,(R Z7292 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3735,(R (R Z7473 u16 16) u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1090,(R (R Z4712 u120 120) u124 124),Z1090,Z1090⟩,⟨(R u117 Z1913 117),Z5553,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2758 53),Z6823,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z277 u86 86),Z3884,(R Z7656 u110 110),(R Z277 u86 86)⟩,⟨(R u121 Z1280 121),(R Z5143 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2053,Z5809,Z2053,Z2053⟩,⟨(R u57 Z2947 57),(R Z7021 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4284,(R (R Z7793 u64 64) u110 110),(R (R Z540 u79 79) u91 91)⟩,⟨Z1495,Z5286,Z1495,Z1495⟩,⟨(R u48 Z2261 48),(R Z6154 u110 110),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3243,(R Z7195 u16 16),Z3243,Z3243⟩⟩,⟨⟨Z873,Z4490,Z873,Z873⟩,⟨Z1712,(R Z5414 u120 120),Z1712,Z1712⟩,⟨Z2644,(R Z6554 u110 110),Z2644,Z2644⟩,⟨Z3530,Z7364,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3778,Z7516,(R u4 Z151 4)⟩,⟨Z1151,(R Z5064 u86 86),Z1151,Z1151⟩,⟨Z1950,(R Z5578 u124 124),Z1950,Z1950⟩,⟨(R u53 Z2818 53),(R Z6873 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4148 u86 86),(R Z7687 u64 64),(R u4 Z341 4)⟩,⟨Z1326,(R Z5170 u86 86),Z1326,Z1326⟩,⟨(R u121 Z2121 121),Z5855,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3003 57),(R Z7068 u16 16),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4316 u91 91),(R (R Z7831 u47 47) u64 64),(R u68 Z587 68)⟩,⟨(R u78 Z1532 78),(R (R Z5323 u91 91) u120 120),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2345 u110 110),(R Z6302 u16 16),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7236,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z930,Z4536,Z930,Z930⟩,⟨Z1779,(R Z5449 u91 91),Z1779,Z1779⟩,⟨Z2671,Z6634,Z2671,Z2671⟩,⟨Z3574,(R Z7412 u16 16),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3823,Z7579,(R u68 Z168 68)⟩,⟨Z1177,(R Z5087 u86 86),Z1177,Z1177⟩,⟨(R Z1998 u47 47),(R Z5677 u124 124),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R Z2883 u64 64),(R Z6934 u16 16),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4188 u86 86),(R Z7714 u110 110),(R u1 Z389 1)⟩,⟨Z1366,(R Z5192 u86 86),Z1366,Z1366⟩,⟨(R (R u106 Z2188 106) u110 110),Z5958,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R Z3078 u64 64),Z7113,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4359 u91 91) u124 124),(R (R (R Z7850 u47 47) u64 64) u110 110),(R u78 Z684 78)⟩,⟨Z1564,Z5355,Z1564,Z1564⟩,⟨(R (R Z2452 u79 79) u112 112),Z6370,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3355,Z7266,Z3355,Z3355⟩⟩,⟨⟨(R u4 Z980 4),Z4626,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1818,(R (R Z5485 u91 91) u124 124),Z1818,Z1818⟩,⟨(R (R Z2717 u120 120) u124 124),(R (R Z6708 u47 47) u64 64),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3617,(R Z7436 u16 16),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3637,(R (R Z7441 u16 16) u47 47),(R u1 Z7 1)⟩,⟨(R u4 Z989 4),(R Z4636 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1831 4),(R Z5498 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2724 53),(R Z6733 u16 16),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3830,(R Z7596 u64 64),(R u68 Z173 68)⟩,⟨Z1182,(R (R Z5094 u86 86) u91 91),Z1182,Z1182⟩,⟨Z2004,Z5693,Z2004,Z2004⟩,⟨(R u57 Z2917 57),(R (R Z6942 u16 16) u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4198,(R Z7722 u64 64),(R u65 Z421 65)⟩,⟨(R u32 Z1399 32),(R Z5205 u124 124),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2212 u47 47),Z5990,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7126,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4368 u91 91),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u15 Z1569 15),Z5362,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R (R u48 (R (R Z2479 u16 16) u47 47) 48) u64 64),Z6394,(R (R u48 (R (R Z2479 u16 16) u47 47) 48) u64 64),(R (R u48 (R (R Z2479 u16 16) u47 47) 48) u64 64)⟩,⟨Z3375,(R Z7279 u110 110),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,(R Z7459 u16 16),(R u65 Z28 65)⟩,⟨(R u53 Z1038 53),Z4690,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1871,(R Z5529 u124 124),Z1871,Z1871⟩,⟨(R u117 Z2745 117),(R (R Z6789 u16 16) u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3873,(R Z7639 u110 110),(R u65 Z218 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5114 u86 86),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2027,(R Z5743 u120 120),Z2027,Z2027⟩,⟨(R u121 Z2936 121),Z6990,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4250,(R Z7760 u47 47),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1470,(R Z5232 u124 124),Z1470,Z1470⟩,⟨Z2235,Z6094,Z2235,Z2235⟩,⟨Z3206,(R Z7173 u16 16),Z3206,Z3206⟩⟩,⟨⟨(R u1 Z814 1),(R Z4408 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),Z5396,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2602,Z6498,Z2602,Z2602⟩,⟨Z3462,(R (R Z7304 u16 16) u47 47),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3745,(R (R Z7480 u16 16) u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1100,(R Z4722 u124 124),Z1100,Z1100⟩,⟨Z1925,Z5560,Z1925,Z1925⟩,⟨(R u53 Z2763 53),Z6833,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4124 u86 86),(R Z7666 u64 64),(R u15 Z301 15)⟩,⟨Z1300,(R Z5157 u86 86),Z1300,Z1300⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5815 u124 124),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u57 Z2955 57),(R Z7028 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4299 u120 120),(R (R Z7814 u64 64) u110 110),(R u4 Z548 4)⟩,⟨Z1500,(R Z5303 u120 120),Z1500,Z1500⟩,⟨Z2295,Z6202,Z2295,Z2295⟩,⟨Z3254,(R Z7200 u16 16),Z3254,Z3254⟩⟩,⟨⟨Z889,(R Z4502 u124 124),Z889,Z889⟩,⟨(R Z1738 u42 42),(R Z5420 u91 91),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2659,Z6578,Z2659,Z2659⟩,⟨Z3539,(R Z7391 u64 64),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3786,Z7537,(R u4 Z157 4)⟩,⟨Z1158,(R Z5072 u86 86),Z1158,Z1158⟩,⟨Z1963,(R Z5583 u120 120),Z1963,Z1963⟩,⟨(R u117 Z2843 117),(R Z6900 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4168 u86 86),Z7695,(R u68 Z365 68)⟩,⟨Z1337,(R Z5181 u86 86),Z1337,Z1337⟩,⟨(R u106 Z2164 106),(R Z5861 u124 124),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3014 57),(R Z7074 u16 16),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4334 u91 91),(R (R Z7837 u47 47) u110 110),(R u15 Z615 15)⟩,⟨Z1553,Z5329,Z1553,Z1553⟩,⟨Z2356,(R Z6318 u16 16),Z2356,Z2356⟩,⟨Z3323,Z7246,Z3323,Z3323⟩⟩,⟨⟨Z942,Z4548,Z942,Z942⟩,⟨Z1790,(R (R Z5460 u91 91) u120 120),Z1790,Z1790⟩,⟨Z2679,(R Z6650 u64 64),Z2679,Z2679⟩,⟨Z3586,(R Z7424 u16 16),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3645,(R Z7447 u16 16),(R u1 Z13 1)⟩,⟨(R u68 Z1004 68),Z4646,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1837 4),(R (R (R Z5503 u91 91) u120 120) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2729 53),(R Z6747 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3837,(R Z7617 u64 64),(R u1 Z180 1)⟩,⟨(R u32 Z1191 32),(R (R (R Z5099 u86 86) u91 91) u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2009,(R Z5698 u120 120),Z2009,Z2009⟩,⟨(R u57 Z2921 57),(R Z6958 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4220,(R (R Z7729 u64 64) u110 110),(R u65 Z428 65)⟩,⟨(R u32 Z1407 32),(R Z5216 u91 91),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2219,Z6006,Z2219,Z2219⟩,⟨Z3158,(R Z7136 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4386,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1594,(R Z5369 u120 120),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6410,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3382,(R Z7284 u47 47),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R (R Z7464 u16 16) u110 110),(R u65 Z32 65)⟩,⟨(R u117 Z1065 117),(R Z4698 u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1891 53),Z5534,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2751 117),Z6798,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3877,Z7643,(R Z249 u14 14)⟩,⟨(R u57 Z1242 57),(R Z5132 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u48 Z2032 48),(R Z5748 u120 120),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u121 Z2940 121),(R Z7000 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4259,(R (R Z7767 u47 47) u64 64),(R u106 Z482 106)⟩,⟨Z1474,Z5249,Z1474,Z1474⟩,⟨Z2239,(R Z6110 u16 16),Z2239,Z2239⟩,⟨Z3211,(R Z7187 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z845 65),Z4416,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),Z5406,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2610,Z6526,Z2610,Z2610⟩,⟨Z3493,Z7337,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3760,(R (R Z7484 u16 16) u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1130,Z4730,Z1130,Z1130⟩,⟨Z1931,Z5564,Z1931,Z1931⟩,⟨(R (R Z2805 u86 86) u120 120),Z6842,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4128 u86 86),Z7676,(R Z329 u79 79)⟩,⟨Z1310,(R (R Z5162 u86 86) u124 124),Z1310,Z1310⟩,⟨(R u57 Z2095 57),Z5827,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7033 u64 64) u110 110),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4304 u124 124),(R Z7820 u47 47),(R u4 Z561 4)⟩,⟨Z1505,Z5312,Z1505,Z1505⟩,⟨Z2320,(R Z6232 u64 64),Z2320,Z2320⟩,⟨Z3259,Z7221,Z3259,Z3259⟩⟩,⟨⟨(R Z911 u86 86),Z4510,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u106 Z1746 106),(R Z5426 u91 91),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2663,Z6602,Z2663,Z2663⟩,⟨Z3550,(R Z7400 u16 16),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3792,(R (R Z7561 u47 47) u110 110),(R u68 Z161 68)⟩,⟨Z1164,(R Z5077 u86 86),Z1164,Z1164⟩,⟨(R Z1972 u110 110),Z5655,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2847 117),Z6911,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4176 u86 86) u120 120),Z7699,(R u68 Z372 68)⟩,⟨Z1346,(R Z5185 u86 86),Z1346,Z1346⟩,⟨(R u106 Z2178 106),(R Z5866 u124 124),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z3039 121),(R (R Z7079 u16 16) u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4346 u91 91),(R (R Z7841 u47 47) u64 64),(R u78 Z634 78)⟩,⟨(R u32 Z1557 32),Z5335,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2439,(R (R Z6334 u16 16) u110 110),Z2439,Z2439⟩,⟨Z3335,Z7255,Z3335,Z3335⟩⟩,⟨⟨(R Z967 u91 91),Z4598,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1805,(R Z5476 u91 91),Z1805,Z1805⟩,⟨Z2684,(R Z6669 u64 64),Z2684,Z2684⟩,⟨Z3594,(R Z7429 u16 16),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3675,(R Z7451 u16 16),(R u1 Z18 1)⟩,⟨(R u68 Z1012 68),(R Z4678 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1853 68),(R (R Z5507 u91 91) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2737 117),Z6762,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z192 1),Z3859,(R Z7622 u64 64),(R u1 Z192 1)⟩,⟨Z1198,(R Z5104 u86 86),Z1198,Z1198⟩,⟨Z2013,(R Z5706 u124 124),Z2013,Z2013⟩,⟨(R u57 Z2928 57),Z6977,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z440,Z4234,Z7735,Z440⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5221 u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2223,(R Z6026 u64 64),Z2223,Z2223⟩,⟨(R Z3180 u64 64),(R Z7159 u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z719 15),Z4398,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5382,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2576,Z6450,Z2576,Z2576⟩,⟨Z3413,(R (R Z7289 u64 64) u110 110),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3727,(R (R Z7470 u16 16) u110 110),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1082,Z4708,Z1082,Z1082⟩,⟨(R u117 Z1907 117),(R Z5539 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2755 53),Z6806,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3881,Z7650,(R Z254 u14 14)⟩,⟨(R u121 Z1270 121),(R Z5137 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u48 Z2044 48),(R Z5804 u124 124),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 Z2944 121),(R Z7015 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z506 15),Z4270,(R Z7786 u64 64),(R u15 Z506 15)⟩,⟨Z1484,(R Z5264 u120 120),Z1484,Z1484⟩,⟨(R u48 Z2248 48),Z6138,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7191 u16 16),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z859,Z4480,Z859,Z859⟩,⟨(R u65 Z1698 65),Z5411,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,Z6538,Z2634,Z2634⟩,⟨Z3505,Z7351,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3764,Z7506,(R u4 Z145 4)⟩,⟨Z1141,(R Z5059 u86 86),Z1141,Z1141⟩,⟨Z1939,Z5575,Z1939,Z1939⟩,⟨(R u53 Z2809 53),(R Z6855 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z334,(R Z4142 u86 86),(R (R Z7682 u47 47) u110 110),Z334⟩,⟨Z1316,(R Z5167 u86 86),Z1316,Z1316⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5834 u120 120),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z3000 57),Z7041,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4311,(R (R Z7827 u47 47) u110 110),(R u68 Z580 68)⟩,⟨(R u32 Z1513 32),(R Z5318 u91 91),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2336,Z6266,Z2336,Z2336⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),Z7229,(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R Z916 u86 86),Z4522,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1761,(R Z5430 u91 91),Z1761,Z1761⟩,⟨Z2668,Z6622,Z2668,Z2668⟩,⟨Z3568,(R Z7409 u16 16),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3806,Z7567,(R u68 Z165 68)⟩,⟨Z1169,(R (R Z5084 u86 86) u120 120),Z1169,Z1169⟩,⟨(R Z1976 u110 110),Z5661,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2878,Z6920,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z379 68),(R Z4182 u86 86),Z7710,(R u68 Z379 68)⟩,⟨Z1363,(R (R Z5189 u86 86) u120 120),Z1363,Z1363⟩,⟨(R (R u106 Z2185 106) u110 110),(R (R Z5870 u120 120) u124 124),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R Z3075 u64 64),(R Z7106 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4354 u91 91) u120 120),(R (R Z7845 u64 64) u110 110),(R u78 Z680 78)⟩,⟨(R u32 (R u15 Z1561 15) 32),Z5339,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R (R Z2449 u79 79) u112 112),(R (R Z6348 u16 16) u64 64),(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3351,(R Z7262 u47 47),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z973 4),(R Z4612 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1815,(R Z5482 u91 91),Z1815,Z1815⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z6686 u64 64),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3614,(R (R Z7433 u16 16) u64 64),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,(R Z7455 u16 16),(R u65 Z24 65)⟩,⟨Z1018,(R Z4683 u124 124),Z1018,Z1018⟩,⟨(R u68 Z1860 68),Z5524,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2741 117),(R Z6783 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3863,(R Z7632 u64 64),(R u65 Z208 65)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5110 u86 86),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2023,(R Z5728 u120 120),Z2023,Z2023⟩,⟨(R u121 Z2932 121),Z6983,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4242 u124 124),(R Z7753 u64 64),(R (R Z465 u14 14) u42 42)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5227,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2230,Z6074,Z2230,Z2230⟩,⟨Z3195,(R (R Z7169 u64 64) u110 110),Z3195,Z3195⟩⟩,⟨⟨(R (R (R u15 Z730 15) u16 16) u47 47),Z4404,(R (R (R u15 Z730 15) u16 16) u47 47),(R (R (R u15 Z730 15) u16 16) u47 47)⟩,⟨(R u32 Z1611 32),Z5389,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2598,(R Z6478 u110 110),Z2598,Z2598⟩,⟨Z3420,(R Z7296 u16 16),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3737,(R (R Z7475 u16 16) u110 110),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1093,(R Z4714 u120 120),Z1093,Z1093⟩,⟨(R u117 Z1914 117),Z5554,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2759 53),Z6824,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z281,Z3885,Z7658,Z281⟩,⟨(R Z1282 u91 91),(R (R Z5144 u86 86) u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2060,(R (R Z5811 u120 120) u124 124),Z2060,Z2060⟩,⟨(R u57 Z2948 57),(R Z7023 u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4290,(R (R Z7795 u47 47) u64 64),(R Z543 u91 91)⟩,⟨Z1496,(R Z5288 u120 120),Z1496,Z1496⟩,⟨(R Z2266 u42 42),Z6162,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3244,(R Z7196 u16 16),Z3244,Z3244⟩⟩,⟨⟨Z882,Z4492,Z882,Z882⟩,⟨Z1715,(R Z5415 u124 124),Z1715,Z1715⟩,⟨Z2645,(R Z6558 u47 47),Z2645,Z2645⟩,⟨Z3531,Z7368,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3780,(R Z7519 u47 47),(R u4 Z152 4)⟩,⟨Z1153,(R Z5065 u86 86),Z1153,Z1153⟩,⟨Z1951,Z5579,Z1951,Z1951⟩,⟨(R u53 Z2819 53),(R (R Z6880 u64 64) u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4158 u86 86),Z7688,(R u4 Z346 4)⟩,⟨Z1328,(R Z5171 u86 86),Z1328,Z1328⟩,⟨(R u121 Z2123 121),Z5856,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3010 57),(R Z7070 u16 16),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4322 u91 91),(R Z7832 u64 64),(R u68 Z589 68)⟩,⟨Z1533,(R (R Z5324 u91 91) u124 124),Z1533,Z1533⟩,⟨(R Z2346 u110 110),(R Z6306 u16 16),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R Z7237 u64 64),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z935,(R Z4540 u120 120),Z935,Z935⟩,⟨Z1782,(R (R Z5450 u91 91) u120 120),Z1782,Z1782⟩,⟨Z2672,(R Z6638 u110 110),Z2672,Z2672⟩,⟨Z3575,(R Z7414 u16 16),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3826,Z7582,(R u68 Z169 68)⟩,⟨Z1178,(R (R Z5088 u86 86) u91 91),Z1178,Z1178⟩,⟨(R Z1999 u47 47),Z5678,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R Z2884 u64 64),(R Z6935 u16 16),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4190,(R Z7715 u47 47),(R u1 Z392 1)⟩,⟨Z1367,(R Z5193 u91 91),Z1367,Z1367⟩,⟨Z2189,Z5966,Z2189,Z2189⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7114 u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4360 u91 91) u124 124),(R (R Z7851 u64 64) u110 110),(R u78 Z686 78)⟩,⟨(R u15 Z1565 15),Z5357,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u48 Z2465 48),Z6374,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3357,Z7272,Z3357,Z3357⟩⟩,⟨⟨(R u4 Z982 4),Z4628,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1822 4),(R Z5494 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z6710 u64 64),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3619,(R Z7437 u16 16),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3641,(R Z7442 u16 16),(R u1 Z8 1)⟩,⟨(R u4 Z990 4),(R Z4638 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1833 4),(R (R Z5499 u91 91) u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2725 53),Z6736,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3832,Z7599,(R u68 Z174 68)⟩,⟨(R u32 Z1184 32),(R (R Z5096 u86 86) u91 91),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2005,(R Z5694 u120 120),Z2005,Z2005⟩,⟨(R u57 Z2918 57),(R (R Z6943 u16 16) u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4200,(R Z7726 u64 64),(R u65 Z422 65)⟩,⟨(R u32 Z1400 32),Z5207,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2215 u47 47),Z5994,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7127 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4374,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u15 Z1570 15),Z5365,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6398 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3376,(R Z7280 u47 47),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,(R (R Z7460 u16 16) u64 64),(R u65 Z29 65)⟩,⟨(R u53 Z1041 53),Z4692,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1874 53),Z5530,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2747 117),(R Z6791 u16 16),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3874,(R Z7640 u47 47),(R u65 Z219 65)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z5127 u86 86),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2028,(R Z5744 u124 124),Z2028,Z2028⟩,⟨(R u121 Z2937 121),(R Z6991 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4252,(R Z7762 u64 64),(R u106 Z476 106)⟩,⟨Z1471,Z5233,Z1471,Z1471⟩,⟨Z2236,(R Z6098 u64 64),Z2236,Z2236⟩,⟨(R Z3207 u110 110),Z7176,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4410 u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),Z5403,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2607,Z6502,Z2607,Z2607⟩,⟨Z3465,(R (R Z7306 u16 16) u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3756,(R Z7481 u16 16),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1101,(R Z4724 u124 124),Z1101,Z1101⟩,⟨Z1926,Z5561,Z1926,Z1926⟩,⟨(R u117 Z2784 117),(R Z6836 u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z304,(R Z4125 u86 86),(R Z7672 u64 64),Z304⟩,⟨Z1302,(R Z5159 u86 86),Z1302,Z1302⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5824 u120 120),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u121 Z2977 121),(R Z7030 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4300 u120 120),(R (R Z7816 u47 47) u64 64),(R u4 Z554 4)⟩,⟨(R u32 Z1501 32),(R (R Z5307 u120 120) u124 124),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2316 u47 47),Z6206,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3256,(R (R Z7201 u16 16) u64 64),Z3256,Z3256⟩⟩,⟨⟨Z890,(R Z4504 u124 124),Z890,Z890⟩,⟨(R u106 Z1740 106),(R Z5422 u91 91),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2660,Z6594,Z2660,Z2660⟩,⟨Z3540,(R (R Z7394 u64 64) u110 110),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3787,(R Z7538 u64 64),(R u4 Z158 4)⟩,⟨Z1160,(R (R Z5073 u86 86) u91 91),Z1160,Z1160⟩,⟨Z1966,(R Z5584 u124 124),Z1966,Z1966⟩,⟨(R u117 Z2844 117),(R Z6902 u16 16),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4172 u86 86),(R Z7696 u64 64),(R u68 Z366 68)⟩,⟨Z1338,(R Z5182 u86 86),Z1338,Z1338⟩,⟨(R u106 Z2166 106),(R (R Z5863 u120 120) u124 124),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z3015 57),(R Z7075 u16 16),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4336 u91 91),(R Z7838 u110 110),(R u78 Z631 78)⟩,⟨(R u32 Z1554 32),Z5331,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u48 Z2362 48),(R Z6322 u16 16),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3327,(R Z7247 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z956,Z4552,Z956,Z956⟩,⟨Z1799,(R (R Z5461 u91 91) u124 124),Z1799,Z1799⟩,⟨Z2680,Z6654,Z2680,Z2680⟩,⟨Z3589,(R Z7425 u16 16),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3647,(R Z7448 u16 16),(R u1 Z14 1)⟩,⟨(R u68 Z1006 68),Z4648,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1838 4),(R (R Z5504 u91 91) u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2732 53),(R Z6749 u16 16),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3841,(R Z7619 u110 110),(R u1 Z181 1)⟩,⟨(R u32 Z1193 32),(R (R Z5100 u86 86) u91 91),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2010,(R Z5699 u124 124),Z2010,Z2010⟩,⟨(R u57 Z2922 57),(R Z6970 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4224,(R Z7730 u47 47),(R u65 Z430 65)⟩,⟨(R u32 Z1412 32),(R Z5217 u91 91),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2220,(R Z6014 u110 110),Z2220,Z2220⟩,⟨Z3175,Z7143,Z3175,Z3175⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4388,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z5370 u124 124),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6414,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3384,(R Z7286 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3721,(R Z7466 u16 16),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),(R Z4700 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1900 117),Z5536,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2752 117),Z6800,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3878,Z7646,(R Z250 u14 14)⟩,⟨(R u57 Z1245 57),(R (R Z5134 u86 86) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2033,(R Z5751 u124 124),Z2033,Z2033⟩,⟨(R u121 Z2941 121),Z7003,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4260,(R Z7768 u64 64),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1475,(R Z5254 u120 120),Z1475,Z1475⟩,⟨Z2240,Z6114,Z2240,Z2240⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7188 u16 16),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4418,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1668 1),Z5407,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2611,Z6528,Z2611,Z2611⟩,⟨Z3495,(R Z7342 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3761,(R (R (R Z7485 u16 16) u64 64) u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1134,Z4732,Z1134,Z1134⟩,⟨Z1933,Z5572,Z1933,Z1933⟩,⟨Z2806,Z6846,Z2806,Z2806⟩⟩,⟨⟨Z330,(R Z4133 u86 86),(R Z7677 u64 64),Z330⟩,⟨Z1311,(R Z5163 u86 86),Z1311,Z1311⟩,⟨(R u57 Z2099 57),(R Z5828 u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2981 121),(R (R Z7035 u47 47) u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4306,(R Z7822 u64 64),(R u4 Z566 4)⟩,⟨Z1507,(R Z5313 u91 91),Z1507,Z1507⟩,⟨(R Z2321 u47 47),(R Z6234 u16 16),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3260,Z7225,Z3260,Z3260⟩⟩,⟨⟨(R Z913 u86 86),Z4512,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u106 Z1749 106),(R (R Z5427 u91 91) u120 120),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2665,Z6606,Z2665,Z2665⟩,⟨Z3563,(R Z7401 u16 16),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3797,(R (R Z7563 u64 64) u110 110),(R u68 Z162 68)⟩,⟨Z1165,(R Z5079 u86 86),Z1165,Z1165⟩,⟨Z1973,Z5657,Z1973,Z1973⟩,⟨(R u117 Z2848 117),(R Z6914 u47 47),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4178 u86 86) u124 124),(R Z7701 u110 110),(R u68 Z373 68)⟩,⟨Z1347,(R Z5186 u86 86),Z1347,Z1347⟩,⟨(R u106 Z2182 106),(R Z5867 u124 124),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3072,(R Z7080 u16 16),Z3072,Z3072⟩⟩,⟨⟨(R u78 Z635 78),(R Z4348 u91 91),(R Z7842 u64 64),(R u78 Z635 78)⟩,⟨(R u32 Z1558 32),(R Z5336 u120 120),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2441,(R (R Z6338 u16 16) u47 47),Z2441,Z2441⟩,⟨Z3337,(R Z7256 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R Z968 u91 91),Z4604,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1808,(R (R Z5477 u91 91) u120 120),Z1808,Z1808⟩,⟨Z2690,(R Z6670 u64 64),Z2690,Z2690⟩,⟨Z3595,(R (R Z7430 u16 16) u110 110),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,(R (R Z7452 u16 16) u64 64),(R u65 Z20 65)⟩,⟨(R u68 Z1013 68),(R Z4679 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1854 68),(R Z5508 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2738 117),(R Z6779 u16 16),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3860,(R Z7626 u64 64),(R u65 Z202 65)⟩,⟨(R u32 Z1200 32),(R Z5106 u86 86),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2014,Z5707,Z2014,Z2014⟩,⟨(R u57 Z2929 57),(R Z6978 u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4236,(R Z7737 u110 110),(R Z461 u14 14)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z5223,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2224,(R Z6042 u16 16),Z2224,Z2224⟩,⟨(R Z3181 u64 64),Z7161,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u15 Z722 15),Z4400,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z5386 u120 120),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2581,Z6458,Z2581,Z2581⟩,⟨Z3415,(R Z7290 u47 47),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3729,(R (R Z7471 u16 16) u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1087,(R (R Z4710 u120 120) u124 124),Z1087,Z1087⟩,⟨(R u117 Z1909 117),Z5540,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2756 53),Z6816,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3882,(R Z7651 u64 64),(R u78 Z263 78)⟩,⟨(R u121 Z1271 121),(R Z5140 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u48 Z2047 48),Z5806,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u121 Z2945 121),Z7016,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z512 15),Z4272,(R Z7788 u47 47),(R u15 Z512 15)⟩,⟨Z1485,(R Z5281 u120 120),Z1485,Z1485⟩,⟨Z2250,Z6142,Z2250,Z2250⟩,⟨(R Z3237 u47 47),(R Z7193 u16 16),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z864,Z4482,Z864,Z864⟩,⟨(R u65 Z1700 65),(R (R Z5412 u120 120) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,Z6542,Z2635,Z2635⟩,⟨Z3527,(R Z7352 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3775,Z7510,(R u4 Z146 4)⟩,⟨Z1146,(R Z5061 u86 86),Z1146,Z1146⟩,⟨Z1942,Z5576,Z1942,Z1942⟩,⟨(R u53 Z2810 53),(R Z6862 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4144 u86 86),(R (R Z7684 u64 64) u110 110),(R u4 Z335 4)⟩,⟨Z1319,(R (R Z5168 u86 86) u120 120),Z1319,Z1319⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5835 u124 124),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3001 57),Z7051,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4312,(R Z7828 u110 110),(R u68 Z581 68)⟩,⟨(R u32 Z1515 32),(R Z5319 u91 91),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2342 u110 110),(R Z6294 u16 16),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z7232,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z917,Z4524,Z917,Z917⟩,⟨Z1765,(R Z5445 u91 91),Z1765,Z1765⟩,⟨Z2669,(R Z6626 u64 64),Z2669,Z2669⟩,⟨Z3570,(R (R Z7410 u16 16) u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3808,Z7576,(R u68 Z166 68)⟩,⟨Z1172,(R (R Z5085 u86 86) u124 124),Z1172,Z1172⟩,⟨Z1977,Z5675,Z1977,Z1977⟩,⟨(R Z2880 u64 64),Z6926,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z384,(R Z4184 u86 86),(R Z7711 u64 64),Z384⟩,⟨Z1364,(R (R Z5190 u86 86) u124 124),Z1364,Z1364⟩,⟨(R u106 Z2186 106),(R Z5871 u120 120),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3076,Z7107,Z3076,Z3076⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4356 u91 91) u120 120),(R (R Z7847 u47 47) u64 64),(R u78 Z681 78)⟩,⟨(R u32 Z1562 32),Z5352,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R Z2450 u79 79) u112 112),Z6358,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3352,Z7263,Z3352,Z3352⟩⟩,⟨⟨(R u4 Z976 4),Z4616,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1816,(R Z5483 u91 91),Z1816,Z1816⟩,⟨(R Z2715 u120 120),(R Z6694 u110 110),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3615,(R Z7434 u16 16),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3688,(R Z7456 u16 16),(R u65 Z25 65)⟩,⟨Z1023,(R Z4684 u124 124),Z1023,Z1023⟩,⟨(R u68 Z1862 68),Z5526,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2742 117),(R Z6784 u16 16),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3864,Z7634,(R u65 Z212 65)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R Z5111 u86 86) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2024,Z5730,Z2024,Z2024⟩,⟨(R u121 Z2933 121),Z6986,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4244 u124 124),(R Z7755 u110 110),(R (R Z466 u14 14) u42 42)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5229,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2232,Z6077,Z2232,Z2232⟩,⟨Z3197,(R Z7170 u47 47),Z3197,Z3197⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z4405 u120 120),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u32 Z1617 32),Z5391,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2599,Z6486,Z2599,Z2599⟩,⟨Z3422,(R Z7298 u16 16),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3738,(R (R Z7476 u16 16) u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1097,(R Z4716 u120 120),Z1097,Z1097⟩,⟨(R u117 Z1917 117),(R Z5555 u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2760 53),(R Z6825 u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u15 Z289 15),Z3886,(R Z7659 u64 64),(R u15 Z289 15)⟩,⟨Z1288,(R (R Z5145 u86 86) u124 124),Z1288,Z1288⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z5812 u120 120),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 Z2950 57),(R Z7024 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4291,(R Z7796 u64 64),(R (R Z544 u79 79) u91 91)⟩,⟨Z1497,(R Z5289 u124 124),Z1497,Z1497⟩,⟨(R u106 Z2270 106),Z6164,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3245,(R Z7197 u16 16),Z3245,Z3245⟩⟩,⟨⟨Z885,Z4496,Z885,Z885⟩,⟨Z1724,(R Z5416 u124 124),Z1724,Z1724⟩,⟨Z2646,Z6562,Z2646,Z2646⟩,⟨Z3534,(R Z7385 u47 47),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3782,(R Z7521 u64 64),(R u4 Z153 4)⟩,⟨Z1154,(R Z5067 u86 86),Z1154,Z1154⟩,⟨Z1954,Z5580,Z1954,Z1954⟩,⟨(R u53 Z2820 53),(R Z6883 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4160 u86 86),Z7691,(R u4 Z347 4)⟩,⟨Z1331,(R Z5178 u86 86),Z1331,Z1331⟩,⟨(R u121 Z2125 121),(R (R Z5857 u120 120) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3011 57),(R Z7071 u16 16),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4324 u91 91),(R Z7833 u110 110),(R u68 Z590 68)⟩,⟨(R u78 Z1536 78),(R Z5325 u91 91),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2347,(R Z6310 u16 16),Z2347,Z2347⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),Z7239,(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z938,(R Z4542 u124 124),Z938,Z938⟩,⟨Z1787,(R (R Z5451 u91 91) u124 124),Z1787,Z1787⟩,⟨Z2673,(R Z6642 u47 47),Z2673,Z2673⟩,⟨Z3577,(R Z7417 u16 16),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3827,Z7586,(R u68 Z170 68)⟩,⟨Z1179,(R (R Z5090 u86 86) u91 91),Z1179,Z1179⟩,⟨(R Z2001 u47 47),Z5679,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z2885 u64 64),(R Z6937 u16 16),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4192,(R Z7719 u110 110),(R u1 Z398 1)⟩,⟨Z1394,Z5194,Z1394,Z1394⟩,⟨Z2193,(R Z5970 u16 16),Z2193,Z2193⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7116,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4362 u91 91),(R (R Z7852 u47 47) u64 64),(R u78 Z689 78)⟩,⟨Z1566,(R Z5359 u120 120),Z1566,Z1566⟩,⟨(R (R u48 (R Z2475 u47 47) 48) u64 64),Z6378,(R (R u48 (R Z2475 u47 47) 48) u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64)⟩,⟨Z3359,(R Z7275 u47 47),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z984 4),Z4630,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1825 4),(R (R Z5495 u91 91) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2721 53),(R Z6712 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3620,(R Z7438 u16 16),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3642,(R (R Z7443 u16 16) u64 64),(R u1 Z11 1)⟩,⟨(R u68 Z999 68),(R Z4640 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1834 4),(R (R Z5500 u91 91) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2726 53),Z6742,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z175,Z3833,Z7603,Z175⟩,⟨Z1186,(R (R Z5097 u86 86) u91 91),Z1186,Z1186⟩,⟨Z2007,(R Z5695 u124 124),Z2007,Z2007⟩,⟨(R u57 Z2919 57),(R Z6944 u16 16),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4208,(R (R Z7727 u47 47) u110 110),(R u65 Z424 65)⟩,⟨(R u32 Z1401 32),(R Z5208 u91 91),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2216,Z5998,Z2216,Z2216⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7131,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4376,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u15 Z1572 15),Z5367,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6402,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3378,Z7281,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,(R Z7461 u16 16),(R u65 Z30 65)⟩,⟨(R u117 Z1062 117),(R Z4695 u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1879 53),Z5531,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2748 117),(R (R Z6792 u16 16) u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z225,Z3875,Z7641,Z225⟩,⟨Z1235,(R Z5129 u86 86),Z1235,Z1235⟩,⟨Z2029,Z5745,Z2029,Z2029⟩,⟨(R u121 Z2938 121),Z6995,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4254 u91 91),(R (R Z7763 u47 47) u110 110),(R u78 Z478 78)⟩,⟨Z1472,Z5234,Z1472,Z1472⟩,⟨Z2237,(R Z6100 u64 64),Z2237,Z2237⟩,⟨(R Z3208 u110 110),Z7182,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4412 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z5404 u120 120),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2608,Z6510,Z2608,Z2608⟩,⟨Z3488,Z7330,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3758,(R (R Z7482 u16 16) u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1102,(R Z4726 u124 124),Z1102,Z1102⟩,⟨Z1928,(R Z5562 u120 120),Z1928,Z1928⟩,⟨(R u117 Z2785 117),Z6837,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z323,(R Z4126 u86 86),Z7673,Z323⟩,⟨Z1303,(R Z5160 u86 86),Z1303,Z1303⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5825 u124 124),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7031 u47 47) u110 110),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4302 u124 124),(R Z7817 u64 64),(R u4 Z555 4)⟩,⟨(R u32 Z1502 32),(R Z5308 u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2318 u47 47),Z6210,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3257,Z7215,Z3257,Z3257⟩⟩,⟨⟨Z899,Z4506,Z899,Z899⟩,⟨(R u106 Z1743 106),(R Z5423 u91 91),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2661,(R Z6598 u64 64),Z2661,Z2661⟩,⟨Z3542,(R Z7397 u64 64),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3789,Z7555,(R u68 Z159 68)⟩,⟨Z1161,(R Z5074 u86 86),Z1161,Z1161⟩,⟨Z1969,(R Z5585 u124 124),Z1969,Z1969⟩,⟨(R u117 Z2845 117),Z6905,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4174 u86 86) u120 120),Z7697,(R u68 Z367 68)⟩,⟨Z1339,(R (R Z5183 u86 86) u120 120),Z1339,Z1339⟩,⟨(R u106 Z2176 106),(R Z5864 u120 120),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z3036 121),(R Z7076 u16 16),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4338 u91 91),(R (R Z7839 u64 64) u110 110),(R u78 Z632 78)⟩,⟨(R u32 Z1555 32),Z5332,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2373 u14 14) u42 42),(R Z6326 u16 16),(R (R Z2373 u14 14) u42 42),(R (R Z2373 u14 14) u42 42)⟩,⟨Z3331,Z7248,Z3331,Z3331⟩⟩,⟨⟨(R Z964 u91 91),Z4590,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1802,(R Z5473 u91 91),Z1802,Z1802⟩,⟨Z2681,(R Z6657 u110 110),Z2681,Z2681⟩,⟨Z3591,(R Z7426 u16 16),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3651,(R (R Z7449 u16 16) u110 110),(R u1 Z15 1)⟩,⟨(R u68 Z1008 68),Z4674,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1848 68),(R (R Z5505 u91 91) u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2735 53),Z6752,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3854,(R Z7620 u47 47),(R u1 Z182 1)⟩,⟨(R u32 Z1196 32),(R (R Z5101 u86 86) u91 91),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2011,(R (R Z5702 u120 120) u124 124),Z2011,Z2011⟩,⟨(R u57 Z2926 57),Z6973,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4230,(R (R Z7731 u47 47) u64 64),(R u65 Z431 65)⟩,⟨(R u32 Z1413 32),(R (R Z5218 u91 91) u120 120),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2221,(R Z6018 u47 47),Z2221,Z2221⟩,⟨Z3177,(R Z7144 u64 64),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z716 15),Z4390,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5371,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6418,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3385,(R (R Z7287 u47 47) u110 110),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R (R Z7467 u16 16) u64 64),(R u65 Z34 65)⟩,⟨(R u117 Z1069 117),Z4704,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1903 117),Z5537,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2753,(R Z6802 u110 110),Z2753,Z2753⟩⟩,⟨⟨Z251,Z3879,(R Z7648 u110 110),Z251⟩,⟨(R u57 Z1248 57),(R (R Z5135 u86 86) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2038 48),(R Z5792 u120 120),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u121 Z2942 121),(R Z7008 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z493,Z4266,(R Z7781 u64 64),Z493⟩,⟨Z1476,Z5262,Z1476,Z1476⟩,⟨Z2241,Z6126,Z2241,Z2241⟩,⟨(R Z3233 u64 64),(R Z7189 u16 16),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4420,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),(R Z5408 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R Z6530 u64 64),Z2613,Z2613⟩,⟨Z3498,Z7344,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3762,(R (R (R Z7487 u16 16) u47 47) u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1135,(R Z5057 u86 86),Z1135,Z1135⟩,⟨Z1935,(R Z5573 u120 120),Z1935,Z1935⟩,⟨(R u53 Z2807 53),(R Z6847 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4134 u86 86),(R Z7679 u47 47),(R Z332 u79 79)⟩,⟨Z1313,(R Z5164 u86 86),Z1313,Z1313⟩,⟨(R u57 Z2102 57),Z5830,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7036 u64 64),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4308,(R Z7824 u47 47),(R u68 Z574 68)⟩,⟨Z1509,(R Z5315 u91 91),Z1509,Z1509⟩,⟨Z2332,Z6238,Z2332,Z2332⟩,⟨Z3261,(R Z7226 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z914,Z4518,Z914,Z914⟩,⟨Z1750,(R (R Z5428 u91 91) u124 124),Z1750,Z1750⟩,⟨Z2666,(R Z6614 u110 110),Z2666,Z2666⟩,⟨Z3564,(R Z7402 u16 16),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3801,(R (R Z7565 u47 47) u64 64),(R u68 Z163 68)⟩,⟨Z1166,(R Z5080 u86 86),Z1166,Z1166⟩,⟨(R Z1974 u110 110),Z5658,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2866,(R Z6916 u64 64),Z2866,Z2866⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4179 u86 86) u124 124),Z7703,(R u68 Z377 68)⟩,⟨Z1349,(R (R (R Z5187 u86 86) u120 120) u124 124),Z1349,Z1349⟩,⟨(R (R u106 Z2183 106) u110 110),Z5868,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R Z3073 u64 64),(R (R Z7081 u16 16) u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4349 u91 91),(R (R Z7843 u47 47) u110 110),(R Z651 u79 79)⟩,⟨(R u32 (R u15 Z1559 15) 32),(R Z5337 u124 124),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨Z2444,(R Z6342 u16 16),Z2444,Z2444⟩,⟨Z3339,Z7259,Z3339,Z3339⟩⟩,⟨⟨(R Z969 u91 91),(R Z4606 u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1813,(R (R Z5478 u91 91) u124 124),Z1813,Z1813⟩,⟨Z2695,(R Z6672 u64 64),Z2695,Z2695⟩,⟨Z3596,(R (R Z7431 u16 16) u47 47),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3682,(R Z7453 u16 16),(R u65 Z21 65)⟩,⟨(R u68 Z1015 68),(R Z4680 u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1857 68),Z5521,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2739 117),(R Z6781 u16 16),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3861,(R Z7628 u110 110),(R u65 Z206 65)⟩,⟨(R u32 Z1202 32),(R Z5107 u86 86),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2018,(R Z5721 u120 120),Z2018,Z2018⟩,⟨(R u121 Z2930 121),Z6980,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4238 u120 120),Z7742,(R (R Z462 u14 14) u42 42)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5224,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2225,Z6050,Z2225,Z2225⟩,⟨(R Z3182 u64 64),(R Z7162 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R (R u15 Z728 15) u16 16) u47 47),Z4402,(R (R (R u15 Z728 15) u16 16) u47 47),(R (R (R u15 Z728 15) u16 16) u47 47)⟩,⟨(R u32 Z1607 32),(R Z5387 u124 124),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2582,Z6462,Z2582,Z2582⟩,⟨Z3417,(R (R Z7291 u47 47) u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3733,(R Z7472 u16 16),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1088,(R (R Z4711 u120 120) u124 124),Z1088,Z1088⟩,⟨(R u117 Z1911 117),Z5551,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2757 53),Z6821,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3883,Z7655,(R u78 Z269 78)⟩,⟨(R u121 Z1279 121),(R Z5142 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 Z2050 48),(R Z5807 u120 120),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2946,(R Z7019 u47 47),Z2946,Z2946⟩⟩,⟨⟨Z517,Z4282,(R Z7790 u64 64),Z517⟩,⟨Z1487,(R Z5282 u124 124),Z1487,Z1487⟩,⟨(R u48 Z2259 48),Z6146,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3242,(R Z7194 u16 16),Z3242,Z3242⟩⟩,⟨⟨Z869,Z4484,Z869,Z869⟩,⟨Z1706,(R Z5413 u120 120),Z1706,Z1706⟩,⟨Z2639,Z6546,Z2639,Z2639⟩,⟨Z3528,(R Z7361 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3776,(R Z7511 u64 64),(R u4 Z147 4)⟩,⟨Z1150,(R Z5062 u86 86),Z1150,Z1150⟩,⟨Z1945,(R Z5577 u120 120),Z1945,Z1945⟩,⟨(R u53 Z2817 53),Z6872,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4146 u86 86),(R (R Z7686 u47 47) u64 64),(R u4 Z340 4)⟩,⟨Z1325,(R (R Z5169 u86 86) u124 124),Z1325,Z1325⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5854 u124 124),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3002 57),(R Z7067 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4314 u91 91),(R (R Z7829 u64 64) u110 110),(R u68 Z583 68)⟩,⟨Z1518,(R Z5321 u91 91),Z1518,Z1518⟩,⟨(R Z2344 u110 110),(R Z6298 u16 16),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),Z7233,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z924,Z4532,Z924,Z924⟩,⟨Z1773,(R Z5448 u91 91),Z1773,Z1773⟩,⟨Z2670,Z6630,Z2670,Z2670⟩,⟨Z3572,(R Z7411 u16 16),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3809,(R Z7577 u64 64),(R u68 Z167 68)⟩,⟨Z1176,(R Z5086 u86 86),Z1176,Z1176⟩,⟨Z1984,(R Z5676 u120 120),Z1984,Z1984⟩,⟨(R Z2881 u64 64),(R Z6933 u16 16),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z387,(R Z4186 u86 86),Z7712,Z387⟩,⟨Z1365,(R (R Z5191 u86 86) u124 124),Z1365,Z1365⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z5872 u124 124),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R Z3077 u64 64),Z7112,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4358 u91 91) u124 124),(R Z7848 u64 64),(R u78 Z683 78)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5354,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R (R Z2451 u79 79) u112 112),Z6362,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3353,(R Z7264 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z978 4),Z4620,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1817,(R (R Z5484 u91 91) u120 120),Z1817,Z1817⟩,⟨(R Z2716 u124 124),(R (R Z6706 u47 47) u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3616,(R Z7435 u16 16),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3689,(R (R Z7457 u16 16) u110 110),(R u65 Z26 65)⟩,⟨(R u53 Z1027 53),Z4686,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1863 68),Z5527,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2743 117),(R Z6785 u16 16),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3866,Z7637,(R u65 Z213 65)⟩,⟨(R (R Z1231 u86 86) u120 120),(R (R Z5112 u86 86) u124 124),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2025,(R Z5740 u124 124),Z2025,Z2025⟩,⟨(R u121 Z2934 121),(R Z6988 u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u106 Z470 106),Z4246,Z7757,(R u106 Z470 106)⟩,⟨Z1447,Z5230,Z1447,Z1447⟩,⟨Z2233,Z6078,Z2233,Z2233⟩,⟨Z3199,(R (R Z7171 u47 47) u64 64),Z3199,Z3199⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z4406 u120 120),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u32 (R Z1627 u16 16) 32),(R Z5393 u120 120),(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,⟨Z2600,(R Z6490 u64 64),Z2600,Z2600⟩,⟨Z3424,(R Z7301 u16 16),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3739,(R Z7477 u16 16),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1098,(R Z4718 u120 120),Z1098,Z1098⟩,⟨Z1919,(R Z5556 u124 124),Z1919,Z1919⟩,⟨(R u53 Z2761 53),Z6827,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u15 Z290 15),Z3970,Z7661,(R u15 Z290 15)⟩,⟨Z1293,(R Z5146 u86 86),Z1293,Z1293⟩,⟨(R Z2078 u112 112),(R Z5813 u120 120),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2951 57),Z7025,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4297 u120 120),Z7806,(R (R Z545 u79 79) u91 91)⟩,⟨Z1498,(R Z5299 u120 120),Z1498,Z1498⟩,⟨(R u106 Z2272 106),(R Z6174 u16 16),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3246,(R (R Z7198 u16 16) u110 110),Z3246,Z3246⟩⟩,⟨⟨Z887,(R Z4498 u120 120),Z887,Z887⟩,⟨(R Z1734 u42 42),Z5417,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2648,(R Z6566 u64 64),Z2648,Z2648⟩,⟨Z3536,(R Z7387 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3783,Z7525,(R u4 Z154 4)⟩,⟨Z1155,(R (R Z5070 u86 86) u124 124),Z1155,Z1155⟩,⟨Z1957,(R (R Z5581 u120 120) u124 124),Z1957,Z1957⟩,⟨(R u53 Z2821 53),(R Z6886 u16 16),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4165 u86 86),Z7692,(R u4 Z353 4)⟩,⟨Z1335,(R (R Z5179 u86 86) u120 120),Z1335,Z1335⟩,⟨(R u121 Z2126 121),(R Z5859 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3012 57),(R Z7072 u16 16),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4326 u91 91),(R Z7834 u47 47),(R u68 Z592 68)⟩,⟨(R u78 Z1545 78),(R Z5326 u91 91),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u48 Z2350 48),(R Z6314 u16 16),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3317,Z7242,Z3317,Z3317⟩⟩,⟨⟨Z940,(R Z4544 u124 124),Z940,Z940⟩,⟨Z1788,(R Z5453 u91 91),Z1788,Z1788⟩,⟨Z2677,Z6646,Z2677,Z2677⟩,⟨Z3578,(R (R Z7422 u16 16) u64 64),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3828,(R Z7587 u64 64),(R u68 Z171 68)⟩,⟨Z1180,(R (R Z5091 u86 86) u91 91),Z1180,Z1180⟩,⟨(R Z2002 u47 47),(R Z5683 u120 120),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u57 Z2914 57),(R Z6938 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4194 u91 91),(R Z7720 u47 47),(R u65 Z415 65)⟩,⟨(R u32 Z1395 32),Z5200,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2198,Z5978,Z2198,Z2198⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7117 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4364 u91 91),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u15 Z1567 15),(R Z5360 u124 124),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R (R u48 (R (R Z2477 u16 16) u47 47) 48) u64 64),Z6382,(R (R u48 (R (R Z2477 u16 16) u47 47) 48) u64 64),(R (R u48 (R (R Z2477 u16 16) u47 47) 48) u64 64)⟩,⟨Z3372,(R Z7277 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u4 Z986 4),Z4632,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1827 4),(R (R Z5496 u91 91) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2722 53),(R Z6716 u16 16),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3633,(R Z7439 u16 16),Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36011 ok36011)
