import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s25418 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424597) (lf 90117) (lf 90117)) (node (lf 30239724216359) (lf 1144008871808516140) (lf 30239724216359) (lf 30239724216359)) (node (lf 13624729795) (lf 1153024868095590412) (lf 13624729795) (lf 13624729795)) (node (lf 109412288176133264657432618) (lf 1153049061244076102) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13624254603) (lf 138549069389948) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511117) (lf 837768492509249588) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249124497688531337228) (lf 1153022669609173012) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 9445818464107210014896)) (node (node (lf 7748434236364146507923) (lf 112159112216652) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 1135009369001230394) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 1153018272367902752) (lf 1728595) (lf 1728595)) (lf 1711436586065690684)) (node (node (lf 12684894357) (lf 100066162032694) (lf 12684894357) (lf 12684894357)) (node (lf 9224227824150620029098) (lf 846759199962005526) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140202699514015) (lf 990895283926171696) (lf 140202699514015) (lf 140202699514015)) (lf 3227927))) (node (node (node (lf 1597579) (lf 3178857) (lf 1597579) (lf 1597579)) (node (lf 2751782949) (lf 1144013269854748718) (lf 2751782949) (lf 2751782949)) (node (lf 98530627489893313900199942) (lf 7674566188674247294990) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16980517101)) (node (node (lf 9961448974183116652550) (lf 100064484048942) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 26941189316623) (lf 98964100268084) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232238784583) (lf 7674584207470803320854) (lf 52232238784583) (lf 52232238784583)) (lf 2023669)) (node (node (lf 819738705199775878) (lf 8926462036) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 34638441930775) (lf 1135020364117229646) (lf 34638441930775) (lf 34638441930775)) (node (lf 5839052823) (lf 1153025968949411872) (lf 5839052823) (lf 5839052823)) (lf 115457101795695841518534718)) (node (node (lf 122606352326811) (lf 1144034162723766362) (lf 122606352326811) (lf 122606352326811)) (node (lf 103916399665325) (lf 140754334122032) (lf 103916399665325) (lf 103916399665325)) (node (lf 16443580581) (lf 999920075367235632) (lf 16443580581) (lf 16443580581)) (lf 3260711))) (node (node (node (lf 319495) (lf 3391859) (lf 319495) (lf 319495)) (node (lf 15637749925) (lf 981897974504865838) (lf 15637749925) (lf 15637749925)) (node (lf 7047028805) (lf 1153022669206519822) (lf 7047028805) (lf 7047028805)) (lf 7449927727)) (node (node (lf 2214731789) (lf 139646903238702) (lf 2214731789) (lf 2214731789)) (node (lf 7583703057) (lf 1080963973643927606) (lf 7583703057) (lf 7583703057)) (node (lf 122609439695047) (lf 999920073622405142) (lf 122609439695047) (lf 122609439695047)) (lf 16980549813)) (node (node (lf 12416393367) (lf 138547525812344) (lf 12416393367) (lf 12416393367)) (node (lf 105015642742935) (lf 1135033558256894036) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765696389844703002650) (lf 1153018272636338212) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 17249059056)) (node (node (lf 122608365592719) (lf 810742496698466348) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341879) (lf 6493893502061884063756) (lf 8523341879) (lf 8523341879)) (node (lf 135805189808295) (lf 1153030368606601272) (lf 135805189808295) (lf 135805189808295)) (lf 3473719))) (node (node (node (lf 1384581) (lf 3506557) (lf 1384581) (lf 1384581)) (node (lf 837764100167843978) (lf 119854821228590) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6107521035) (lf 5903633724897170210836) (lf 6107521035) (lf 6107521035)) (lf 141303419363561)) (node (node (lf 1204243) (lf 100064484589622) (lf 1204243) (lf 1204243)) (node (lf 3959840787) (lf 927843785873408058) (lf 3959840787) (lf 3959840787)) (node (lf 5436448841) (lf 8560289133987883630618) (lf 5436448841) (lf 5436448841)) (lf 139654554501302)) (node (node (lf 14698373275) (lf 113260301500462) (lf 14698373275) (lf 14698373275)) (node (lf 101717107974297) (lf 1035947769116541018) (lf 101717107974297) (lf 101717107974297)) (node (lf 16980353229) (lf 1153024869840420902) (lf 16980353229) (lf 16980353229)) (lf 3178765)) (node (node (lf 12013838499) (lf 927836086876094508) (lf 12013838499) (lf 12013838499)) (node (lf 4228358177) (lf 6936696424625011425292) (lf 4228358177) (lf 4228358177)) (node (lf 132506789404841) (lf 1153043563014766652) (lf 132506789404841) (lf 132506789404841)) (lf 3547567)))) (node (node (node (node (lf 286731) (lf 3440987) (lf 286731) (lf 286731)) (node (lf 88859811084653856798556166) (lf 8855473077860397006892) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 1153035863212032012) (lf 1613893) (lf 1613893)) (node (lf 1958091) (lf 1153049061915164752) (lf 1958091) (lf 1958091))) (node (node (lf 11476885643) (lf 837764097616855084) (lf 11476885643) (lf 11476885643)) (node (lf 130303739076749) (lf 918833285667848244) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301381) (lf 1153035863748902932) (lf 121510062301381) (lf 121510062301381)) (lf 9445818463007429755056)) (node (node (lf 83418980840614172431630340) (lf 1144026464464650316) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916265447589) (lf 112158239785036) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107586627) (lf 990893083829141536) (lf 6107586627) (lf 6107586627)) (lf 141304224653501)) (node (node (lf 14832607393) (lf 1135009371282964538) (lf 14832607393) (lf 14832607393)) (node (lf 9224227823600260169882) (lf 828750300621242400) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1144036915530023070) (lf 7674701315354766327856) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3162395))) (node (node (node (lf 7158066364012550996100) (lf 3342697) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 100061329932334) (lf 3288670245) (lf 3288670245)) (node (lf 927851487757353094) (lf 1153011674090078222) (lf 927851487757353094) (lf 927851487757353094)) (lf 1941709)) (node (node (lf 9961593105863866925062) (lf 8926167086) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 91277957943850287122169894) (lf 9298194940028278063156) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232104501263) (lf 6936768487716607623190) (lf 52232104501263) (lf 52232104501263)) (lf 2023603)) (node (node (lf 1677910037) (lf 8053768197) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407855638) (lf 1035941172046774350) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 712777) (lf 1153030366995988512) (lf 712777) (lf 712777)) (lf 141304358756543)) (node (node (lf 105014166282383) (lf 927836086473179180) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100906021037) (lf 140749837197368) (lf 139100906021037) (lf 139100906021037)) (node (lf 134156258181284) (lf 7010609525898806263864) (lf 134156258181284) (lf 134156258181284)) (lf 3391789))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 5772050478) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 990896381156114446) (lf 13490512069) (lf 13490512069)) (lf 16175194343)) (node (node (lf 5436088337) (lf 98964972666932) (lf 5436088337) (lf 5436088337)) (node (lf 97318323159184) (lf 981884780365398070) (lf 97318323159184) (lf 97318323159184)) (node (lf 8781650092566125297862) (lf 7231844337501482516506) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8121147495)) (node (node (lf 1269787) (lf 94568603566124) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 138546787582036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610379350219) (lf 1153043561404153892) (lf 122610379350219) (lf 122610379350219)) (lf 3195139)) (node (node (lf 8191210140627843104910) (lf 9297969755648862617644) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823216705583) (lf 1152999579327774732) (lf 69823216705583) (lf 69823216705583)) (node (lf 1108013067185733798) (lf 999920075904106552) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3359035))) (node (node (node (lf 1646737) (lf 3408255) (lf 1646737) (lf 1646737)) (node (lf 26941055082509) (lf 1144046255204073518) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 8191048004439824875540) (lf 13758980235) (lf 13758980235)) (lf 141303419363505)) (node (node (lf 3422740499) (lf 102260219002885) (lf 3422740499) (lf 3422740499)) (node (lf 12148170899) (lf 1135009369000935482) (lf 12148170899) (lf 12148170899)) (node (lf 132505178595533) (lf 1153011675298037792) (lf 132505178595533) (lf 132505178595533)) (lf 13872496543863466164280)) (node (node (lf 120409073868939) (lf 10604183598) (lf 120409073868939) (lf 120409073868939)) (node (lf 833265998702641304) (lf 1144040757646000230) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6376087631) (lf 999920074696146982) (lf 6376087631) (lf 6376087631)) (lf 3326221)) (node (node (lf 801734203301724323) (lf 94563772039212) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 4094107697) (lf 7674584201973245181964) (lf 4094107697) (lf 4094107697)) (node (lf 909421) (lf 999920076306759742) (lf 909421) (lf 909421)) (lf 3260741)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 1135001672419835948) (lf 127005875314855) (lf 127005875314855)) (node (lf 11953868501719538221060) (lf 7674512145478718750734) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1941613)) (node (node (lf 81000834017446539126980612) (lf 94566926155820) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707655931444491223180) (lf 98961818550324) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 7674539171474529533974) (lf 130306155323533) (lf 130306155323533)) (lf 958515)) (node (node (lf 810731505810817156) (lf 113257751363591) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 6936804533563976614036) (lf 1135019264605880396) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119860928987282) (lf 7010609512704666730528) (lf 119860928987282) (lf 119860928987282)) (lf 9445872513900345000124)) (node (node (lf 14832607373) (lf 131951999451220) (lf 14832607373) (lf 14832607373)) (node (lf 8389107771) (lf 936838890701586468) (lf 8389107771) (lf 8389107771)) (node (lf 6376005665) (lf 7674728336952530599984) (lf 6376005665) (lf 6376005665)) (lf 3178789))) (node (node (node (lf 303109) (lf 3285391) (lf 303109) (lf 303109)) (node (lf 7046832169) (lf 102260353220654) (lf 7046832169) (lf 7046832169)) (node (lf 1035941177349128326) (lf 7305703364793423233038) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 15906480301)) (node (node (lf 7600770206283894702214) (lf 9060401198) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3288719405) (lf 7600896327959819272246) (lf 3288719405) (lf 3288719405)) (node (lf 114912858300615) (lf 1153022669743390742) (lf 114912858300615) (lf 114912858300615)) (lf 2007157)) (node (node (lf 2214797333) (lf 138547391594582) (lf 2214797333) (lf 2214797333)) (node (lf 101717107957911) (lf 131948912230484) (lf 101717107957911) (lf 101717107957911)) (node (lf 991317) (lf 999920074293493792) (lf 991317) (lf 991317)) (lf 9445881521099734106302)) (node (node (lf 105014032031895) (lf 1080958476085477420) (lf 105014032031895) (lf 105014032031895)) (node (lf 16980091061) (lf 936852083230507068) (lf 16980091061) (lf 16980091061)) (node (lf 1892455) (lf 990895284463042616) (lf 1892455) (lf 1892455)) (lf 3408175))) (node (node (node (lf 335889) (lf 3449251) (lf 335889) (lf 335889)) (node (lf 3959808043) (lf 139646433132590) (lf 3959808043) (lf 3959808043)) (node (lf 15638012101) (lf 990900779202691086) (lf 15638012101) (lf 15638012101)) (lf 17114718415)) (node (node (lf 11879456911) (lf 98964099989511) (lf 11879456911) (lf 11879456911)) (node (lf 131953274978448) (lf 1135007169977696310) (lf 131953274978448) (lf 131953274978448)) (node (lf 8781650092566125265038) (lf 990893083426488346) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8523800663)) (node (node (lf 1270064576834265106) (lf 927836091842150444) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 66524279136309) (lf 1135026961187029078) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610245066907) (lf 8560081975002093977638) (lf 122610245066907) (lf 122610245066907)) (lf 3547567)) (node (node (lf 270353) (lf 819749698234925100) (lf 270353) (lf 270353)) (node (lf 140200551866527) (lf 1153002877862707212) (lf 140200551866527) (lf 140200551866527)) (node (lf 62129454243913) (lf 1153025970828460092) (lf 62129454243913) (lf 62129454243913)) (lf 3506491))) (node (node (node (lf 7379454317793767374980) (lf 3539327) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 90673421238059478307651596) (lf 7600878312461798129716) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698504387) (lf 8191075026037589147668) (lf 14698504387) (lf 14698504387)) (lf 132507057856689)) (node (node (lf 10403094675) (lf 981886982274367546) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 1080966172667199546) (lf 12550824083) (lf 12550824083)) (node (lf 132505178579145) (lf 6789194540624220913696) (lf 132505178579145) (lf 132505178579145)) (lf 1007675)) (node (node (lf 12684894363) (lf 918833290633904180) (lf 12684894363) (lf 12684894363)) (node (lf 34638710399003) (lf 846753702403866636) (lf 34638710399003) (lf 34638710399003)) (node (lf 8523604047) (lf 7010591507102250238000) (lf 8523604047) (lf 8523604047)) (lf 3260687)) (node (node (lf 10773132748219717271556) (lf 94566053740588) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1441185969646010416) (lf 7674638245168773726220) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 892971) (lf 140752253911108) (lf 892971) (lf 892971)) (lf 3211591)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 8486322021408760414342) (lf 98961684070446) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 918844288368394372) (lf 1153006176531857422) (lf 918844288368394372) (lf 918844288368394372)) (lf 8389501005)) (node (node (lf 11611021453) (lf 94566926450732) (lf 11611021453) (lf 11611021453)) (node (lf 26941189349415) (lf 98964100251700) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898132620) (lf 6789122477532624715798) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 811091)) (node (node (lf 10256777044238889312262) (lf 5772050439) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9002857884217955877012) (lf 1135020364117213262) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6376054867) (lf 8560136014899087638560) (lf 6376054867) (lf 6376054867)) (lf 14093884496544902529118)) (node (node (lf 990895282853200012) (lf 126454441230422) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 4094074925) (lf 936845486160740400) (lf 4094074925) (lf 4094074925)) (node (lf 811075) (lf 1153030368069730352) (lf 811075) (lf 811075)) (lf 3309861))) (node (node (node (lf 1351813) (lf 3457393) (lf 1351813) (lf 1351813)) (node (lf 12416524455) (lf 112155958018094) (lf 12416524455) (lf 12416524455)) (node (lf 598087) (lf 1153018271159943182) (lf 598087) (lf 598087)) (lf 7584211023)) (node (node (lf 1140973581) (lf 8926461998) (lf 1140973581) (lf 1140973581)) (node (lf 7583703087) (lf 9371783759039157452854) (lf 7583703087) (lf 7583703087)) (node (lf 114912858267791) (lf 1153025968278323222) (lf 114912858267791) (lf 114912858267791)) (lf 8389566549)) (node (node (lf 270361) (lf 1144040758115811430) (lf 270361) (lf 270361)) (node (lf 101717107859607) (lf 119854821228628) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900401952093700120) (lf 7674593222366639472676) (lf 12691900401952093700120) (lf 12691900401952093700120)) (lf 141304359002353)) (node (node (lf 122608365592731) (lf 6715425585324827770924) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228341815) (lf 140750105632828) (lf 4228341815) (lf 4228341815)) (node (lf 131407277777095) (lf 7674701319752812838968) (lf 131407277777095) (lf 131407277777095)) (lf 3391797))) (node (node (node (lf 1106053) (lf 3391869) (lf 1106053) (lf 1106053)) (node (lf 12550774955) (lf 8053768238) (lf 12550774955) (lf 12550774955)) (node (lf 5302214723) (lf 999920073085534222) (lf 5302214723) (lf 5302214723)) (lf 13577312605488510992432)) (node (node (lf 14026940557) (lf 837769595174993974) (lf 14026940557) (lf 14026940557)) (node (lf 3557187619) (lf 1144014369366933558) (lf 3557187619) (lf 3557187619)) (node (lf 5436465229) (lf 1153025968546758682) (lf 5436465229) (lf 5436465229)) (lf 7986667575)) (node (node (lf 12550627475) (lf 1080958479173025836) (lf 12550627475) (lf 12550627475)) (node (lf 8120639541) (lf 131949449314390) (lf 8120639541) (lf 8120639541)) (node (lf 9224362949183415074970) (lf 8560118003799113007142) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3227913)) (node (node (lf 1335331) (lf 9297996777246626889772) (lf 1335331) (lf 1335331)) (node (lf 139650796044446) (lf 1153006176397639692) (lf 139650796044446) (lf 139650796044446)) (node (lf 108807751488355205487591464) (lf 8191291220809935880252) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3408193))) (node (node (node (lf 1812062219) (lf 10603888645) (lf 1812062219) (lf 1812062219)) (node (lf 95119232770189) (lf 8855256909476329340980) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 1153018271562596372) (lf 59928551661581) (lf 59928551661581)) (lf 141303419314353)) (node (node (lf 12013723795) (lf 102262634921991) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 8855419042361449857082) (lf 31339638464533) (lf 31339638464533)) (node (lf 8855378520966094717072) (lf 7674638256163890004000) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 2056379)) (node (node (lf 14832328853) (lf 1035926880945750068) (lf 14832328853) (lf 14832328853)) (node (lf 94905178124558541550665754) (lf 140754333843470) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364418639) (lf 8560118009296671146032) (lf 69825364418639) (lf 69825364418639)) (lf 3277077)) (node (node (lf 12148056227) (lf 1035922479141011500) (lf 12148056227) (lf 12148056227)) (node (lf 4765294659) (lf 990893082486964236) (lf 4765294659) (lf 4765294659)) (node (lf 909355) (lf 1153035867104346182) (lf 909355) (lf 909355)) (lf 3457357))))) (node (node (node (node (node (lf 155655) (lf 3277145) (lf 155655) (lf 155655)) (node (lf 30239724199971) (lf 8855419034664868462636) (lf 30239724199971) (lf 30239724199971)) (node (lf 14161600707) (lf 7674701295563557027852) (lf 14161600707) (lf 14161600707)) (node (lf 1958125) (lf 999920077514719312) (lf 1958125) (lf 1958125))) (node (node (lf 10403045515) (lf 94566925844524) (lf 10403045515) (lf 10403045515)) (node (lf 130304812916909) (lf 8855274923874838855732) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912724082885) (lf 1153024868632461332) (lf 114912724082885) (lf 114912724082885)) (lf 8892402629997261095088)) (node (node (lf 1220629) (lf 1080976069681348684) (lf 1220629) (lf 1220629)) (node (lf 93091568025196665124454420) (lf 1144016568390189114) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839167571) (lf 6936804522011184791584) (lf 5839167571) (lf 5839167571)) (lf 14020088513050675347516)) (node (node (lf 14832378005) (lf 100066162311222) (lf 14832378005) (lf 14832378005)) (node (lf 9224227824150620029082) (lf 846761398985261082) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139652943790286) (lf 8191201142220318539824) (lf 139652943790286) (lf 139652943790286)) (lf 3277079))) (node (node (node (lf 1335443) (lf 3211625) (lf 1335443) (lf 1335443)) (node (lf 3288670247) (lf 837769590141796398) (lf 3288670247) (lf 3288670247)) (node (lf 98531217785703672605851654) (lf 8191075022739054264334) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175177933)) (node (node (lf 9961593089371192508422) (lf 102263507337262) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 34637904994319) (lf 1135006070466068532) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523106831) (lf 1153011674626949142) (lf 44535523106831) (lf 44535523106831)) (lf 2007251)) (node (node (lf 819742003801809030) (lf 8053751815) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 31339772698647) (lf 1144027563506188366) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232641372183) (lf 1153029267484344352) (lf 52232641372183) (lf 52232641372183)) (lf 141304358953183)) (node (node (lf 88521357582479) (lf 126454441377894) (lf 88521357582479) (lf 88521357582479)) (node (lf 12685107381) (lf 846777891659677752) (lf 12685107381) (lf 12685107381)) (node (lf 15637979301) (lf 140752253747248) (lf 15637979301) (lf 15637979301)) (lf 3309863))) (node (node (node (lf 581639) (lf 3424627) (lf 581639) (lf 581639)) (node (lf 12416589993) (lf 113257751363630) (lf 12416589993) (lf 12416589993)) (node (lf 663625) (lf 990895281644470286) (lf 663625) (lf 663625)) (lf 8523735119)) (node (node (lf 3288473613) (lf 819754097153851444) (lf 3288473613) (lf 3288473613)) (node (lf 91882494582086001678942224) (lf 100063611879478) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 113813078204559) (lf 140752253534230) (lf 113813078204559) (lf 113813078204559)) (lf 2007221)) (node (node (lf 10805780629) (lf 139646903238776) (lf 10805780629) (lf 10805780629)) (node (lf 135801968320663) (lf 131949449314388) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765696389844702937114) (lf 8191201135623248773156) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 17249042672)) (node (node (lf 7010483411371519295630) (lf 8043591158634331406380) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341871) (lf 6789041407241773760524) (lf 8523341871) (lf 8523341871)) (node (lf 1108016365787996358) (lf 990906279579484216) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3178809))) (node (node (node (lf 1646725) (lf 3539325) (lf 1646725) (lf 1646725)) (node (lf 1417261) (lf 1135026961187029038) (lf 1417261) (lf 1417261)) (node (lf 13893214411) (lf 7674521155976508391444) (lf 13893214411) (lf 13893214411)) (lf 132507192074449)) (node (node (lf 1543675923) (lf 1135007170581987382) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 102260353433658) (lf 12282405043) (lf 12282405043)) (node (lf 7583965261) (lf 1153043560733065242) (lf 7583965261) (lf 7583965261)) (lf 8121147497)) (node (node (lf 102815008776339) (lf 10603888686) (lf 102815008776339) (lf 102815008776339)) (node (lf 833265998702641304) (lf 9298194960918998990938) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 138553297944780) (lf 990896382766727206) (lf 138553297944780) (lf 138553297944780)) (lf 3195149)) (node (node (lf 11476983971) (lf 8486430109994477797420) (lf 11476983971) (lf 11476983971)) (node (lf 4228325425) (lf 7674566187574735667212) (lf 4228325425) (lf 4228325425)) (node (lf 16175145161) (lf 1153049060572987452) (lf 16175145161) (lf 16175145161)) (lf 3178821)))) (node (node (node (node (lf 548875) (lf 3473755) (lf 548875) (lf 548875)) (node (lf 88859811120682653817520134) (lf 1035922480349102124) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734412161093) (lf 140752253452300) (lf 46734412161093) (lf 46734412161093)) (node (lf 1958059) (lf 140752388325470) (lf 1958059) (lf 1958059))) (node (node (lf 13624369291) (lf 918828890909671468) (lf 13624369291) (lf 13624369291)) (node (lf 130304812884109) (lf 918833288083767348) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724033677) (lf 140752253517844) (lf 114912724033677) (lf 114912724033677)) (lf 974965)) (node (node (lf 10182981059645284720644) (lf 113258623828046) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 103916265447573) (lf 112158239801420) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107586579) (lf 8191183119025716002848) (lf 6107586579) (lf 6107586579)) (lf 141304224522429)) (node (node (lf 12684796045) (lf 1135020366399242318) (lf 12684796045) (lf 12684796045)) (node (lf 1548349) (lf 846764697520144416) (lf 1548349) (lf 1548349)) (node (lf 139652943691934) (lf 990896383437815856) (lf 139652943691934) (lf 139652943691934)) (lf 3195163))) (node (node (node (lf 1089541) (lf 3359083) (lf 1089541) (lf 1089541)) (node (lf 3825541157) (lf 100063611633710) (lf 3825541157) (lf 3825541157)) (node (lf 8486430125394151096454) (lf 7674593210272011567118) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1941677)) (node (node (lf 113810124972175) (lf 5771739141) (lf 113810124972175) (lf 113810124972175)) (node (lf 91277957943850287122169870) (lf 1135006070466347060) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929465414) (lf 1153018271696814102) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2056371)) (node (node (lf 2214797335) (lf 8926462038) (lf 2214797335) (lf 2214797335)) (node (lf 93696104730988573316399126) (lf 1135020364117508174) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 991319) (lf 990906277968871456) (lf 991319) (lf 991319)) (lf 140204310257855)) (node (node (lf 122606352326799) (lf 94563637510188) (lf 122606352326799) (lf 122606352326799)) (node (lf 16980091067) (lf 855787289937690684) (lf 16980091067) (lf 16980091067)) (node (lf 129757942939812) (lf 7231970454783723536440) (lf 129757942939812) (lf 129757942939812)) (lf 3457325))) (node (node (node (lf 1630343) (lf 3375481) (lf 1630343) (lf 1630343)) (node (lf 3154485291) (lf 131948912214062) (lf 3154485291) (lf 3154485291)) (node (lf 14027399367) (lf 1153025967741452302) (lf 14027399367) (lf 14027399367)) (lf 17114734831)) (node (node (lf 5436219409) (lf 98961684070407) (lf 5436219409) (lf 5436219409)) (node (lf 131953275011240) (lf 1035927976699150390) (lf 131953275011240) (lf 131953275011240)) (node (lf 8191291231262545068174) (lf 1153009475872096282) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8121147479)) (node (node (lf 50031738707979) (lf 810742501530304556) (lf 50031738707979) (lf 50031738707979)) (node (lf 9076653868811560468630) (lf 139646433427540) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610379350171) (lf 6789194543922755797030) (lf 122610379350171) (lf 122610379350171)) (lf 3260675)) (node (node (lf 8191210140077751713934) (lf 9371756731943835041836) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823216672815) (lf 6051198665889813790732) (lf 69823216672815) (lf 69823216672815)) (node (lf 1108016365720617126) (lf 140752253812792) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3391803))) (node (node (node (lf 1384601) (lf 3441023) (lf 1384601) (lf 1384601)) (node (lf 33538393350157) (lf 138546787581998) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893198019) (lf 1153006176934510612) (lf 13893198019) (lf 13893198019)) (lf 132507191877809)) (node (node (lf 5570224147) (lf 102263507550266) (lf 5570224147) (lf 5570224147)) (node (lf 12550856883) (lf 1144016568389894202) (lf 12550856883) (lf 12550856883)) (node (lf 114912858316945) (lf 6494001599448057430048) (lf 114912858316945) (lf 114912858316945)) (lf 1024123)) (node (node (lf 8043618172539877081226) (lf 138549069316142) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 101717040758936) (lf 1135039055815180400) (lf 101717040758936) (lf 101717040758936)) (node (lf 8523604059) (lf 140752253665318) (lf 8523604059) (lf 8523604059)) (lf 3162383)) (node (node (lf 1351717) (lf 981879282807242796) (lf 1351717) (lf 1351717)) (node (lf 4094107681) (lf 8191093036038052151308) (lf 4094107681) (lf 4094107681)) (node (lf 893027) (lf 140752253861950) (lf 893027) (lf 893027)) (lf 3293509)))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 1138821) (lf 1138821)) (node (lf 127005875298467) (lf 1144008871808794668) (lf 127005875298467) (lf 127005875298467)) (node (lf 11953868503918762827780) (lf 1153002877996924942) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 8389533805)) (node (node (lf 9887797121270128132100) (lf 94566926172204) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8707709976289488486540) (lf 981883680853753908) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793800333) (lf 8191048005539336503318) (lf 121509793800333) (lf 121509793800333)) (lf 974947)) (node (node (lf 1237015) (lf 1135020364721520718) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 113255469711438) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5704933397) (lf 7674692299359418548256) (lf 5704933397) (lf 5704933397)) (lf 9445872513899808129212)) (node (node (lf 846764701211852940) (lf 10604183636) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 33539064504365) (lf 846767996055027750) (lf 33539064504365) (lf 33539064504365)) (node (lf 663585) (lf 1153029268558086192) (lf 663585) (lf 663585)) (lf 3195173))) (node (node (node (lf 565253) (lf 3375473) (lf 565253) (lf 565253)) (node (lf 7046897705) (lf 1080966172666970158) (lf 7046897705) (lf 7046897705)) (node (lf 1646665) (lf 7674638246268285353998) (lf 1646665) (lf 1646665)) (lf 1957999)) (node (node (lf 927820697673220230) (lf 119855693643822) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 62125695688749) (lf 837769591886659638) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912858300559) (lf 7010609507207108591638) (lf 114912858300559) (lf 114912858300559)) (lf 8389599349)) (node (node (lf 3825410069) (lf 1080990363332509798) (lf 3825410069) (lf 3825410069)) (node (lf 105015777091751) (lf 8053768276) (lf 105015777091751) (lf 105015777091751)) (node (lf 696345) (lf 140752253616160) (lf 696345) (lf 696345)) (lf 9445881521099733975230)) (node (node (lf 122606218076311) (lf 94566053429292) (lf 122606218076311) (lf 122606218076311)) (node (lf 16980091053) (lf 120958896332860) (lf 16980091053) (lf 16980091053)) (node (lf 57731273252903) (lf 8191201146618365050936) (lf 57731273252903) (lf 57731273252903)) (lf 3457327))) (node (node (node (lf 598033) (lf 3187075) (lf 598033) (lf 598033)) (node (lf 3154468875) (lf 119852807929902) (lf 3154468875) (lf 3154468875)) (node (lf 15638077641) (lf 1153030365788028942) (lf 15638077641) (lf 15638077641)) (lf 1974385)) (node (node (lf 14026940559) (lf 1135006071070359604) (lf 14026940559) (lf 14026940559)) (node (lf 1466419) (lf 981884782378696758) (lf 1466419) (lf 1466419)) (node (lf 8781650092016033906830) (lf 8191183115727181119514) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8523800631)) (node (node (lf 1270064576834265098) (lf 94568603877420) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 3825655849) (lf 1144034160575987798) (lf 3825655849) (lf 3825655849)) (node (lf 9224371956933029675210) (lf 1153018272770555942) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3383707)) (node (node (lf 10805829785) (lf 837764094462738476) (lf 10805829785) (lf 10805829785)) (node (lf 140200551833759) (lf 7674521151578461880332) (lf 140200551833759) (lf 140200551833759)) (node (lf 62129454243881) (lf 8560172059089269456956) (lf 62129454243881) (lf 62129454243881)) (lf 3522875))) (node (node (node (lf 1138699) (lf 94566925828103) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 819754093865517108) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698504331) (lf 1153009475469443092) (lf 14698504331) (lf 14698504331)) (lf 141303419347153)) (node (node (lf 12013707411) (lf 1080966174076698682) (lf 12013707411) (lf 12013707411)) (node (lf 6863008549520194945170) (lf 102262635151418) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 132505178579089) (lf 6936768493214165762080) (lf 132505178579089) (lf 132505178579089)) (lf 2072827)) (node (node (lf 14832378011) (lf 98966650388532) (lf 14832378011) (lf 14832378011)) (node (lf 34638576115739) (lf 140754333827084) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909938767) (lf 7674674293757002055728) (lf 52232909938767) (lf 52232909938767)) (lf 3178773)) (node (node (lf 99517145063587) (lf 1135001672419541036) (lf 99517145063587) (lf 99517145063587)) (node (lf 1441185969646010400) (lf 8191147079233580695564) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 909411) (lf 1153049061109858372) (lf 909411) (lf 909411)) (lf 3260743)))) (node (node (node (node (lf 1138823) (lf 3359079) (lf 1138823) (lf 1138823)) (node (lf 1035927981128999046) (lf 98961818288174) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1630279) (lf 6493974567954688507918) (lf 1630279) (lf 1630279)) (lf 8389500973)) (node (node (lf 13758734477) (lf 1135001673023848492) (lf 13758734477) (lf 13758734477)) (node (lf 34637904994347) (lf 1135006070466052148) (lf 34637904994347) (lf 34637904994347)) (node (lf 8707854107422429315212) (lf 6936696430122569564182) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 811059)) (node (node (lf 100615985504407) (lf 9060401236) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857885867424645268) (lf 981897974504931406) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839151127) (lf 1153024869437767712) (lf 5839151127) (lf 5839151127)) (lf 14093884496544902529086)) (node (node (lf 88521357615255) (lf 10604183638) (lf 88521357615255) (lf 88521357615255)) (node (lf 8389107765) (lf 936845487771353136) (lf 8389107765) (lf 8389107765)) (node (lf 811043) (lf 990906279042613296) (lf 811043) (lf 811043)) (lf 3162407))) (node (node (node (lf 1613957) (lf 3482023) (lf 1613957) (lf 1613957)) (node (lf 15637749927) (lf 112158239719470) (lf 15637749927) (lf 15637749927)) (node (lf 7047028807) (lf 7305739393590442262542) (lf 7047028807) (lf 7047028807)) (lf 7584210991)) (node (node (lf 2214731791) (lf 8053440519) (lf 2214731791) (lf 2214731791)) (node (lf 7583703085) (lf 927841584568451126) (lf 7583703085) (lf 7583703085)) (node (lf 131406606508239) (lf 7674737329858134196246) (lf 131406606508239) (lf 131406606508239)) (lf 8389566517)) (node (node (lf 466969) (lf 1135039056419192944) (lf 466969) (lf 466969)) (node (lf 135802102669463) (lf 1144034160575987796) (lf 135802102669463) (lf 135802102669463)) (node (lf 1794139) (lf 8560036937906308562980) (lf 1794139) (lf 1794139)) (lf 141304291885296)) (node (node (lf 105014031999119) (lf 6862999537914772619308) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228341807) (lf 140754334220348) (lf 4228341807) (lf 4228341807)) (node (lf 131407277777063) (lf 990896383974686776) (lf 131407277777063) (lf 131407277777063)) (lf 3424565))) (node (node (node (lf 1253511) (lf 3416479) (lf 1253511) (lf 1253511)) (node (lf 11611234443) (lf 138546787303470) (lf 11611234443) (lf 11611234443)) (node (lf 6107553867) (lf 140752253468686) (lf 6107553867) (lf 6107553867)) (lf 13577312605488510795824)) (node (node (lf 11879587985) (lf 100064484294710) (lf 11879587985) (lf 11879587985)) (node (lf 3557187603) (lf 8855355991966666555450) (lf 3557187603) (lf 3557187603)) (node (lf 62127843434573) (lf 8191291202118238208026) (lf 62127843434573) (lf 62127843434573)) (lf 17114783975)) (node (node (lf 14698111123) (lf 94568604172332) (lf 14698111123) (lf 14698111123)) (node (lf 8120639513) (lf 138546787582038) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956382669815962) (lf 1153022670817132582) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3260681)) (node (node (lf 2617548835) (lf 7600977387255553949740) (lf 2617548835) (lf 2617548835)) (node (lf 139650796011678) (lf 6051252709085342334988) (lf 139650796011678) (lf 139650796011678)) (node (lf 13282196226605859799080) (lf 1153035866433257532) (lf 13282196226605859799080) (lf 13282196226605859799080)) (lf 3440961))) (node (node (node (lf 9597722763) (lf 10603888647) (lf 9597722763) (lf 9597722763)) (node (lf 103915460059277) (lf 9297978767246163886132) (lf 103915460059277) (lf 103915460059277)) (node (lf 12249124497688531386436) (lf 6936804515414115024916) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 132506789224625)) (node (node (lf 14161207443) (lf 1135009369605242938) (lf 14161207443) (lf 14161207443)) (node (lf 33538661720085) (lf 981886981401952314) (lf 33538661720085) (lf 33538661720085)) (node (lf 1080978823360118928) (lf 990888685782564896) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 1711436586065756268)) (node (node (lf 14832328845) (lf 98966650683444) (lf 14832328845) (lf 14832328845)) (node (lf 94905178124558541550600218) (lf 846758100450377748) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 140202699612367) (lf 1153022671488221232) (lf 140202699612367) (lf 140202699612367)) (lf 3326229)) (node (node (lf 12148121765) (lf 1080958476085805100) (lf 12148121765) (lf 12148121765)) (node (lf 13356277955) (lf 8191183108030599725068) (lf 13356277955) (lf 13356277955)) (node (lf 811083) (lf 999920076843630662) (lf 811083) (lf 811083)) (lf 3408207))))) (node (node (node (node (node (lf 548871) (lf 3359067) (lf 548871) (lf 548871)) (node (lf 56628540203047) (lf 981879284820557868) (lf 56628540203047) (lf 56628540203047)) (node (lf 14161633475) (lf 1153025967607234572) (lf 14161633475) (lf 14161633475)) (node (lf 1941707) (lf 140752254009424) (lf 1941707) (lf 1941707))) (node (node (lf 11476787339) (lf 810742499852582956) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577741) (lf 9297996781644673400884) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301387) (lf 1153025968144105492) (lf 121510062301387) (lf 121510062301387)) (lf 9445818464107209818288)) (node (node (lf 10182836929063844724740) (lf 112159112495180) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973740197) (lf 927853681478058060) (lf 101716973740197) (lf 101716973740197)) (node (lf 6107603027) (lf 7010591498306157215776) (lf 6107603027) (lf 6107603027)) (lf 1711436585663037500)) (node (node (lf 12684894349) (lf 1135007172259708982) (lf 12684894349) (lf 12684894349)) (node (lf 9224227824150619963546) (lf 140754333941786) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610177917086) (lf 8560136023695180660784) (lf 122610177917086) (lf 122610177917086)) (lf 3293463))) (node (node (node (lf 1597587) (lf 3228009) (lf 1597587) (lf 1597587)) (node (lf 3825541159) (lf 927841584031383598) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821732469624815622) (lf 1153009475066789902) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16175177901)) (node (node (lf 81605370723237347941498886) (lf 112159112134702) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34637770743823) (lf 1144013269855027252) (lf 34637770743823) (lf 34637770743823)) (node (lf 52232238784527) (lf 6936723451720333836310) (lf 52232238784527) (lf 52232238784527)) (lf 2007219)) (node (node (lf 819742003734659206) (lf 9060679764) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638307581975) (lf 981897976518230094) (lf 34638307581975) (lf 34638307581975)) (node (lf 712789) (lf 7674737335355692335136) (lf 712789) (lf 712789)) (lf 141304358953151)) (node (node (lf 105014166282391) (lf 138549069316216) (lf 105014166282391) (lf 105014166282391)) (node (lf 139100906021045) (lf 936849884207251512) (lf 139100906021045) (lf 139100906021045)) (node (lf 16443285669) (lf 1153043562209460272) (lf 16443285669) (lf 16443285669)) (lf 3326247))) (node (node (node (lf 1171591) (lf 3506547) (lf 1171591) (lf 1171591)) (node (lf 15637815465) (lf 1135020364117164078) (lf 15637815465) (lf 15637815465)) (node (lf 7047094345) (lf 1153024868229808142) (lf 7047094345) (lf 7047094345)) (lf 8523735087)) (node (node (lf 5435957261) (lf 837768495663366196) (lf 5435957261) (lf 5435957261)) (node (lf 132503030833321) (lf 1135007169977679926) (lf 132503030833321) (lf 132503030833321)) (node (lf 122609439662223) (lf 1153043560464629782) (lf 122609439662223) (lf 122609439662223)) (lf 2023543)) (node (node (lf 12416393365) (lf 139646433427463) (lf 12416393365) (lf 12416393365)) (node (lf 9076653869361651925158) (lf 1135039055815114836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765696388194831515674) (lf 1153024869706203172) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3162371)) (node (node (lf 8191075032088930599054) (lf 8855247897879028072492) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 34638576148527) (lf 6936615359831718608908) (lf 34638576148527) (lf 34638576148527)) (node (lf 1108016365787996326) (lf 8191291218610912624696) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3277113))) (node (node (node (lf 1253521) (lf 3359103) (lf 1253521) (lf 1253521)) (node (lf 26941055131661) (lf 1144034160575987758) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980291) (lf 1153003977911222292) (lf 13758980291) (lf 13758980291)) (lf 132507192074417)) (node (node (lf 1812111379) (lf 918836587491065914) (lf 1812111379) (lf 1812111379)) (node (lf 12550840499) (lf 1080966172667183162) (lf 12550840499) (lf 12550840499)) (node (lf 7583965201) (lf 6493992592248802672672) (lf 7583965201) (lf 7583965201)) (lf 8121131113)) (node (node (lf 120409073901723) (lf 10603905070) (lf 120409073901723) (lf 120409073901723)) (node (lf 101717040857256) (lf 1135026961187274842) (lf 101717040857256) (lf 101717040857256)) (node (lf 1826911) (lf 1153025969352065062) (lf 1826911) (lf 1826911)) (lf 3244301)) (node (node (lf 12013854883) (lf 927836089292013612) (lf 12013854883) (lf 12013854883)) (node (lf 4228325409) (lf 8191075021639542636556) (lf 4228325409) (lf 4228325409)) (node (lf 16175145129) (lf 1153030369009254462) (lf 16175145129) (lf 16175145129)) (lf 3195205)))) (node (node (node (node (lf 286739) (lf 3490139) (lf 286739) (lf 286739)) (node (lf 88859811120685952419553286) (lf 9298194935630231552044) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 97926090784102505085681668) (lf 1153043559793541132) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1663147) (lf 1153049062854688862) (lf 1663147) (lf 1663147))) (node (node (lf 9887652990688889487364) (lf 927836086473162759) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 6936768500368374268044) (lf 927840484922605620) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960662733) (lf 1153043560330412052) (lf 130306960662733) (lf 130306960662733)) (lf 958563)) (node (node (lf 12147925139) (lf 1080977169192976462) (lf 12147925139) (lf 12147925139)) (node (lf 101716973625493) (lf 981896877006602316) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569923) (lf 8560118000500578123808) (lf 14698569923) (lf 14698569923)) (lf 9445872513900345131228)) (node (node (lf 14832279693) (lf 10603905108) (lf 14832279693) (lf 14832279693)) (node (lf 4094124085) (lf 846766896543399972) (lf 4094124085) (lf 4094124085)) (node (lf 778321) (lf 8191210149419573297200) (lf 778321) (lf 778321)) (lf 3244315))) (node (node (node (lf 106501) (lf 3391851) (lf 106501) (lf 106501)) (node (lf 7046766629) (lf 1144014369366392878) (lf 7046766629) (lf 7046766629)) (node (lf 1035937878814244998) (lf 990883187016384526) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16980484301)) (node (node (lf 113810124955787) (lf 8926183470) (lf 113810124955787) (lf 113810124955787)) (node (lf 1450033) (lf 1144013269855305780) (lf 1450033) (lf 1450033)) (node (lf 100949364581849158054887438) (lf 6936804516513626652694) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 1728691)) (node (node (lf 3825410071) (lf 8053768199) (lf 3825410071) (lf 3825410071)) (node (lf 105015777091763) (lf 119852807929940) (lf 105015777091763) (lf 105015777091763)) (node (lf 712729) (lf 8191291205416773091360) (lf 712729) (lf 712729)) (lf 140203773386943)) (node (node (lf 122608365609119) (lf 94563771727916) (lf 122608365609119) (lf 122608365609119)) (node (lf 12685058221) (lf 882808887701962812) (lf 12685058221) (lf 12685058221)) (node (lf 134155989450916) (lf 7305757431078695960632) (lf 134155989450916) (lf 134155989450916)) (lf 3522861))) (node (node (node (lf 335877) (lf 3408249) (lf 335877) (lf 335877)) (node (lf 3959791659) (lf 8053751854) (lf 3959791659) (lf 3959791659)) (node (lf 15638012103) (lf 7674728318260832927758) (lf 15638012103) (lf 15638012103)) (lf 16175194319)) (node (node (lf 9731956877) (lf 981883683739484212) (lf 9731956877) (lf 9731956877)) (node (lf 1080961228892078224) (lf 1080963973643943990) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8781587041621250719886) (lf 1153018271965249562) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 8121147447)) (node (node (lf 1270046982567772170) (lf 837764099294576684) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1515577) (lf 1144052852273938516) (lf 1515577) (lf 1515577)) (node (lf 121510733439179) (lf 6936768496512700645414) (lf 121510733439179) (lf 121510733439179)) (lf 3416479)) (node (node (lf 1318945) (lf 819749695819005996) (lf 1318945) (lf 1318945)) (node (lf 105015911309471) (lf 6789068428839538032652) (lf 105015911309471) (lf 105015911309471)) (node (lf 1908841) (lf 1153043562746331192) (lf 1908841) (lf 1908841)) (lf 3440955))) (node (node (node (lf 1646745) (lf 3473791) (lf 1646745) (lf 1646745)) (node (lf 33538124849165) (lf 139646433427502) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698537163) (lf 6789122476433113088020) (lf 14698537163) (lf 14698537163)) (lf 141303419347177)) (node (node (lf 5570256915) (lf 102260219002887) (lf 5570256915) (lf 5570256915)) (node (lf 12282388627) (lf 981886979388653626) (lf 12282388627) (lf 12282388627)) (node (lf 132505178595529) (lf 6789149504627947126816) (lf 132505178595529) (lf 132505178595529)) (lf 1040507)) (node (node (lf 10805797013) (lf 819754098831573044) (lf 10805797013) (lf 10805797013)) (node (lf 101716906541208) (lf 1144052852273938552) (lf 101716906541208) (lf 101716906541208)) (node (lf 6376054863) (lf 1153043561538371622) (lf 6376054863) (lf 6376054863)) (lf 3211535)) (node (node (lf 88253503491431971867082756) (lf 1035922479140995116) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4094042145) (lf 1153011673955860492) (lf 4094042145) (lf 4094042145)) (node (lf 1007725) (lf 1153043563148984382) (lf 1007725) (lf 1007725)) (lf 3342661)))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (node (lf 819747502366670982) (lf 819754091852234798) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13758931139) (lf 5903633721598635327502) (lf 13758931139) (lf 13758931139)) (lf 7584194637)) (node (node (lf 9887797121270329483268) (lf 981879285692973100) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8707709974640019669132) (lf 1035926877187506228) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132676) (lf 1153006177068728342) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 974931)) (node (node (lf 10256632912558071889926) (lf 1144027563976278094) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9002857885867424759956) (lf 1035941170838667342) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5704818709) (lf 990895282852429856) (lf 5704818709) (lf 5704818709)) (lf 9335178535360133824700)) (node (node (lf 990879889287708812) (lf 139648580960340) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 68723570860085) (lf 936839988602601510) (lf 68723570860085) (lf 68723570860085)) (node (lf 193520355377184) (lf 7674737344151785357360) (lf 193520355377184) (lf 193520355377184)) (lf 3227941))) (node (node (node (lf 1155205) (lf 3408241) (lf 1155205) (lf 1155205)) (node (lf 11342766245) (lf 102262634922030) (lf 11342766245) (lf 11342766245)) (node (lf 4899528773) (lf 990888684574605326) (lf 4899528773) (lf 4899528773)) (lf 7584211047)) (node (node (lf 927828394321764486) (lf 126452763508782) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3288719401) (lf 837769594302578742) (lf 3288719401) (lf 3288719401)) (node (lf 122609573945543) (lf 990895282181341206) (lf 122609573945543) (lf 122609573945543)) (lf 8121131093)) (node (node (lf 204821) (lf 126452763656294) (lf 204821) (lf 204821)) (node (lf 105015777091735) (lf 138546787303508) (lf 105015777091735) (lf 105015777091735)) (node (lf 991305) (lf 1153043561135718432) (lf 991305) (lf 991305)) (lf 9445881521099197104318)) (node (node (lf 105014032031887) (lf 1135001672419229740) (lf 105014032031887) (lf 105014032031887)) (node (lf 1135011022429913260) (lf 999902478013808700) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 108203214782563847118798886) (lf 8560136028093227171896) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309873))) (node (node (node (lf 335897) (lf 3219847) (lf 335897) (lf 335897)) (node (lf 3959775243) (lf 126450683002926) (lf 3959775243) (lf 3959775243)) (node (lf 5302231115) (lf 990906276760911886) (lf 5302231115) (lf 5302231115)) (lf 62129454063665)) (node (node (lf 10805715085) (lf 1144013269854748677) (lf 10805715085) (lf 10805715085)) (node (lf 3691421747) (lf 1035927977907241014) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 1153022670011826202) (lf 1712209) (lf 1712209)) (lf 7986798679)) (node (node (lf 12550660251) (lf 94568603893804) (lf 12550660251) (lf 12550660251)) (node (lf 8120639543) (lf 126451891093590) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956933029675162) (lf 6936804525309719674918) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3178761)) (node (node (lf 10805829777) (lf 8855274919476792344620) (lf 10805829777) (lf 10805829777)) (node (lf 105015844192414) (lf 1153003977374351372) (lf 105015844192414) (lf 105015844192414)) (node (lf 13282160193960348811304) (lf 1153029269363392572) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3350935))) (node (node (node (lf 1006739467) (lf 10604290094) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511147) (lf 819754093999734836) (lf 103915728511147) (lf 103915728511147)) (node (lf 1679437) (lf 1153012774004375572) (lf 1679437) (lf 1679437)) (lf 132507057660081)) (node (node (lf 14161191059) (lf 102262634921989) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 1135009369000951866) (lf 1482805) (lf 1482805)) (node (lf 1080978823360118984) (lf 7010555469509138186272) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 2089211)) (node (node (lf 10403094669) (lf 98966650404916) (lf 10403094669) (lf 10403094669)) (node (lf 34638576050203) (lf 846754801915494414) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451415) (lf 990893084902883376) (lf 69825364451415) (lf 69825364451415)) (lf 3195157)) (node (node (lf 99517413499043) (lf 1144008871808499756) (lf 99517413499043) (lf 99517413499043)) (node (lf 1441185969645944864) (lf 1153018271025725452) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1007727) (lf 990906280519008326) (lf 1007727) (lf 1007727)) (lf 3342663)))) (node (node (node (node (lf 1204363) (lf 3424615) (lf 1204363) (lf 1204363)) (node (lf 1035927981061849222) (lf 981883680853491758) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 47834058006599) (lf 6789122473134578204686) (lf 47834058006599) (lf 47834058006599)) (lf 7315497005)) (node (node (lf 7527046280383705464964) (lf 1144008872278605868) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941189349391) (lf 1144013269855010868) (lf 26941189349391) (lf 26941189349391)) (node (lf 1695823) (lf 7305631311597431685142) (lf 1695823) (lf 1695823)) (lf 679987)) (node (node (lf 6715326495144419672198) (lf 126452763508820) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 1035941170838683726) (lf 1499191) (lf 1499191)) (node (lf 6376054855) (lf 7674701306558673305632) (lf 6376054855) (lf 6376054855)) (lf 14093884496544902398014)) (node (node (lf 88521357615247) (lf 138549069316182) (lf 88521357615247) (lf 88521357615247)) (node (lf 8389107757) (lf 140749300326448) (lf 8389107757) (lf 8389107757)) (node (lf 15906709701) (lf 8191291214212866113584) (lf 15906709701) (lf 15906709701)) (lf 3211559))) (node (node (node (lf 122887) (lf 3539313) (lf 122887) (lf 122887)) (node (lf 11879653541) (lf 113255335444526) (lf 11879653541) (lf 11879653541)) (node (lf 5436416069) (lf 7674674275065304383502) (lf 5436416069) (lf 5436416069)) (lf 8523735143)) (node (node (lf 3288473615) (lf 9060679726) (lf 3288473615) (lf 3288473615)) (node (lf 62125695672337) (lf 927841586850152502) (lf 62125695672337) (lf 62125695672337)) (node (lf 122609573945487) (lf 990900779739562006) (lf 122609573945487) (lf 122609573945487)) (lf 7852433461)) (node (node (lf 10268893333) (lf 1144046255673950320) (lf 10268893333) (lf 10268893333)) (node (lf 105015642841239) (lf 1080990361923141716) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909905947) (lf 7674638258362913259556) (lf 52232909905947) (lf 52232909905947)) (lf 17249059068)) (node (node (lf 122606218043535) (lf 7527082324569524437036) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341883) (lf 936853182742134846) (lf 8523341883) (lf 8523341883)) (node (lf 135805324288167) (lf 1153025970560024632) (lf 135805324288167) (lf 135805324288167)) (lf 3408183))) (node (node (node (lf 1187973) (lf 3441021) (lf 1187973) (lf 1187973)) (node (lf 12550758563) (lf 139646433148974) (lf 12550758563) (lf 12550758563)) (node (lf 5302214667) (lf 1153043559927758862) (lf 5302214667) (lf 5302214667)) (lf 13577312605488242360368)) (node (node (lf 14027071633) (lf 1035927978779656246) (lf 14027071633) (lf 14027071633)) (node (lf 3959873587) (lf 918836586618650682) (lf 3959873587) (lf 3959873587)) (node (lf 7583965263) (lf 1153035864151556122) (lf 7583965263) (lf 7583965263)) (lf 17114783927)) (node (node (lf 12550627467) (lf 1135001674701570092) (lf 12550627467) (lf 12550627467)) (node (lf 94300641405253634983526424) (lf 139646433427542) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14832853197) (lf 7010609516003201613862) (lf 14832853197) (lf 14832853197)) (lf 3293449)) (node (node (lf 11208532131) (lf 918828887621337132) (lf 11208532131) (lf 11208532131)) (node (lf 4228358201) (lf 6493974566855176880140) (lf 4228358201) (lf 4228358201)) (node (lf 16175145191) (lf 999920076172542012) (lf 16175145191) (lf 16175145191)) (lf 3473729))) (node (node (node (lf 10403029131) (lf 10603905029) (lf 10403029131) (lf 10403029131)) (node (lf 97318390243469) (lf 9371765743541136310324) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124497688531386380) (lf 990893083023835156) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 141303419117745)) (node (node (lf 12013756563) (lf 927853682350473292) (lf 12013756563) (lf 12013756563)) (node (lf 64324987297813) (lf 9298140900131284402234) (lf 64324987297813) (lf 64324987297813)) (node (lf 1080978823360086160) (lf 8191147090228696973344) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 14020088513050675347516)) (node (node (lf 14832607387) (lf 1135006072748081204) (lf 14832607387) (lf 14832607387)) (node (lf 105015911276715) (lf 936830092997951508) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245034143) (lf 7010609521500759752752) (lf 122610245034143) (lf 122610245034143)) (lf 3162391)) (node (node (lf 6641602578041397330052) (lf 94566053756972) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13624713411) (lf 1153022669072302092) (lf 13624713411) (lf 13624713411)) (node (lf 811051) (lf 140752253927494) (lf 811051) (lf 811051)) (lf 3457359))))) (node (node (node (node (node (lf 155659) (lf 3391835) (lf 155659) (lf 155659)) (node (lf 88858040197222780681601030) (lf 9371927868729675431980) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 945866985711370435) (lf 1153029266142167052) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 1941675) (lf 1153043564356943952) (lf 1941675) (lf 1941675))) (node (node (lf 13624270987) (lf 819749699107340332) (lf 13624270987) (lf 13624270987)) (node (lf 103915460010125) (lf 9371783757939645825076) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 8191291198819703324692) (lf 114912724082829) (lf 114912724082829)) (lf 9445818464106941382832)) (node (node (lf 10182981044251920580612) (lf 1135019265209892940) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101716973740181) (lf 112155958083660) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107619411) (lf 7674674284960909033504) (lf 6107619411) (lf 6107619411)) (lf 141304224719069)) (node (node (lf 14832377997) (lf 102265185566778) (lf 14832377997) (lf 14832377997)) (node (lf 9224218816401005428890) (lf 828750299010629664) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 139652943790238) (lf 1153024870511509552) (lf 139652943790238) (lf 139652943790238)) (lf 3326231))) (node (node (node (lf 1597603) (lf 3309929) (lf 1597603) (lf 1597603)) (node (lf 7046766631) (lf 100061195714606) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821735768226848774) (lf 7674584203072756809742) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2072813)) (node (node (lf 9961593105863934074886) (lf 113258623778862) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 34637770711055) (lf 981883682867068980) (lf 34637770711055) (lf 34637770711055)) (node (lf 61029271330887) (lf 1153012774138593302) (lf 61029271330887) (lf 61029271330887)) (lf 2023635)) (node (node (lf 1253401) (lf 139646903238740) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 9371927887421373104206) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120885333) (lf 8191246169420499304480) (lf 8120885333) (lf 8120885333)) (lf 141304358887647)) (node (node (lf 122606352326807) (lf 810742494416715820) (lf 122606352326807) (lf 122606352326807)) (node (lf 12685107373) (lf 120958627897400) (lf 12685107373) (lf 12685107373)) (node (lf 134156258181316) (lf 1153049059767681072) (lf 134156258181316) (lf 134156258181316)) (lf 3375405))) (node (node (node (lf 1237127) (lf 3539315) (lf 1237127) (lf 1237127)) (node (lf 15637881001) (lf 1144027563506122798) (lf 15637881001) (lf 15637881001)) (node (lf 860233) (lf 7674701296663068655630) (lf 860233) (lf 860233)) (lf 7449731119)) (node (node (lf 3288604689) (lf 918833288956182580) (lf 3288604689) (lf 3288604689)) (node (lf 132503030833297) (lf 1144014369366638646) (lf 132503030833297) (lf 132503030833297)) (node (lf 131405532684431) (lf 6789122479731647971354) (lf 131405532684431) (lf 131405532684431)) (lf 8523817079)) (node (node (lf 12416458905) (lf 1144052852743716988) (lf 12416458905) (lf 12416458905)) (node (lf 9076653869361651925142) (lf 1144046255204073556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610379350227) (lf 7674701308757696561188) (lf 122610379350227) (lf 122610379350227)) (lf 3187075)) (node (node (lf 8191210140627843104918) (lf 810742498980167724) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823216705591) (lf 7674485122781442850828) (lf 69823216705591) (lf 69823216705591)) (node (lf 1071984270166769830) (lf 1153035866164822072) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3326265))) (node (node (node (lf 1384593) (lf 3383707) (lf 1384593) (lf 1384593)) (node (lf 33538393350181) (lf 126451891093550) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698520779) (lf 5903651739295679725588) (lf 14698520779) (lf 14698520779)) (lf 141303419363537)) (node (node (lf 1812127763) (lf 927843786745823290) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 102262635135034) (lf 12148170915) (lf 12148170915)) (node (lf 114912858317001) (lf 6936714450018637217824) (lf 114912858317001) (lf 114912858317001)) (lf 8121032761)) (node (node (lf 120409073868947) (lf 131951999451182) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717040857240) (lf 1135033558257041510) (lf 101717040857240) (lf 101717040857240)) (node (lf 6376087639) (lf 1153035864956862502) (lf 6376087639) (lf 6376087639)) (lf 3260685)) (node (node (lf 12013887651) (lf 9298086849239174463532) (lf 12013887651) (lf 12013887651)) (node (lf 4228259873) (lf 1153009474932572172) (lf 4228259873) (lf 4228259873)) (node (lf 1080992019110232232) (lf 1153035866567475262) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3227973)))) (node (node (node (node (lf 548899) (lf 3539291) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 9372026947921477763116) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953832472922519257092) (lf 1153049057351761932) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1126030764565676202)) (node (node (lf 9887797105876965343236) (lf 94563637493765) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8707709976289488486564) (lf 927840487338524724) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510062301325) (lf 5903651740395191353366) (lf 121510062301325) (lf 121510062301325)) (lf 958547)) (node (node (lf 12147957909) (lf 113257751363589) (lf 12147957909) (lf 12147957909)) (node (lf 103915996881045) (lf 9298194953222417596492) (lf 103915996881045) (lf 103915996881045)) (node (lf 14698569875) (lf 1153022670414479392) (lf 14698569875) (lf 14698569875)) (lf 9445872513900345131196)) (node (node (lf 14832607381) (lf 126454441230420) (lf 14832607381) (lf 14832607381)) (node (lf 4094124077) (lf 936838889090973732) (lf 4094124077) (lf 4094124077)) (node (lf 778273) (lf 1153025970023153712) (lf 778273) (lf 778273)) (lf 3277083))) (node (node (node (lf 172037) (lf 3457387) (lf 172037) (lf 172037)) (node (lf 3825606697) (lf 102260219002926) (lf 3825606697) (lf 3825606697)) (node (lf 1035941177416278150) (lf 1153012773601722382) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16980484269)) (node (node (lf 711647915559436422) (lf 5771739143) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 26941189365801) (lf 9372080995515052818484) (lf 26941189365801) (lf 26941189365801)) (node (lf 100949364644900102929465358) (lf 990893083158052886) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1126035163149123762)) (node (node (lf 204823) (lf 9060679766) (lf 204823) (lf 204823)) (node (lf 101717107957927) (lf 126450683002964) (lf 101717107957927) (lf 101717107957927)) (node (lf 696393) (lf 1153035864554209312) (lf 696393) (lf 696393)) (lf 9445881521099734106334)) (node (node (lf 87421577519247) (lf 981879282806931500) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100905971885) (lf 891816086956720188) (lf 139100905971885) (lf 139100905971885)) (node (lf 134156257886372) (lf 7674692312553558081592) (lf 134156257886372) (lf 134156257886372)) (lf 3359023))) (node (node (node (lf 204817) (lf 3424633) (lf 204817) (lf 204817)) (node (lf 3154468899) (lf 138546787287086) (lf 3154468899) (lf 3154468899)) (node (lf 14027399365) (lf 1153029266276384782) (lf 14027399365) (lf 14027399365)) (lf 17114718439)) (node (node (lf 10805715087) (lf 98964972961844) (lf 10805715087) (lf 10805715087)) (node (lf 131953275011216) (lf 100063611895862) (lf 131953275011216) (lf 131953275011216)) (node (lf 8781650092566125297806) (lf 6936804518712649908250) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8523800679)) (node (node (lf 1270064574753816586) (lf 918828892587393068) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 3825655861) (lf 119854821228630) (lf 3825655861) (lf 3825655861)) (node (lf 121510733373595) (lf 990888686185218086) (lf 121510733373595) (lf 121510733373595)) (lf 3514795)) (node (node (lf 270361) (lf 819749695953223724) (lf 270361) (lf 270361)) (node (lf 140200551866551) (lf 7674512144379207122956) (lf 140200551866551) (lf 140200551866551)) (node (lf 66528037642343) (lf 1153049060304551992) (lf 66528037642343) (lf 66528037642343)) (lf 3473723))) (node (node (node (lf 1646761) (lf 3506559) (lf 1646761) (lf 1646761)) (node (lf 90673421238059478307651620) (lf 7527091336166825705524) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893197963) (lf 7674566191972782178324) (lf 13893197963) (lf 13893197963)) (lf 132507057856721)) (node (node (lf 10134659219) (lf 102263507566650) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 1035930175722405946) (lf 12550824099) (lf 12550824099)) (node (lf 132505178595473) (lf 1153012774809681952) (lf 132505178595473) (lf 132505178595473)) (lf 1007707)) (node (node (lf 10805797005) (lf 837768497341087796) (lf 10805797005) (lf 10805797005)) (node (lf 1531963) (lf 138001326563388) (lf 1531963) (lf 1531963)) (node (lf 8523604055) (lf 6936804530807277813808) (lf 8523604055) (lf 8523604055)) (lf 3244303)) (node (node (lf 10773096719422698307588) (lf 1080958476085788716) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 3825606689) (lf 7674593209172499939340) (lf 3825606689) (lf 3825606689)) (node (lf 893003) (lf 1153049060707205182) (lf 893003) (lf 893003)) (lf 3162439)))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1335429) (lf 1335429)) (node (lf 1035920284480454790) (lf 927840484519739438) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758963909) (lf 1153003977508569102) (lf 13758963909) (lf 13758963909)) (lf 7584194605)) (node (node (lf 11610988683) (lf 1080958477495304236) (lf 11610988683) (lf 11610988683)) (node (lf 8707709976289488437388) (lf 1080962874132299828) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707800064226900869260) (lf 6493974572352735019030) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 974899)) (node (node (lf 10256777027746147745798) (lf 8926183508) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9002839869819446395028) (lf 113257751412814) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308434414017740820) (lf 8191201133424225517600) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2089087)) (node (node (lf 990895282853200020) (lf 119857371365462) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 68723570860077) (lf 846773493613166640) (lf 68723570860077) (lf 68723570860077)) (node (lf 843875) (lf 8191246178216592326704) (lf 843875) (lf 843875)) (lf 3260709))) (node (node (node (lf 1220741) (lf 3441009) (lf 1220741) (lf 1220741)) (node (lf 11879653543) (lf 1144016568389681198) (lf 11879653543) (lf 11879653543)) (node (lf 5436416071) (lf 8191147080333092323342) (lf 5436416071) (lf 5436416071)) (lf 8523751535)) (node (node (lf 1187857) (lf 131950321729582) (lf 1187857) (lf 1187857)) (node (lf 3288719377) (lf 9297996782744185028662) (lf 3288719377) (lf 3288719377)) (node (lf 131405666967751) (lf 1153024868766679062) (lf 131405666967751) (lf 131405666967751)) (lf 8121131061)) (node (node (lf 3825475609) (lf 126451891093511) (lf 3825475609) (lf 3825475609)) (node (lf 135802505339063) (lf 139646433149012) (lf 135802505339063) (lf 135802505339063)) (node (lf 991257) (lf 1153049058693939232) (lf 991257) (lf 991257)) (lf 9408965512754617893054)) (node (node (lf 122606218076303) (lf 1144008871808188460) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564735) (lf 1044938474623098940) (lf 1564735) (lf 1564735)) (node (lf 108203214782563297027211302) (lf 1153024871048380472) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3375413))) (node (node (node (lf 79791760605869320014184452) (lf 3375485) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11611234467) (lf 131948912230446) (lf 11611234467) (lf 11611234467)) (node (lf 6107537483) (lf 1153035863346249742) (lf 6107537483) (lf 6107537483)) (lf 13577312605488510992464)) (node (node (lf 11879456909) (lf 1144013269854748679) (lf 11879456909) (lf 11879456909)) (node (lf 3959857203) (lf 1135007169977974838) (lf 3959857203) (lf 3959857203)) (node (lf 44535523156041) (lf 1153024869035114522) (lf 44535523156041) (lf 44535523156041)) (lf 7986798647)) (node (node (lf 14698143899) (lf 981879287370694700) (lf 14698143899) (lf 14698143899)) (node (lf 66524279136281) (lf 1135033558256894038) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029609626) (lf 990893084231794726) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3211529)) (node (node (lf 88521290481808) (lf 837764096744439852) (lf 88521290481808) (lf 88521290481808)) (node (lf 139650796044470) (lf 8191048000041778364428) (lf 139650796044470) (lf 139650796044470)) (node (lf 13282196222757367775272) (lf 1153030368875036732) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3375425))) (node (node (node (lf 1812045835) (lf 98966650789940) (lf 1812045835) (lf 1812045835)) (node (lf 97318390292621) (lf 8043600170231632674868) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 7674638249566820237332) (lf 44535388872717) (lf 44535388872717)) (lf 141303419314385)) (node (node (lf 10403111059) (lf 102263507845178) (lf 10403111059) (lf 10403111059)) (node (lf 33538930286613) (lf 1144016568389910586) (lf 33538930286613) (lf 33538930286613)) (node (lf 941365585509941392) (lf 7305703374689027883040) (lf 941365585509941392) (lf 941365585509941392)) (lf 2056411)) (node (node (lf 12684845205) (lf 981883685417205812) (lf 12684845205) (lf 12684845205)) (node (lf 94905178124558541550665770) (lf 936826794463068174) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825364451407) (lf 8191183127821809025072) (lf 69825364451407) (lf 69825364451407)) (lf 3227925)) (node (node (lf 11611185315) (lf 981879282807259180) (lf 11611185315) (lf 11611185315)) (node (lf 1597507) (lf 7674674273965792755724) (lf 1597507) (lf 1597507)) (node (lf 909387) (lf 8560226107782356140102) (lf 909387) (lf 909387)) (lf 3391821)))) (node (node (node (node (lf 1335435) (lf 3457383) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 1080962874132037678) (lf 1384489) (lf 1384489)) (node (lf 56630687948871) (lf 7305631307199385174030) (lf 56630687948871) (lf 56630687948871)) (lf 1974509)) (node (node (lf 1171471) (lf 98964972404782) (lf 1171471) (lf 1171471)) (node (lf 34637904994343) (lf 981883680853770292) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523139599) (lf 1153009475603660822) (lf 44535523139599) (lf 44535523139599)) (lf 111830139851395718072385586)) (node (node (lf 711652314142883974) (lf 131950321729620) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638441930791) (lf 113257751429198) (lf 34638441930791) (lf 34638441930791)) (node (lf 6376054807) (lf 990896382364074016) (lf 6376054807) (lf 6376054807)) (lf 14093884496544365527102)) (node (node (lf 105014166282395) (lf 139648580960342) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570810925) (lf 140749300523056) (lf 68723570810925) (lf 68723570810925)) (node (lf 16443580613) (lf 1153035865627951152) (lf 16443580613) (lf 16443580613)) (lf 3227943))) (node (node (node (lf 188423) (lf 3359091) (lf 188423) (lf 188423)) (node (lf 12416524453) (lf 113255469662254) (lf 12416524453) (lf 12416524453)) (node (lf 598085) (lf 990893082621181966) (lf 598085) (lf 598085)) (lf 7449927759)) (node (node (lf 5435957263) (lf 138547391594542) (lf 5435957263) (lf 5435957263)) (node (lf 7583703081) (lf 100061330178102) (lf 7583703081) (lf 7583703081)) (node (lf 131405666967695) (lf 1153035863883120662) (lf 131405666967695) (lf 131405666967695)) (lf 2072821)) (node (node (lf 10805780631) (lf 138547391594616) (lf 10805780631) (lf 10805780631)) (node (lf 100617327796375) (lf 126451891093588) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696389844703002698) (lf 8191147092427720228900) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 141304291885296)) (node (node (lf 122608365592727) (lf 810742496564248620) (lf 122608365592727) (lf 122608365592727)) (node (lf 4228309039) (lf 5903597691702104670220) (lf 4228309039) (lf 4228309039)) (node (lf 128108608413863) (lf 1153029269094957112) (lf 128108608413863) (lf 128108608413863)) (lf 3424567))) (node (node (node (lf 1253509) (lf 3473789) (lf 1253509) (lf 1253509)) (node (lf 12550758539) (lf 1080983764853276718) (lf 12550758539) (lf 12550758539)) (node (lf 6107521091) (lf 1153049057485979662) (lf 6107521091) (lf 6107521091)) (lf 13577312604388730732592)) (node (node (lf 14027202705) (lf 1080963975053443126) (lf 14027202705) (lf 14027202705)) (node (lf 3959840803) (lf 9298077849736501100602) (lf 3959840803) (lf 3959840803)) (node (lf 5436465169) (lf 140752253567002) (lf 5436465169) (lf 5436465169)) (lf 16577781943)) (node (node (lf 14698111115) (lf 1144008873956327468) (lf 14698111115) (lf 14698111115)) (node (lf 101717107974313) (lf 1144052852273938518) (lf 101717107974313) (lf 101717107974313)) (node (lf 16980353243) (lf 990895283255083046) (lf 16980353243) (lf 16980353243)) (lf 3326217)) (node (node (lf 11476967587) (lf 918828890037256236) (lf 11476967587) (lf 11476967587)) (node (lf 4228358193) (lf 6789122472035066576908) (lf 4228358193) (lf 4228358193)) (node (lf 15638257833) (lf 140752253845564) (lf 15638257833) (lf 15638257833)) (lf 3522881))) (node (node (node (lf 11476770955) (lf 131951999623280) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577765) (lf 837768492375031860) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124496039062568972) (lf 8191183112428646236180) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 9445818464107210014928)) (node (node (lf 14161240211) (lf 112159112200268) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025198314593337380) (lf 1035930176930496570) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1080978823225868432) (lf 8560081971703559094304) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 1711436586065756220)) (node (node (lf 10805747853) (lf 1144013272002838580) (lf 10805747853) (lf 10805747853)) (node (lf 105015911211163) (lf 140754333892628) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202699612319) (lf 7674692308155511570480) (lf 140202699612319) (lf 140202699612319)) (lf 3211543)) (node (node (lf 1368103) (lf 1135001672419557420) (lf 1368103) (lf 1368103)) (node (lf 14161584323) (lf 8191201122429109239820) (lf 14161584323) (lf 14161584323)) (node (lf 614443) (lf 1153043563685855302) (lf 614443) (lf 614443)) (lf 3490127))))))
set_option maxRecDepth 524288 in
private def p25418 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29ac15c8b6a9e9b10b420186ae9e97346c2c98dda9e93346c6db83ef1b0d12c6258840108553d1e22a84d9095d3d166e683ef1a693d0e62582a11ac93d062b8856f16413cfe3268463099d3c8e32684e90d091f4e3e987e11e451c0e37587029e77165c32086d71e753cf61288f3987923ce279dc2050b693ce632288658dd6219237ec6eb0df91eae41d87aa9e6f351464182f91b6d3cd63df885c9e67116c7114f318f120532797c2511db51bfe37586fe9c5f09447174f2d84ea183a795c6490d0139b61e78f1290cb1bf473688648ffb20ec3fe4f2987860ef445147c98aea1c62381c7030f913aae3758eab0df93c9e16b82fe9e4b062424d4f2390e23aa2790cee11e353c2e01a80391e153c7e01b803905ca0e8c18c4f1d849a0e3c76d4f1b85aa0d3c1934f198c161a1278bc7b30f9d1ebe43387ae9e0b3c1402b4f1580ae3c1404a4f0b84b23c2a789c64b0e613c4632485c49e1f38ec3eb4f0d85d60d12785c3a705291d1e01e87468eb321243ac80569e130504038477d90a61df2781c1471e05210642d88410d3d1d6e3ad80568eeb21543ba4f0780ae0234782c7630ead2c9e07181169647159c2b4856b16452c6e58d8b530ada2c9a58dc56f0ae22c6a3dfc8510f7d210e42888430d3d1ee642d87b88ed7214c3b54ab7877a0f0455b476390aa1d8a781c0db00e13c061cb839511093bfe06e80709dfb1d8c42a877e9df7015c0f787930ead1d6e3ad810710621de277cc24305911e5642487949def1bd477ac6f907b1387e70f83f08df7388c35c85ef0df53bce20184289dbb1bdc2ab85550c123b72778c5590c1e143c286825b04ae00a2777c0dd03ae01b427e4eed82aa38ae1d38e2a9dd70bc417784689dd31f4c3f0880e9dcf1bd436d864f0e613b9637883c7102d3b2606d81d690333b2439847ff90321ffa771c7e10fa53b863e0881f9076207a73cc6f1078e39e2432c8650f921c6e376871b0d2e0dda76fce3b10ad3b7635387369db71bc41dc8e789db3141c2b3853e883f165c20f4ed78d9e18f438c4ed584860db2769c46309293b4622880709d9f1be470b83871c320bbc1788e9c9d9b18843a0478990a61e22734ce6900ad385e37c860d04ba097c70b4ecb8c4619fa764c6a9070120be31b87188c0320bc3004ec78c961cba74dc6f90d5a0bbc1788e9b0ab5216637c85550d5a0e223a6c74d10b13b1626d865a9d1b1bbc22b86191d193b0e0aa8eb69d8309641d3809b0525201643388048e3f1bb438f41698df2097c0b483869d7f190c38f4ebd8c961cd275dc85910b61f6240bc6d30e391d3e3a788169d7303dc0924eb59d6a2a8275bc6f905d60f341c14ea58c363a9438c4eb58a4a2a62759c6f907a21cda758c0ab05910b3e12282c885970b3c03382ca9d5f027c2674ead8c8a1bb436983cb0e3511be326860e88d711bc23580289d573a04754c6ed0d9e18f438d45b78b2e16da753c6b915311c1630c86b90e093a9674087009d471ce4398482b847608d42d447538ea620ac300482d8c020aa4416885b0f613a86300885710ce20aa406c74f10193a7e2bb845b0c861bb4345868f0e3213ec29f480790b6201a74ec4731d3711c4014446988d2119401444fb89f6201a74cc2bb0cb1207640e886a9d2f1b442bc87188ff320ec3fc4e958cb23a4e42c885b10691d1e3a3876b01453a4670e88329d1f18c472b4e8d90d21d3440388650ea6215c37d868f0a7d3a2e31b8e898dda1c6a743c2bb0cb53a1635f86270b513a0e3158e569d0339b4432481d90a2207273fc251055139f612582b305510d9e1b38600883f107c2db4e7b81360a5273cc2dd06ed39de2f885ff0cb60a742574e758c2639ce37586fa8e331bb438c4e7189ba196a737c8051cdb219c42b47b390761eca735c0ef0221085602482149cd320c43ad42ed85da1abc07d83468b770fec215431b809216ec10b431186221a9418d4e67809208dc10a4153866e0daa0a8c153000e0542079c0f501e61aba026c051009a01dc0464e6585ca0e02731ce6319e208cc67f4e63845e08c46864e618872110c6924e5f806e05140384e518b7e11347284e5d83ba07f472dc6c3062913062608401085139660f182609c27384c72c842f085a12d41fd84949cb3112422584949c2713047094e578df209643074e518092394272ac049047201c2729c4670c1d394610c80270859393e22584b509f93936025844d00e1392e37a86db0d5d1e4e42a87929c93051c0eb4e47809208dc10d47ef90a61fba381c75310ae1c0a722c6f30c4e1afc3874e4388a601c2720ce3d0e0638fe42b87530f9220fc1bb85fd0d3d38f62f585f10d3e0ddc42188510f9938ee43387c889f71d3443444f589ea01a427d4e3989b2115423e4e159c2a156a71bc78110921dba3efc6ed0c86116c38c86950a7d1d463a887de902738744094e358e0217c41bb4e338d76186c1cf86fc9c6321a43e5c85b0f9538be16b83769c5b11442f34e2b84b20e12714c2eb07b5389e376871d10d21d3440384570c3a389c34c853e9c4f1bb4322824b0e361804434836790b620b21b2c36700d60d92712c6b30c321bf2711c6ef0a0a14fa710c2b10c8a0f0c1f8871b1c3f1f5c70ec86710c9386e30d839d0e0138662ac86ad070d385e2ac8e158a1a143c0144e13880210c2708c6dd0e6d383e128824d1365) (q (ReplayFast.packedGroup 6 0x1c1e379804b1e9a38d43838494a03703441645019871e27fa4ddc39d07220e6c4dd48138e3e204c2ca50178c361c0280ac13f0245404e06780b4a0230414807c7750efd403636083a505ca1c3c30383869f970b547e5500b845a39a2804c6b30dfd401e35c8f5ea00b0e0c1c286a90c161cc2801c7670ef1400616b838d06f13ffe03282d088ff115c23f45399cd214e2401c6c70e3914e640185389ffb2d0c598853116b12d0e295852516853fee31783a90e1d3fe630c87009fef03dc08f4ff58d2a17dc29f4ff385aa0ca27f8c259074e0e027f7c86f10c21c7c38e85e90d1639ca7f6c6dd079e1cc27f5c60b07113fa617586ae9fab1b1c7ea4fe7872a21227f2c6b90dfd3f8e360870e9fc31b0c35745418a0a15027efc1fb06313f761d18e649fb70e8c7e44fd98e9a1bf27ebc46b0c1d3d9e3618f669fab39cc740871c9fa717ec29f4fd18b9a3cea08ec13d02393f3e0fd85a89f9b1b5c1028f3b1dc33b841934fcb8b2e1b5c4214fc985ca0e0a7e3c25f07093f162e685c49f87049475c80f907053f0635986b916853efe3ac876e9f7b1acc7814fbb8c1a0a4a7dcc4630b093ede11c821a9f6b17342d44fb385620fc27d8c14706d53ebe2908dfa9f5b019427f4fab85ca0c527b7c3a71edd3ea609f811c9f4f07ec31585ae9f4b05847674fa388ce3e127d0c62f07661c527cfc38f049a0dea7cec8010f993e6e12c83809f33119c2ae85589f2f0b943574f9586b20c027c9c8690e9a39ca7c8c5610e293e3e12085ae9f1b07d41474f8b87fe10627c4c6db0c9e1cba7c2c63101361262415c61b073a1bf22e4c5c30b92180c4158f8504293e1e74086fc9f0b07742d44f8387f610a27c0c23b04293dfe0a283629efb201c29f4f7b8d723c0a7bcc40d0faa015a7bbc6270d7e1c327bac81b1095105e31484170b4d3dce42088688ebf20343af4f598c4e3d62041c083015d3dc60a0811c9edf09641c34f6d848e179a7b5c3a3070d3da611387589ecf07ec1894f6590d2201c7114f639c7a38327b0ce6f0df93d7e30d86fc8df7201c3a686fa9ebb1d243b64f5b8efa1d2a7acc6bf0b4d3d5604180b09e2b1814386483f88ae20fa781c6191ce53bc673786fe9db3034c05a4ea58c5a15843864ea388ae14fa73ec45b0a7d39ee07b811c9cef115c2a14e6d848a179a72ec6510e5d132e30484ca9c7b1b9c6e64e3587f610b2711c4571c4538be0168f149c431bdc7784e1b8c8e39da70cc6eb1d4938563758e409c271bac71a4b27808a3d5237dc6eb0df5219e37b8e1490b700e472e45ed8bda38f242ac6ed1c41206637a881890a7012c70948518df238623efc5770fbd213e37a8e6c90931bc47174847807e2c9a422c2431e0520fe3778ed890771bac70d48398c7639f2418c6311cf5209637a8ea2902f1bb440b437b8de20dea082c02f020907be01881ee83e300c40f841ed806207b2207c033081d1036019840c882300cc2084091805a0242049c02d01250236016808c811f00b40474095805a025208bc03f022d046601f8118822b00fc08a4109805e0422050c03d0141029601e80a4814700f405140a9807a02a2053c03d014d082602082088417010410542078082081a107c041041d042e017810a882700cc209420d80820832083c02f020d108e0218422884b010c212442180861082213c043084d1c76376871c8b6b165c2da47a990b61ea23fbc85b0fed1d76433875c9037219c40d4011906200423f4c8310fd11e8641887a08f2f20c43cb476790621d9a3b8c8310ee11fce41887f28fcf212441247e190921f9a3cfc8490f3d1e0642487808eef21243bb47ad8fc21eb2300c83b0c0120a641d88389003214442747bb90a21eea3f6c85110011f563ea87ec904f1f5441447f58faa1fd2408c811104d1ed640887b48f4720443d1479990221e623a4c8550e911f9642a87e48f1721543c5474590a61d123cdc8530f351a7e423869e8ebf211434f475d907e1a7a02bc75f00ad1d5e3ae80568eab1d5c02b474b8eaa015a008c74b00211d263a480109d7f1bb475f43778de20dda1bcc6f106f11c0637587009c4b1bac71247218dda1c822a1c6ef0a8514fe377853e8a831bbc2a045458dde1512258c04b09613c4e37a8f129e7f13a479f4f238c463c8a760c6311d813bce0258ef29c571be47154eed8df23bb275ec6f51d793b1e37a8ec6863708dc18d4f57846a0852735c0371cd516ee02585ba9d73011c75c4e978c863a5a732c6f91cc9130602584c09ca308ec72842178092085a10cc04904310876024821c885b012c2164431809610c2215c04b085510a60258428885f012c21747338dea1cca398c6f50e611cd637a87348e5f1bd439747378dea1cda708c6f51c21086e024821a8aaf1bdc2ab45558dee15521c4c6f90711156e37b855a8aa71bdc2a945598dee1562388c6f30e2102ce02280b2823f011c08f4121808e0482092c0470249048e0238122816b011405a40af808a02ba058c0450161027601a809c822300dc088411d808e04720fec03903f9106601d841887031be41c043838df20e0a1c2c6f907090e1e37c83869c671bac71947158de61c52389c6f30e251c3e379870e8e1b1bcc3864bed84d6099c5f647458e8a00427aac0af010a021c3074f5380ae04143ba87569ea3173c1aa8dce9e9f369c3738d7a96d7) (ReplayFast.packedGroup 6 0x315c22380b90086089c7174df38b1a38126dfc65108c6409c2644cc59c0e303426e84e5012a382c3b287610312060c0b987770ed637846468ce3014a04d40728c5d020a033c17b8e491b9932fe5ec8a411c0e137451f8a3d8a4a28f263ac09318d715747d14c0f889a10ba603cf890d4e1434399843103520694603858d197e37e462b851f095228fa603ce071bfe331426e8521147d2f663288463099e2f460d4873494ab163470445d38126194c1658eef0a5b36942c68d9e81273e242e986511cba1cd435086a70dba024a273c4e70a6214ac4f444e793e214944fe40938ca6024c15c82bf05820aec06e865309ce13fc036806f08a60dac5e844e781ba194c27384630a5a179c03582410c52075c2d781a91c6a134a296c47501ba2f6403581d7033e40ac2968a5514b222bc4d685350a6e173c04d8e2f181d14b623a852b0a5a14a445d89b314c238bc04d856718192f667d88bd18fc214ac2928a4c8fc328a452a8f5114b1024e06e87e1012613fa3f0c06d00de114c225836b04360b446d38d991e9e354c6d285b30a3a2d52049c49d01ba11d4273846317b20b2c1688e471cda098c74786310136087c12183d5033e06a40d284d31c6a10b424d83f70306024c6278dbf1be6301c01e80b90276111c7174093812614942988515159e29645aa820518e9024e21f840d0fc61f843ea876b0eca1dec0498c1318d62f4405c9038812704d4083800701c6024c5ea4bd988ea368c2448d9317b23bec21f840d1e4a1f543bd4f259b46060c0b98c79199a04d482f4efb8a2a368c0c18c7897b30fdc1fc842d1b31174e06e865309ea276c27e806d089e174c39987350dba3bec1b5907517b23bbc6c78d8707ba35ea777c2b9057638f64d98b1d8a5626b22e9c0dd0ca613f4036844b08a63bbc4ed84f51f120f440cf81a9034a0f4c83a821b163a0ae42e9872f0d4e3e641b58a411c1a33146ff8e3d0a422962520cf250ace15b45204f2594a615a451f4b1d9b4e366461c8da51aa616cc28e84a91639174e32984f501ba13f42278efb20ea2f643048603089610cc2e9848f0e26155c80c8f250576368a2e9cefb17b218cc304860308ea126c2b0855d0ba640666f08cc51bfe148480c45d39e4a0aec6cc8c3919562fd409784a90172174a792c9ad0ace26ba77dc6090c0606147924bd98c12182c301809b1e4a0a4a4f3cc8913c70394823488d93c6223414949e3831238124f0c7d707e5174601885d11df5276e037806709f900167c4865301b200144ed807500f230045ec817d1815001606c80d300d211d43298bc9012a316c3b284890fc2313c2f38c5f088238bc002840e93b703640348475007a02843b7876d0ec602546058489180e00cc3ac84410bce303a446c1871c09174e6d185d30312060c0b98d8718f233341cc80e500ee413c08245d393c622344ed8e2f0ac2174c4f389e10d723a563098e94a0ef16446cf507581be13f4839c06f05a141c6309906f8d760e6c37e506d8c5e12463608714890f121c248860ea0d708ac018803f025a39a2834c79b04110c16066830481fb03f4357506781a612e4059506581c6041a831c105000e023219dc33b06621aba830c4890831417e0728106a0bb12d4214505b8efe41663ba8106a0af038c08387730efa211a82ac1f120a7082c3cd8790a09301d482450518ec61db2827d003011d413603284f6a01f04148078116814b01d40525049814641243b6504b81ce053c08b87810f1941263b1808ea08f01dc046814f0f121d82822c07b019a02c238dce1d1c761c6a821c6930d364106744903f9c620dda815c46d0afa156a74ace951ce53bde16a834f05fd3bd606d8e489da304ac81c80e70ede1e0408b4a8580763b424e4ca85071e27224ecc399071a2762182c07b0139054e77a864d09d2118c0a984cf0c46183c2648ef70d0611348158305010a38d42168497004e026c130470790021ba2182c04b08c61c1c1be8365060a1b0c3928f4ca057193427486231dee177434150298ad6294a80cd02907224062814caf5073a274a812c531166940862f48e88a03b1a5c1bb4ef78c9a13a42318153099e132431186790486034480d8ef50c1e407412b84971dee408473387250b8a409277bc64d09d2118c26490291c693bd637986f50e79054e31184e90c9a3bd4341815303823bda0a9c4e90c9a118c26684e90c9a188c77a868304861ca42318153205240ac1b55029866e0ccc788415384861ca4231873d0de6183c0a9806908920b2413b849682a7118c394873d048640a40a9902b80ca408277ac4630c4613a43268ef5099a11342ee902aa07b039c08a503b828a0c2c1b6503980f2028a77ac1c10e5213a431184630c9a3bd281bc64504a2219281ac145063140ce18e836a9deb3bd412381c10e52183c04280af07b601940668337065a0db424c86c30d5e151c2c34ef781a23bdc5935031866a048a80ec243203940be19a814106d540b68168a110722275a816c39d071e2c02383c085079a02bc0669026860b118c1b286c31c6a1b842d783050e0e1cf2815c4630e521cf435f902906ca38d437085af060a1c1a814c3372051054e1b5815320530cb438350279c6a125a812c24308c61bd439484cf203638d424b82770c1d408e036836a9c6b112471a502187ae395c164501f83b607b280ec2772035))) (q (q (ReplayFast.packedGroup 6 0x10c629804716f20d041a1833f0672312c17686af1882100c288811f07c6069c61c8733046e036c45d8f4d0862112c23684cf0c9a0b4245dc041185e010c62985bf18be1b9c4a283c31175315e0208c2f0086314c5bc85930b1e315c62e844b096a41742178025004e100c2e086af067e048403582149cd704f4735508d83ba07f2845c2ef04ba0e02844c5cb1f02170a843c629082a16ba6a1c63105292ffe5ff8d4304d2360a842c0d701be125a767c1610aba3b3a841c6750cd6183a840c047008a072a83ec1651d3641f283fd07b070d41f60b2907b07113a6e3568e9aa0f7183412e825f10cd41e61e78e10a0d31b4c744504f8c423f8e1d28fe2a04f3e1c38c46898a0e3ffa343c6890c061a1a811c13f023d154635685470aa2385c1c450199cde15127ffce731cde39f27f4c6510b023aca748c82b1d263a427c7c6dd1f1d3f3e01182149a3b33e468e83e31a0d3a6e2ad84731d351f2636887c89f47154476744ab88aa12aa7c7c6f91fd13d4677188711d113d3e39c870e9e8b0f047444f27847a0b22792ce890bf20dda289c7bb1086144c1804f0f857609ba77dc3591e4d3a6617583809d23185c74c4e8f8bba192433f4e6d9cfa38f640688610e0138361aa83b91e3a381e78783f09bff1bd436e82e30d5d37ce31b861509c6195a6dfc24d06ed359e0ee82148e0f1c1c4354d4981ba075a697ce1d1d1134a6174810d062933be35d83950df933a67488718998b05547b74cbf8c563f3a646c6b91ce531d6153820697a3048455cc0fb01f21aba51cc1a3015d25863018609092d22f6177825d070d1f860a082390f6b0ce41b447698efa04522e9c02d018a1d2a2e8c30d0221134636185ae89971fd43c3448d8a2a0fe42064487899613421eac64f0e6d0b0e3ab80938f6a0b0a048c3c307760efc55c40058126024469a800500da01bc1ea8da505720aec7a283e707da37b46f0836d06d60f4c1d6894887ab001403780690ca60b42002c093012234d400280a78b26381a002c093012234d40e881cf1f12194c0028da50e8e037c736847509fa383472e86dd1c8e35b42238a39044e01043298e2f090e3032002c093012234d40e881cf05720afc15d8f4507da194c7c48f6d1c1a378400286dd1f6e0d946b682f5061201046a481db03da17448348790812b10343ea87688123024c2c784e5012a0ae44b0858f17a2024c7c487e10ca2397439a86a105721f8432982bf0582174c27f846308ea127415d8d33091e12342448be71a4600b421f89db043622f46778e3d024e010472b874b0eaa0f543b58763014e02446128077036a332a4edcf8f0b4d22f62f3836b1a6e2f6437388bd117201c22e9c06701a6036464685e7184a2f9c69b8075005a174a3f0c653085e13f44ed80650bce0dac63a87e092c31b7472e873307a62582646c06700ca0dac5ec40058ca6397427e89db000a13d25e8c09317a2163c272496192c215b44b24bd98b1e343a5e8cbd10896114c04a82b901262f642c78c758a3a34a2603c06f20452f667c48a3f17b239725e8c45300de01b404a82b91f1215b44b28bd90e660f4c5e84bd980de01b436e8bd186d61f8204ac0930ca62f4404a849d1f12194c2178bd909fa037c0698d99095230e25ecc09509ba024c60340958126194c04a847509c62f445ec8c078b1e34ba5ecc7470ca92f46034806f05a219523a3c0df09fd02560498653012a163c3a34a41891e13fa3a3cd01090e13962c68d2e890f035c37a82cb05a241d413b806f0ca2121c27f409581263e243298095016e07442728d0117ce34bc05c8c2505a241d41228237048612e469b8cef1a1e2f6469440958126194c3a380950b1e2f9c5208c24951701ac7ff4a55822a00341034a4180ea028c3b68763012228e613182ca812b024c37a865301a20b2c1688243012a2ff45f383eb0b223004604828304ea41d425986510c1d0256068865305a208dc11e821f0596098c04980950eca163c6748cef0f2a22360ed81ee8e8f024c32ac58f1a0114b637384018a3e266a049ca3901263e24329840100d2019c05b80db01aa033c2f3852d14aa0ae415f82bb0caa38f46048c57005a01d42e98dc71f621b7439786030c1622322e9c03d088e1b9c09d8a590e9615b43a344019472024c7c48653148210045e88a8b0ba60b447368243046e29542c68df91b8e359c5ecc51d0dce16cc5aa4bd19be6194c0eb8e49031201ac2f382d114aa14b432a8ddb07d2371a200cf89085e10b4328802108021cd426781a9015d29060498a391be62f64329806d00de075c168818902e6174c3288e5d0e6a1a8435381a92056133c2b186050e1d174e049852d057228e46f981730312061c5208c070ab6181430682930ba52a2e3288bd109a128e65ec80931c0e382c2718653151614b415c8a3b0a5628e2545c0db05a206240c18243048a08f46f08311191a373470682f70dce2a2a5ecc0931f12194c2e9826318ea0ae429680db05a201ac10f8243048a08dc0eb8cbf047a37347068d6d17b2381c6a486e70276010426e84e503b617445944cbf8a5a036c32982d1046e0914037863104c611d47c48df3197e060c13b825b1b7e10bc52a80b30b1a322409a8dfe997f14b46f980db05a2062411e883098eb174c318826308ea024c7c48c75197e026c6628dbf148137fe6048df91ace) (ReplayFast.packedGroup 6 0x1ab41748e9d0ab5442e31d910a82b7458c0ad85550aae143c2398028a2c714342388552a2c3119c04d8631093545263669148a2bf00e4030803700be0dac1885035a06a0c4a201c027080645320f4c1f503d145760aa915b85ca3dba8acc62504b20a3a383c7071175455e31088250d421c3a8aac3910dfa215c71d83bd0da63b6c2fc8dbea277215c2fc913aa2a7096474c4fe7889a10a27c3c1570ab51eb63d688629b7f3e1c7444cef99de3b7c7f3439385ae0e4c6df515186a21b3437445458a1615127c9c6131f25102e098840aa19b10d486640ff825a03fa736c5691cd93d360258f4c9cf31b4c73c5143871a450a843c3ad210d443e309910ea217184c88550278d8e409a878c0e721e1167e2b5859e9f47151c7d150438be6410a42dc23510b5453e16e914ea29b193c8a6512f887244ba77fc0471dfd42f609990bca19302fc86450bf825e42fa851c2212145313e3128c4ea28f04c4083504981724122246c4390919444e31491468857113421544b7889a12da84cc3b12225086611d8218a03f088480f49238c4e248a7aac1b71ea917460a285d09d1f187c74740a581720292818c1412061211e0948846904b192c412484f8dba213a176c03d05d93e9e066909891970f4c46543d58db60f527c1c6c31f4d3d5e2248f828963112c2584f5183ba3d5a2ddc4490b7539e61e38f511cf1453e12683c706ed453636d9088a2970e3415c9142a0d30f3c74c4f939f2641a288fc2e9223d3bae2348eeb02b20e1a8a4c3550dd13bee35b8efaa28f158449151458e7239128a1c3bb1c0e430a8a0c3b30e2544fe77188630dfd44f60ea81d300e144ee71d8376882f178c20b50878d8607ec418908704b6095c01482e9021a0c6289cc4670aba155a89bc5e90be2410289ac8410f7a0c9a899c339024143de87b8418a263110c065874a885f112c25a842e835f06bc041512f8a3a1284210512d80de01b410a8023024144ae01f812f0eb110ae2df842aa25304ec3ac51278c4a1a0a892c76321f1448e1f78cac9c87034c05947c381b21f0a2dcc2451c85022e04580890c1d12de2dc84b70855448624590e0a23f0b9c014511d87f6418288dc4bd2233034c27b51178c9a118c311860e82cf059c01451158c32115c23d4eff827e3bfa7cbc6f91f2d38361c78e0c88d70b9c174846aa2271584248511181a22c9a887c2bb10564436749865aa2170ae432c5109889610aa71bd03901ce38da883c76b0efa028c0038114855718ec1555105879a3f6a468c62711a1440e438871ea04f1acc81351018c92170a87fc14f0f121dca82dc0e320b541960949064a1fb1d8c86d50fb8c3e16a23e1c48b01391da6035806703ad03fe1ae87690f8503f607f80fca1f301d405c808ea1ef18a42d4427984f2183a87ac3f921b143ce0ed8206a19301e486450f180ee00b4064812b007e1d2c3aa85910efa1e243b18115022e053c0a6909d011e141c78e8ee91d4543be19c836a98bf06f462f50e588964392876c4c503564112875c7f500ad43a623a808ea1cf194c27a4f058eca023c23a8418852f01dc0628f0521b90a361468607052d102e03a80530ec61dd4047840b020d439625c8428a1c7132c2124e379c6e045210cc5bf04314176225905c9fc30b8c7f050e187f6112420c50df891613da86ec0c508ee023a86dc077011d436621b8420a153091c038505b8252416c85450d784720d8a86ac0750172028a19bc61f0d010cb619b832d0d5d434e3288734a1a3091c1b650cf8026006c03850cd80860fe47bc40818262417a03fc07f0102183a865c2a70141423611a908ca193128c051475b805e1d6a863c4b3097e183a862c6510e6d430e1c683bb109143061e98214a0db1acc37e44c78da60f041a78e1f1d110ebe1d7906c8987130c263860e9fef06cc7fb50bf8a42045a85ec0e505f2041285dc031025e00fc223900aa17303ec08f50b7848e08fc2d44f55898a3d5282bc12920ad151607380e90ebe151285ac449098a3e0a721c0df1c8542ce019843f1cd141862279060a16301e40504ed181763b42857c23f205d42b617b8133020942ae09490a981c60452853c1cf0eb14296414880aa1470bec80f50a1819a01ec057509f807200d414a509d8182426e03b808ca06b0d9481a836a8217042c3aa50638eb21d543b2877520c5042e3ba810aa13301ec05950978f06045a84ac06700ca0db2849c06d00de0db2848c0b91cd1423e71d87b69e4304ac08b4cbf8156133a62fc4bd208931763e5837698af0d341f84c538dae0efc79d82051e41313e16282470d0130a622780d9091613fa520c0d914812de606c84f695db1ce4763494588a619ec06f84fc92470ecc468c6bf0e29056e0af815b0051232e32885811c2122ee31b86c71d1116963618cbe8b3f15bc57642ed807e305c17686c31cd6304c0208c2f11760ce462082ed0b4a14542cf8c4e8b4b232c17c8c290b42317c37389228b3f39ac60982ed0b3e169462f48bb8086314c0208c2f1ca2317c45d81210282310437389230a4a24b245dc2ed01de304c36185a585da010461787e118821b9c49188d10a2a0be462785a51851170623684ce85db315c612813f008230bc0218c5316f20bb445d85c117a122ee0208c2f0086314c45d802500460864037842c917704fc09042ed98ae309409f8041185e)) (q (ReplayFast.packedGroup 6 0x1c0c1bb50218c924922697c1fb23d517ae81085eb0be634bc73951a18c9e1b6c8d052138aba484a7e1c1b31f85497e1218e5e9f2318b47c845bd8d4216f28efc61f0bba477a875c3cb243d17262d390e10b91436687590d8a4bb1a84412525b840a1f343df8326a3bf477c2e3525982ae48e292bc1410241492630f9248a4ab114c27b4f938c6e3e4a929c2510ea546ae7728fd310d617cc4215007849a0e5c8038edf06ed3f8e1d28e650c0e3f8a8c8c45523213cee8d58f3a8c6b081431a50218dd62104421886910ba4082928c6430e313f4e377871910d63f4c434524f8e72213a820c3c90c8a0944820449187621242926c843101214fa387c6c107621c3a925d111099949262ee86808ea7191c22a8752a397116c8e547318dba1cc439986510b090a4e3058292a04f191481352478c3e169a922c625052140868108e72880f10542034f259c3a38ec792415f82be11cc2ad463d8c4a0a4a2dbc63d0b6d3ce61cb824d0c363ce28b0c55d22c1401e1cb9006a27f0e5489f52438dba48aa8bec1fd22f645f2058c0cf016149060b08f6ea47f378c3738db6a47b18342388473213e00a291dc55f075d16a635f85a8a47311b491c470d8c421ce438652398afa155a91bc3590d8e486a91ac2691ded48ce39c8f76a30f46748c351d98f9647641b352318aa605f42ad522b8e6648ac39b522f807200dc18c51558c364552916c6c10abe1c42900cebb240148ae3258742a45304f48b452278786487a766c3890d521cda416c5970c82081441647118e223b3438a5225901a388a6f8cc8b0a2a37c28f2d1e51edd3f4e42188071fa51a7e376869ea44744dc8aa522187563b0a743c6171d0d487e3228e88a43b1b7c788513982c244e2697cd2f10ad486e1cc88548bfb13ec73e4513877a1b1c376835905ae0e342fe851320871f34821469f8bfa1a7c4218ee3208721ac79245fd8bfa410a89fd13f109148666ea85151905485e30d839d1b7d44160aa9104a42b34cc6e583ef1b45484e04d8198a42308dc164520f82c23f6a906c57f23f541ce03490728e2718b42b083ab0e25482e0b08e16a4131b7439852078dba0f4c789518d8afe0f440b2918ca40b15fc901c1572271466e31184e9233548061ce91e6a3ff13a423184969f0b13a42318f84a3fb0eb412c8e57106207d477551fb87a63842808c0e3025240427adcf5b022d0ea61d48f9aa3f30ac48a1506984b241a22e1c64f0b85462615c9188a3ef0f4c1a25127a24e045a8fac58107a947ce15c863b0cb5467601d80390b5d461e8c3919ca3e30f448f051ef87a23bb28f6c5691e6547ae14691e9831a0c4268cc6e71a31479e1df8fb2a3cb05541ed51e382823b5204cc5a50cf202628f0c1551fb5477e87085a69c830e4437583b905ba1b6472051dd9c764762174c2e705d1476e88f86aea367140c8d951d98bfa1a6c1bb51d788da155a8eac7450ec1474e5b08d74a3a318a424b4f6b85ca3daa8e7cedf1055473622a8600a397191c3004fbfa07204dc7df51c9869e0c0250fc0490096172a4b3c60d05211e8610387a10f0525664b38958938b287c15889c494bf280c1588a5e92cf0ac44b351b788ae11f25b0d1b71b1520e65028b61040a20e28e3c1dd042d18d631a85cf0d9216d28e2c62b0b551206019802d0901470e1f183ef1a3d40468088114a38303940824517805e00cc28b51bf8b9e1b2437451bd8c5216aa8ddc2cb1b0141e617583cf1fd641e24c2c3cf13093efe2228fbea367165c8d951b9877629b28dbc3e519f50dee1dd825106f5449e0088782a16f19248934f678b2e18fc3004099875a1b0c7c185a503f63f7c7b390b708a20a3404c8e5e9df70e3477d51b58c5a4262703c38f1c0e0e4a8d9c6d5108546c63d98829055219640ff8fc4a35f07fc1a68344a35b094415c8e0706ed46ae2e685a483d30b9c0f451a98c9e1b6c2e245138d6a144a0f4c25703d10a56302860d0529469e15d8e0ca34b00e401a828ca3471f641f851a183fe17128cec4d1233a16a28cfcf830b4a3f841ff919d88a210628cdc46309314666012816a92bb26241c7895c9fbf1b0c7ef4e538c46394a8cbc06b00ca0b228cac0d70139464e0ba8294a32318743004ec58c723b127bac355040a3dd28c7c06700ca0daa8bbd17715560d3c56b517786aa45da83dd07b1d360e1a8c6c3890c16183439b86a70ab534166d48d7107da34128c5c24306d5462631d8658a30f07e4014518593b645ec20c43fd87fa1062534c3db0705283e2e681eb0b511ee63dc87d8936f29a44db8a0ea3034604556834f15b1460e304855a9037206c4194a6985760ac4534518186b20d5453e517f880a144242cc8590c1a155a4dbc2b9136d16f684685bd0b5145f62f385a8a2f7276c037845103fa16a274cc1550705261674c860b1c2125ae4c283bf12d53dd636486350b9e16d47ba86e884e3185c13851798dde1414420517786b229ea716c5a91c5a16ba8bac36b062d3df60aa8f7ca2e741ec74d8388a2e307ac2d649db8b5e276c0fe4f7d85d60f341c447c98d8e1b4459945758f92141c2ba8f7d10d145be3a98832a2db094416e82050f830c9c15487b30f813e3612b8f8ca2d7173432c507f82ca41fa8b4c0ef023d459e8188123027a0c528b2c6d31c3a38ec74485f91db5458e36386d315853a76233855685d3) (ReplayFast.packedGroup 6 0x136c7494f158abe3c52762c6d71d894a764359226a3bb0eec6c74e158de21bf442f885723ba4a7234dc6990d1a1a4c34d8e14a07f0e348204865a55e215a345c8650d161a4481f468b9d121a2c43252cb9dce085a964c6130df94b1e310870ea03b2034437880f1dc64072962c3c51e5e081478b82a886d3091c1b44fb58d863d4410a8239062520b6177825d07110c563618319062a08fc7d8470984960ac4416441f8c7e107a32cc7091f6a1962961c38f06ed49263298740a2771a7434a868f07220ef489b924922761bf2950c53125414b063618039006e0c5a95fc4eb197d3dae0aa8f6aa2eb1b0c0308039006e017c8ba52bd8e863e2254ac46315294aee2958ae2a573494c42b5183a3061cda388c71110bd4ade8f885671319494e3789252a56b077c1304495892a064424b52b38a622d32908c0d1242128fe3639227147d4ac608d8348a55f387475652ad8c9a1322955c3bd145d052e0a58abea54f4a9c38c52a98c6e191452552a78c8a258a40bc3c1102d40761de901ca54b19141e1871ea5473a0438f52a18a4a2d7280ec71f0e3a17e480e529f8a4a2d3a94ec25123954a6e2928af2a5333d84799529780da075a94ac1571f314a4e2928b5aa52318dc38f528f8a4a266a749ce931e054a2e282928a9cbb160472e528d89ba47ca945c5691ffd4a262bd9288a4031c6c42b8fe4a35f48044155037872240da76fc39106f63b7c83645b590ba200442f881f0d921ac435286a10b6a46bc374528988da156a943c3910dfd32363098c8c8ce319c430745b7808601042db4f319e621dca942cdcd1f6e35b2941ce811fc93b268cb8ec88aeb116c2ba4a478c7218ec523528190be20a48854fef9d1a3fbc38e880d0d2a1462749ce9323e542a622990a8a4ff0d6435b86e88aeb190c2ba527d85760caa93dc56f08c31b44417445f88be11848e7524389ba3a1a815c15720552bfe1e9924295df2bfc2958aeea4e71b1c38c484185aa1af442046fb8ad61c7c37d88689e8b1b4c7a246878d061a1c310873ca4d308dc0f1821494ab1e043cf8a54a4b701d40504ef798f214546c94d239a4614546394a0f8d6e1eec4008ef7141e454254ec5311539484e1f38dbca4171de40844ffb9ff61a948d551ff873236da8f2c58d1b5d1d7e377883f0a0e1d7a428c8510abe482a8e7c0110f1e05328d5d1e51fe13b2e274864d1d95455e28385731cf9445621f84432229450641487cea24f038c3ad50eb8b9a45422f8c3910be142668e78f1ca01f115c30050019d0a42342e245f18f961d3476d85f10df9394e37b8e529eb31b4493445b78d9e16da772c62323fd277639c915690a3157c1d58161070e1a944ee88509d8b0b7492d8f2e95db1a845764d2f8c5e45022e1c6db0b852a5627484c89527078c10e4a8d8c4e46724f5c5dd0b55277630287148e2320a4388488f9dbe3cba388c63909ba195a360c0792095171e20485cd1eb116a609480e3201d169e3e583af84a20dda195c6151d8907be0ab9212829707bc939814b1dca1b3487591ab0ade294a0f7d27302963b942b5856f1659052e2988a8d03de169c7c8886b0f7e0f1c16e86cd06aa21a43e58f1d075e0cac40387170e22157c4f5888f13ba14642b584570a8620fc28585090296449c4d545a790d61efc1e382dd0d9a0d54193832910d21f2c78e83af151a0cac438875110021eec35886c1229226fc2238227025e16a21d7ca8d0c5e169c91d9099075e1a3c35a8869100e2a242958519160d0ebe4358801151a169c1d787170c5e1c3c3a086cd03de171a544c52b1659171e2d285cd0cf21ba41a68d2e8b4f2a343178869100e07bc2d386b10d1e1ad435b8f910e2a2a242af8519152516a61c6900107e20fcc34f830101da031c3ad45a790d620048a485cd0f7e0f1c16e86cd06aa0c9c546862f0f7607bc38b86bf1c8a444c2d485a703d643843a092770a6217340ff85c7152a49e61028a18a4ef0e3417f5273951a07bc2af88d0951b49cc1c88a8ca4eb095c10a52738a6249c62958b34a4df1934266526d8d323a8a935c4e30c2a196a255c4d909553f5e3268fd68657010401f832aa39b18648e651ab8d9a1ad48d551518d6e4542893c6cd064e0ca4101812f224d46ae16e86f10ad614148d552318ae23afa7b2cf650e4117f693585770bf9477e32491dea29f111c3ac4e7986aa0ca20f7c1ef0a620e2c36682dd2082293c546c6cd0d66488a28cc56b1d4507be0f786b707160b7436690410a620ec450c41ef87160f1c16e86cd208620043df87bb151a0d448a8830105fe0ca4193822703b614ac73c8519108e1e143cc81ee9cf30e2c1e382dd0d9a410c5468351100245443dd82ff03d6173431085a88a330e2c36683c705ba1a7c298824d229e39e4771863710e23b9428c8b30951b0ec41c59231229e3b8c4388ee5151a14c42b58a92a4630ec429883b3137d2a361c586cd078e0b7434f85010a620ec41c5914f1dc621c4772856504c62a342369230951b2a344df824d0c8639e2935c6430aee1c8278ac5550aae1a8c78a52698c8615e43904a458c8a2912911c2dd078e488a933c6050c121a0213fc27304fe183a522c6431489171e32485c6a4cb18142ab5263827a04827f9c3511fe5498612c82c8a30f187c3619186a49344dc6df45eb8a0a17aa381c2510e0547ae31286808e07)))) (q (q (ReplayFast.packedGroup 6 0x1644568885052a222c43442958032194c2638059115a1c5c449889d08c101661e384c70d62006430985eb0d1616d414a805911110a5634584c70d6200643098637112a221c47582950716228c233846311e2230c47348a38032131c3588637052a0e2c964885f1052184c3458631006a00ec24b84d523e50a563188613006a00e401d828d052a0ab424b84d5221a39d244ac4c7078e1a2c2da80190c6e00ec46288c90792458437d88cc910f0e54057468b912a22a22f5c0190c2618dc2f588a3072e0934794868a8b5700e401d85aa8bd70f1c26386b10032184c31b803900760acc2da931b10be20a42d5c62922d616aa1e3c4c70d62221c1e385eb1e72239446c45eb878e221c26386b11146455445043c7910e131c358803b118e22a445188a111060b7436983c70bd6458445948c7910e006430988c710ee2362463c4c70d622392443c4c70d62006432988ad118e237447288868d631ac499048dd8032231c159824b098e184c31b8035007623941e1882b073a443c90b8eab10be135436288dd12c246c2472c01907963e4a463c0190ca6131c45686371152228444186b90da60f0490b48ad80ba00d401c80610c620964168829091171d348384877872202ba2dac0190c2618dc986838b015e23ac47b86b91e521b1c6df40af879202ba263c0190c6e131c3098039007621b443488290e9a323447f84e31e06195c3589310898f006493d88ad003249ec309891712021ae42718e928033241443b8619098e00e401d88c7003227ac30f85ab1116232449088a9112216bc2e6891d073e38cc36386451b7e0edc1e585b511b501667808f3c803321dc23a8059002a004c00c9186918f242c43b8619098e231c48f89eb206e1894472838b213e09641cd88c491cb131c4f5891f0c8a231c43b86191b7e1b1c47288f693d71aec464491f898e22a2463c3bd0c4a0f0c78588a290ef131c463891f120a21dc1e188a890ef21dc01c803b11921aec2d5888b1242173448e86c71d5221ac40083590dd1247e46384c71122242e1d6915e815f094405748c7898e231c361932111fd231e26388c7120b131c48f48c7806a00ec4648e3310ae387447f8ee512163a5c48b48c38d7215dc94c45138c3e222a263c4c70d72144c45083c311c21b1c90f886b1002230a289c8c71e52144c45c88f70c8a09441c892008a27144c986838b13d62412289c51313d60e6c1c888c48a27228c289889e93d71b1c7949283243d231e17588c7261a4b041d0838b069a3f9442b88631c3a1d444f588b911320f0c7d949eb8d8e489c48248c7912a0f0c46388571c3a487c363892b8da224aa463c6b9006a00e47bd882b1fca0e2c1cd88c7110a09646a149058a4e22b2472c6251e15131e26388958a6222e2445c039007627aa263c4c70d72488c4458ead10d21d347bd864507961b4c18e9217112a22148ba8888912b1ae49118895118e23941d0915e912b00ec8b0488b9d5a21a43a68f7b007638cc298890522c2226243bc6230c4a222a263cf611c461b4c35c83c1245e21dc45988cd0c8a0e6c90b84c7112a0ab41d391a490ef0f0436986b90bd60b4c16a889f10ee191490b8cc5110948be36986b9118a23c416a85ea9ec31b4c35c86c31c460f0478f88a311e219142f5921705a622241d6922e9e3f1b0c78f4e238d72488a643c6b90c323d847114c7198e2164c64353238a0a17f2990c039007618a42d752238da60e44911531f8ad6407428c5127807e449a98ec61f0b55230e01c803b11be187c2d584d10b9a230c3745313869a4c4a98dce330dfa0e5c462517585ca45d2417c695105d4c661e0835507e134fe1358d3e9cdb141c73653178c261c028afd30d22bd4c5646188cf069e2382461c35506b2230a633c51518cd4c4e17192c0a62317342d6530f8a62250a92dc0750172414492d489d8ade2272546c6bf15191f4e3e98392a61b1b0c171922ea12300b401e9090a617145482d50e3a1c6211a983c51f022d014e0278053260e045a984c3f908411e863d08114a60f1e0c3f98420a007400c86d5305887639a287ed0fd0ea94c0e072875aa603091c54244c98382132297fc67d0e854bf617a8e6aa5f7091c72f51278252449a894c43922514146828808ca5f3039c08b4a3980f628e297bc0770186023297ac07501194ba607292e8a5e70c7485552f18172496a977c1a303ad4bb60628754a5d7069c0914f5381c63d4a974c1310209288e1e08a22a2db1b5c32083c522d949ce0a29272955b06e41c34a9d953a2ab2973ca6d0a622942971d2e314254b961ac9142a5c714c44fa52e18476085a96fc13f25bd1d7e9508b368dab1b543af52df834a075a96ec6070c161a0296dc61b20d94b6669985931c094b5e15882bb116d4b561c88700a4e70c2c1b14dfb9c0631642518dfa9807190c9394a1f8c9e1b6c50f4bf7804a10a25f7cbef18062fdc199823904293c6e36983c11e35463615884c69ebb3d740514b4396862bc28c1c165231a1aa43569182a5a70fb41f38dd0823b03bc08e496993060f2c4b452d182c238aa967c1411fed34be3a08d2ea59b0ef41c94b5996862d62962c6510e861cd289ac2d50d7a0d3c89a51db8c824b127e3c397049a0f24057c6450d15020e05780831f8d410e3dd9042883f1b5420f469f8d861bdc23991da8a07140c368869ea55f) (q (ReplayFast.packedGroup 6 0x4e0098015116e18e42f58a8d117e1aec26d8019221e220a00cc015002622dc26d8639151a22fc30c85eb0532217c41480190cad0a6630c906e803300e401d85cd2389004e0098298802f12a46ca40138c3a092c1e78455003217ac00a8a8d0026136c49d86eb073e38cc42f88631ece1d4449983d5076e2d641ac92d707e1004e02e801500c20a6c16680630a2611d427c8013016617ac01a82fd056621341348017178d0bf630e824b00ba0054030829b059a191c22a80630a2611d427c85eb151a00dc01c8b9b18ee34f45cc82fd05f60d9c8c8883510be196c37e893a879f017400a806105360b3432380630a2611d427c85eb006e00e401d856509b20f3c00b829904960ac45cd8d9118ee34f45cc82fb2322217c23c42998536005454688970532226a23cc03900ba018c00a851308ea13e469e85eb006e31dc17e8019151a11e46cd86fd110215fc2b14017806e00d400b8039179e2fa45f882f905460a845f743cf80ba0054030829b059a191c22a80630a2611d427c8013016617ac5468037006a00e401d8c4d178e309c6088c33095e11e413482fb05fa1fec7ec889a8537136400a8a8d095a24ec30c85eb0d761bac323805d00c6144c23a84f90032004c059805f006e0184426887118222ddc17c8f03187a217c42b91cd24a60b441b188f318660f3c14d8c4690e312b400a8a8d127618642f586bb0dd60174031851308ea13e443f887105460a9443a875310ae3c0a43ac01500ba01841688b9890e30054546893b0c3200642f58cef23de23ca426c015151a24ec30c85eb0d761bac323805d00c6144c23a84f90032004c0598039171e309c43f8f0310be215c8e69253054a23cc1e88d46895b017403180150a2611d427c8019002602cc54680170072018426d8299095a2e3c5c88c27110221346a390c11a720b441508d3c909b185415182a506561d4c41944ad802a12b402e803700c20b4415c8c76895b17ac00a805d00c20be425682d1057235ca256c05f00c20db214cc6150bd61bac35d8e7309b61854323845500ba018c00a851308ea13e400c8013016617ac00b806110be215c3fe88290cb6195c2e6884d095a2ddc20d87530b860a6410b8c2a909b136c30a8037002e00e403082a3053a0a843a98b95177a2df45c7821506660be45d245e78c1a125a00cc019002a24f428989150bd62a344a386130d7623042f392af1211144e2898019261e249a2f3c0190bd623045468947002a24f4838885f105216d488545138bce21d428982b91099179e4268513151a179c15c88be8bcf232c2c08871109a19442f586130bce22e4470888511ed179e00a8039007601840318eb30d421b6c2f385ac910b0f1467748718bd61adc4268513151a005c03082b906b222fc838885d100246fc45a88751196085445090eb2351213628982ad002a00d401c884d25ae225c14688710bd60054546893b0d7644fc45b484d802a22dc1df884c90e30e9c47945138bd60054546805f00ba01841688513117e24ec43888cb06c6238c1a783bf1ae20f448a588fa90e32a342898880909b237c465887e8a2717ac02e8061002a0b44546805f06da144c364c5ab16b1144e030805f06da17ac02e801505a22a3428988b90b570d642d545138bd641c442b8e3b00c2017c1b6805d002a0b4454690c30a2616ae3a18d7a8a2719442f58015151a0d6498a88f70e863fb200ac015119e16ac00ac0150a2617344384513951a00644a3839b12860d6435d851300322a344a1894712721b24374884d0e9a1bfa438c03900764c7200ac0390076005498e4855877633ba1a2c6dd079e3c3200ac06100be0db442480150b9a22e435d8017007200ec030861f0a2616bc10b89350d421a9462988e1068a0edc1e7913f11ed005601c803b263a187c29888a90b9a14c402f8015002e00e401d80610a2616bc48e821710aa1a843528c53023e0d2446d48558b9a005c01c803b00c2085c2d7891d0d421a9462991f711b52126546893f151a14ac49844c785ae430c8479276852b361c5fa826d1a81016612891da80332a3400c805912761a2c15c84c7003224fc424829511361b1c00c805912761a2c3229237244e234c43686c310521ac214ac019127e017c03091a5052a23ec1d088d306da0d646bd484980b2017403082d08d6300e401d919d0b5a18448b544c780b21c5c39d43c785ae410202cc0590d16006415883c7098e1b1c91388710ea22a34469915f07164c6442a931311c5131e1e38019127e233c1d8915e878f1a2c02c923700322a3449f40598d16006402c83c70c42131c358909f04b223dc477852711d51ac644c85311121131e02c868b22be131c442889905ae1b1c81f44c780b246948af84c70bd7233c2d5c5311191131e156868b05ae450c1c68359125641021e3c89b127e469431282ad213e457c12c88d325ca23ea02cc01900b2226c49f862507161a2c00c803500721b1c14a88fb04b20e8414888d30786489c15683591c3d0a56363838b0d16006482082d7075a234a02cc3b311321a2c1e183b1110a0e2c363922710d21f2c42483ab1111006600c86530c6e131c02c88ad052a0f1c44f88831c66217c4148613057616aa1e3c6c326410a561e38059052a0e8c9864295898e1ac400c8637052a0acc74a85b58b9a118601c803b23790a5600c8653098e) (ReplayFast.packedGroup 6 0x99c1368bf2934734fc5f549a193720f2c4d34993932626842b3899e932715bc2b589968b5f1b4c19341e183c216ba4c7cb2316350bce012802705e52576402883e8bdf17bc347853e8b8319342e0494d8d664a1a4a3c5052269250e16b838d06ed004e23880128e6315f446945d987821b4c1c882dd0e6244dc42b92d48a071af416b8502801f16cc2ec88210fde1e6c211800f041524fe0368fac927b186471e883e927707240e581d3024124e625a8582926b09a484e49338ab203d4088493180ee0532495c237067244b400a49278f420c4c1738214924302e484d491f805a030c734491d819e3d5248bc0c521b524561c388bd05e223622fbc55f1f4117ce2fb85f32499025686e84770129244e073814e82b701240ee815a921b24142b592248e3f15ac482871d0e3e20347fa47a185c60c4a004c22314aa1dbc050800700121e82485c1a72451242607393068e4308f418945fb8da62414406856b0dda141429f85f70bf61c844208868920f112c25c9118920b15ac43788030e3e1c74368864514b1240e1d5856291fb0eec47e490188ae406478148fd872238523afc75f11fa159432791fb0ace23fe4cd8531131923f63af856911fa232c4d18531131d23f6594853116290dee1dd839106f523ee11a91c691ef1d0438748f3a1aa01d4828475f8ad6159c3af48f189de32fa2f0c07f0139084610885e1243923be22984fe893f159c52e43a18742456c12c82e51fbe18ac0fd919286f71a6c12886eb0c2618ec15c870110be215c43187b31052180471d875105560aa48f9918906f60fd41f880bf093e089c7df44cd88c642140688e35099923ae377900e91cf08fc1b148e587220ef474488690f961d3437f86911c250c0e018802f060520761dd91ac8bfb0f042fe47ed8796207228bce6f22ad0c0e3f687bb0a2e1a74181447f805a00cc30c847e91c71ae42f548e181ce053234fd0a305f61e5c3bc81048027004c34f48df802644f246ec01322e5236e0098fa490a3004c42848d980263f5a469c01320f9233e009907a919b004c8fe415b8026056a174c01305d12326009907e918f004c77f48c580263baa235c01308d5230e00990869183004c88f48bf80263b3a2dcc0130b71154600985509173004c74d48b780263e8a422c013108922d60098e169167004c7104469802611a2433c01310cd22b60098e549153004c7264029802600a2038c01300e12076102881c914f30041348d448d57192c1ed42ef80261aac17882ef04b23f5a40ec41f103a3d62452d2a32591228e09681148d13159c34448a1808644a244fc56b1fdd22763668e7882cf1ae494540898112059a44dc463257d0f161e28ec4820b04a4082489981ca42b244bc435261122561ce92da912708848794891817642c2445c3d12305222631b8a46910f1b0c7d548858d863e5a441c6c31a5122063618dfe86271b0c18943198d860c6204cc61f013121fe36191668a8b1bbc2a2487585ae49da439c531151121c635d913e90cb181491e484d8dde472a424c6171e1d1fee8e18b608e0f1b1c383473187824592388c0332199041607181048dfb16fc7a646c986723dc2358c12901c6148c00590968d1725741c8839d1299184668d83e51b6d17ae4328f028b6b0eac46845ad9a5a308c2518d2682cf004c12e8166862f1b0c18b45ab80f202ec3b9876b0f1240e42d3c569029d14ce2998531251d14ce4c6852b1325144e3618e6a89f3050485c833b0245136e2f08f2a89a309ac97b44af802642a2256c02d21f9002e3b887f30146002c210447984720514183836288c300b40628756879f00b405c874a873f1cc42c342fd808614cc29290d8856f1acc35c8b3885671acc35d8ea68537030486d429990021efc366835122a20c9c2e691a083db0a8c1508d6280c730d4616829f189101860308d2107c6343a030c3ef2425017e21f840c80bb00c4805403b8a624a6a01cc12f022d00de2f78700806b307467682a119e100ae0c08177038500661538c75001202a200ac013008e3c22009c68b00560054009801912162222015c0131216006444c8035003221cc0154035802600e401d861109a100ae42486b307760e44128801900260bd401b8035005600e48368edf10ba215c431805d100238ec3a882b7056a0ddc169869705be0b84960834d07e61ba422381391cd21d5c3aa87790f321d8c08281ed213a2f2a02ec01310ae218c71d875106ee0fc4169834d2581006602e83bb0031017601c803b00261b0c268861f056221241ce861b002a23cc31d86b1106a1d343804019807200ec00984d10c3e0ac4424839d0c36006402e90990dfa237c43182e30ea2315c960405d807200ec00984d10c3e3f044244019807200ec00986c30b5a17341588849073a18ec3588e91106a1a442d340159e3e004e54680130032173400a8461120d005600a80130a2617ac02e88a5120623f4838861310be20a4946405d8b6a006602e8061002a0b4400985eb151a017c00c890300c6225c96b836d0d91006600c805d00c2005416885eb151a017c15c829906da16ac49f406380ba018400a82d10a2600d401c803b00c618c4148860d09fa125a14cd28120e1006600a85130bd62a3445f88b7114e184c38890708027144c00988a7002a243431d8a8d122618642f590710572217c41484e30cb5))) (q (q (ReplayFast.packedGroup 6 0x25e04b873d25b1025e70980970e7a34cc1f683eb1b46372c06f8ef89a5734ac2c78e029a5734c42c68d2a89e313cc27880708a1b01b482643d98cce39ca0e7c3d70385025e49c88db1c2624e429d83d90e7a3a4c74a81b9037e07042be809708ce4b640cc8b79089634cc66f8cc318b637f40e7850c812f025c74a450d8a421b0204bc57d0c4a1bdc0ab819903de156445980970a1e143430580291a66164c702908316f23e34849921487b31cf41ec8e929d2f095c0144e038b26380a74acd330b1e382a749cd331d230f846f54cf599ea0f7c1ee8cf099eb34141f48cf49cf334a40e24e738ce639be06c85e0927324e4709c73d1bbd24e639e8d3307c2164c2c78deb1c0a382c49c85870b0637f40dc81bf0382127466185211c2531b63338c6c88df18942374d3b8c0a18243424d258c9a13a49258f229a1308c411482231a751fee3fd8d251a112d862b58b6090070e4c718880296c314145b04c6d8ce6183a0b5c16b191203dc6364e598c9a134a72ac35506b229c2726d2b316d91ad635b86b5153538f677191029c5f372c1f28dea858b0b1416380709c47430c77491ec8bdf1c042f786fe8bfb1b4c2fe46ed8dda1b3c7b98ed69c4312143424037a2760ef42b5871f203a21a429f874d006d387e71d8e1787760eba3efce9f0dfe215c4028e1d0fbd17ee1e085fa9c2b21a438f4e1398b6330c66f8ed11a65307e25284a1183d3826309910d262d30be7a1829f054630ba700c3f9086a1092005c84700161e0a6ffc0e71e4137e613183b4914b18dc4524ba5974a3f0a6c5cfb71b1523c632688f0921304e44844df581b63c9a181c6bd06050f3e01e83ce9b7f021472c488d84422232203c465080d2a563268a94911715fc4454db98c7646c232cc6bf0cb112b606084ac8e130efc38448cd8c622332462c60d1189365606e84fc984f363c65583211af506c60d8806180c2309a489c07912253646062900297b70ae415d89ac978b02ec0608bc484cf099c1358bda9b173d4410e82e7062533a6674865a98ab31546fa40cb817e032c61c491f8876247a5dfc0c3018a367a399c7330e6a1aa47f5465f977e197a6c4c131025631926bcc563032931562548c5483bf077c3074d6387d636f26acc0bb01822f22201c4030a2135562338fb89a9f353c6d34bbf818e2efa6a8c12b026e32c26a7cd530b663662148d2751ea20a426a5c325064636f26a3ccb9194e0c7c6584d43869e450a61ac3eb1b952fce5f98c349a730ae415541ed9e2e39fa031c1ed00c634e46c5409d8ca61d0a004c12d001101f603e809c8bcf181c2f34d3f81660712619c54b0ac507962e5914d03ca392a00bc017186534f61f18cf29a730a9c6a74d3784ae219a696c8c11cb534a6077926280130c8c0044d2785ce0c5a64ec043007e3272692d1d30ff60f9c6dd4d1d818a38ba677c2831e5907b60f6806299db09dc142860e998b047c8fd8120997f4254440918e8c0718147dd42938c060a4a65dc34f157930ae318849892cf0aec15c89a6851332b46d483251aa909e61448278853b18144b342819a3a30ac1f783e71b710996132829d24b5065e0ca8281032d30866968c2109523492648c131260505ae00f816a93b7189c4ed4bf197e23242650c043007e32ea5f8c0c717e132465f880cb01862f8a5e5c02f006200b45e54c898042466263bc321064a355a0b5c02302d5014e29180e700a531b6045802898af05740144c538f2607c260ac03f18293136024823700e13126067813f25dd311e35390c4814f163c0534c15807a3052085c02f021530f60248070986b3404616cd8707d635ea60dcc1b1c1210ec6fc4c1b888a10dc7004bf1983603040648bf098372f740628cf88cbf197c60d80b917b930ae6b983e51b11011602280cd00e12f0611e8243062d1f0e22787c28cbf030405d8bc08cbb197c2f4865c956b0efc1dd8ab4984f35ec68083e51b1d26be15d82b9135d1f0e06c87c297ff0aec15c89b297e70ab47a483ed07d2343a5f7c04b089201c25e9c23f063124d65e98ca1126a32425f6c14122652fae15d82b912912efe05e80c3177d2a361358a8c97d309ac97a47c3a19e1f0a5e7cd3707da378a5e3c04326092ef605e80c317852e960d88eb8973700cc7bc4297887a0a5a04ac43d07f20252047c0c50e961d643b5876521aa13640474b999a1633f41f48d16972b2e545cc8231044635625cccb951a96089c6bc4b95844a08cc1178d509723356c1118d7a971f0cd492b4b05834a408a213c521217e132c213483995a62d6441c8a608b5f2d6427184dd16090d461a882050b5d0d5e1ab812f0651002615080088d6312a43584b7d9872128c6cc48a7845608bc6a04295852a2fb44534b778de2094431d916f23e52d862f98fd28d1f186c12586eb08b6191c5b086011016217c73e868f10552d8634c868d1ffd2ca622784fe96470aec4d545c78c2a20a43fc847b0b8e195a58dc14701ba12ba58ac61b1f8d0d9e37784e308ae196c41a880724da0d9a0efc1df03f92ae609a8139027631b224bc5630a2245fc0c683ff092d2a3601790629513036422790de940f038c7904a019572408a4fbca010ad615bc4fb4a01940e159c5004a5d8b26337252ac5931911291e68785931b8d0bce024823b00e107861799185083207824f5c5070a0a27a24d1cbff1346) (ReplayFast.packedGroup 6 0x301c7b6457992aa15e44a848f39e5a2a8243fce6718a921662b28c1e8d6b0e344f045598c8a32d2275c55910b10d4616a835081f303e443f44dba4d2136a24bc0df1a59120e05c88f2806f0e4401b42ef8c4a0bba23cc6b30d690cbe19784788797120c755408f807a023a0f0c6a503c10bf621b82fc86af1b341ab43678c2a0d9a07ac0f5092d0d461e58350852f00bc14b44cd89d613322fac6f9122917ce2fa85f2884f10e4213400f8876003a76cc247207539562bf85329c9f090c81d49d98f0642fa4e4c1bf206126ee4dd89d9139138f613e8f26839f3e9c0e74e218c423d3a6a3c53116152bae5758d3b87860ef4652ca2f0a6228d2575ce3d0a6229441dd8aea9943119c6524beba55629424accbeb12b132762c98de68ce332842c98c9c8ccb199433843219a8e0c8469d4d5f8dea192c693c6231c42183a130d2b51a4e098226dc60703c6136a5c8cd5f1625260e77f8b9092f7260c4b6835512f5384e25e8ed88e1b497438648d981ba393a00dc01f0036007412d88d89ba7112c5bc4d4b9aca352c65c4cef8cd233ba6e4c44f09ed2de62478b789ad73b942318e351a491626325864d0b11357696e92449ab3089c5e34d3b864a356a659c6031b792ab60df806087032ab41c0431fa302277c54793230c050a2618f828919660c8c6ae4d179ab23bac5f349d193a2275c4d98059141530be6178d8f1aa60a9c61c44db89b6085265dc6071e31329669d925524cd136e26d821c8013330c6b58dcb1b46002462d431f85120c8418f8ca498c316fc9704c559f0242dc10e4bcd805e00b45e646cf8d8e1b4c3674c51805e1d625ffc447087e374a4e2c9c51a2d0a2e09c8c6084f709ec145860e95332ffc5ac46039b92180c54c4a2b942a0d6451546cf8d9e2b52610cc2118a92a3e5478e551975308625084a518a1307e60f8c2098c304d40978c609b2b1b9c67f4d138272384a4e3c9bf0a62271a261c0b304c2130a618c4a5094230c25f0c41512c11cfe5f0873f19e5288e1de8a22949f14c45274b458a622d1261dc043007a30ea4e2c58f0b1a344a4b3c967138913f622584fc8c070d54539429384b218bc14986030c1d2a8653a835515412a3e72a8a8e8c53113c6ca41df848218a40ef4dc9869e0d645614dc39b9216346e14f398b024b12796c34f06b22b3a767c6d70c823cb271ed1b916053766403883e9b030f0c1e08a1493c31b1c1ac82d7077a3c944f04d5f8a4a3b3a68bcdd90b26345a65ac3c91c7a0eba1d4c3d11fd21aa41d448d3879a234a621c1a71e710d2e6218cb51b6236040048d5e868f0d2c1a3909311593d0e15889fa9e7b0b3c33f4f398346133a553c5cf06aa0efc7ba86911f9923ae2cb864111d529de013842c93bf277c53b8355154d3c7e3688f1e9e5b08141df82d5069e1f02555c6b30d762a8220fcb5b15562cac5358b6715ae45dc20f4b3f8562092c13749df86b22cfa464d01720123fe44ef48b982ca22e44644f1f8da63c7a596cb2d1e5714c45a74b3f954e0d3c56949ed967e469c4f646ed8b2e1bb2304d14123e5121e243844d0c113ca68128b5a9a7309441dd8d388a370ee428d4f2182822f42511c3c314453c7e3638ace8a371acc28d4c0398063c3e74090089e1b1b1c90f4f0b855a47aa720c7cf1c2d146e16e851a8297052c599451b9c8217c428d87bd1139107e16a841e903b0b741aa881c997b147c28e8cbc9dc33b9471a8a9485330b5414c441f8db208141df8ee1083d206e40d86569e1315941db88d382ca42044694d83996e147c6f04d11903e3f42308c6111ba12e666888b98801302f400446098c0a182433f4d119a2236cc1f78d8296272c4c2988b1e9e0302e471b4eff844a08bc6a94eeb9ab202e46124df9805a39a43aa87790ec6470484d82f51bf1003e113800e93070d641a789828ab315442ac4edf9dbe14c49494edfa4e22d22767cb170a562c4a6dac22f046236d20fec23f03f93b1629589d2960f0494583406580da019427e4d2d8cfa2ca2585d2bb15cd2c1e5838531161524e649c897d8a621494550493992722a424b7c97d07220e6c4b74c89910e3224696436d861a0db252eca5d199513965f385931811029e05384e49d5b0e3c84d4eab889e0ff21bec07700f22f22080c8bd06fa097c08080289d5319d4335911099c7332c2c78ce28d07181430486829aef037472443378c9a0cda69ec45105e534461f683eb1aed19ee06f867b11dd13962728d34867b039487f91c0824b14ac2928b0881f303e419e812499eb33d46888d3d1a053a9e9698d8707c2363a74fcde107da369269bc6f708da34dc2374e9b8642228a749c2e91cb539ce645905b1985397e60e80b917bd384e0978e12967321cc59c4e1382763262701c4ed09de397a67dcda10b1e33ea68fcde90b1e347a6fec53116b92cd6298899a96332c64298852514b12c66526852b14911fb658c87ed149d07ce0f983128fdb2cd456287ed16812d4e3598fd4812f234404b4b3b967614945a94af795ee14945754ddd82ae1562673d0c31499262629289398a562a6239fc26919cd1a2e9508b370a5607be2928b4a812f24e446d80970e7e377c96c8e95127207bc345857d131107be04b873f25b23a5449c81ef0a65262669983ed20ea368a4bec989071a25f20f7c57d03de13d2698c15723ad345668a858f1bb9)) (q (ReplayFast.packedGroup 6 0x1f400c8cab025a0d3410f819d033e068461c8c271b4a02e41e784a9220d04ce0298bf508ea3664021807d043e04dc06081331b3e12246c984350e2212b466681791ded04ce6cc8043086e12b42e98ccd0ed604cc86a85910cd230e2099cd9916fa1284334405388ea366403e848f0926367c6c9805302663402029cd9907f201f400c8cab025a0cdc13d80cb035606746d2805319990cde6cc8b7d094206ac6d24133826e0324099827b808610f4019821f0e961fbc388852521e904ce24e8fa716f901f66bd81331a0201f408cc5931b3d01f608c806f00fa2de46d1407d9af6046403781331a0201f45208da282eb05d4666407d893a08fc123827b1a8200c4033806f00d622b46a98041043e3c8c3268c4f00fa122c1828ccd187240e4853876e808b2a24614864d008909ee6d384450882367c6c98a89066e30a208ccd7b0266340411f8d410062019c037806b115a354c02082471b4e2fd408c827b0ae636940df81b9038232ac6668c390d3e1114220843b1b3e364c13c8d988d3f030410f806700de1d2c87884ad0ed6367c23a90d5093a13da2b9cd7b0266195213dcd01025604c46558c79066a34a208cc1331a022fd411f8d410062019c037806b115a091c10f8d8f04f630e408c85731955046610f806700de01ac4568247047e35046a98031026634045fa8d8f04f630e40608da702560c9485d878302323db428f8ccd0cd306dc6d24665831e368a2f2cc390ae706f427ec58f1b4909ee0608d530082369c03a90cb0ede075e09c914e82671b3c00c8cab047e3504033806f00d622b46a98d870cca31e434f829501ab061c6d140a98ae64352027c0191956039c071827b1999011e63c8433089e112c6c98ef71b3204d41fc84a90a3a108482c87f0803300643558ccc803304fc6248019034a4b7c0348d491b3e011c3328c790ed240bc6bd8133016e30e481c876f0eee368c2f2846e808f12745be8bf7023d00666248c390cca31e409f80471b1e006406a819b034e33346d280e500f207543678d8706e205343c6878f0eee1dc444c8d7b009e127425284a91b3e366458d84fd1d7a4b741c28090809f01e481c80a9009e0a9c8e08d5305ea435a06acc491872405400cc31d1b1e199463c80d50336069c6668da501ca01e43678d8706e20f74334814d1af601443c6878f06721e7c3b88d5300320a9c75b856d146103566c7866518f204fc0eb80b701aa2fd403a86ab199a039433487919b0e1b3e0c48da28cd30dc41ee814d1af61e3c19c87710cd11aae0b98da28cd3432c6a946658306368a179c45305e5187e1198bc68bcb470444c82fb1af642bc6a0448b818202ec5fa8305187111be0c48d8687fb01bc10f842907ee2e6a13dc16d18f109e625a8f5680b710dc21e8d99216a364a022c48b089e0ff45d080d90916113c30f846f04ae09e46a0827b1b0e12748f58263204239142f292e11aa622343c8876b00b62a140228047187232ac34f8c7902fe05d46808ccd017640e202dcba101b2122c227861f04f6361c3128e5704f2016c3328143028e237c188896e8ccb2e8413c8d4104f6361c131866518f21a7c655814117e519965d0827b028a2fca30fc61f0bc1121e071906b05f2482a20bc24711510c7e276848685a30bdc80841f7818202e4611415d874e057412c81f710610b16606858f17cd05760ae82f102b23dba0aec09b074e09644628e8310623b0411e863102ba38ac7b783b70d4a0bac168864b0cd619a4355841711be0d941629181148d057604d83a704b2231474188311d8208f4318815902ba0b44014866b17c10b161d388c50136096474188311d8208f445f863108ea098c37c91ab1cce1a9417882d1222e19ac32484170cd219944b082c50b76049c1b286cf18360c7c6e78dc11b8e2ff46ad822700863472168c8c515160b4408880db210a064c20a8c568c6b18ec2e7881b0c692bb65768e208e1f188439c870e9c7b0814158824b0f81035e06b8e3c9d5b0dc447049319d5a24c27b6c0e7064a0452047c075005a023a7b3c567040a35b27b2c5e103253d7e25a9108909308dc42445c38896170a1adc13906b60fca720cf9d24fd1eb630d8f5f0f5a09ba714cf6f1c5238aa47ec18f062d1a361c8825111fa1a34348884d1c813a667f483d10d520eac74c46598f5620a432c4f618bba3c4484690fa9eb30eac77dc7411c89137e1d8922c86033bec18086e9026a14d4116875b09be07442ca4731879a1cc2778c6490bba4002516c80d107d249e1c88ef10a7d1a2630986888123024451648499ea2249a32cc84903d619627aac1551d99285616e8a149d2f47d42164a2d944628b212dc25b1d2d25261db83c31fe225227a7d2290325133e32684ce8c7b09641d38f6f02f618f27a4c6c320693cb61cd8a6e9e330e744a54a3787360e744e143c187820f0c5134a2d945a0ee451b42ef85de46aa757c37b007a34e2155c2490c16183475782aa9dff0aec126865d04de17348b84985930a05f483c4eeb8746221a52fc6cd1fe526be4d78a5e9d570e3428145f38a0a17cc7b24b2385722c8a4c5d261210515de2bb898a9a5b3a049484cc987f2109265ac575162d319e30f8a0e98ab181c305867e983f0084013847110cd2d165a28b58961340247f28ff916112a866338cc893c3189412c85f492a305141868ed4922b) (ReplayFast.packedGroup 6 0x35ec00c8d0111221db43b1800d07d6361c0cf88a71a820144655876f0f0237fc09580bb007a04b20cfc30f211a098c143909d17e904b601885290eb1035600c8d0111221dbc3c080511956011c18e800d009e0cbc065830d06163d22028c0191a02016c028800d003201f603080ef17d9014600680191a0222443b7877718f204c48e082f500a21f84030405b837e13f2029c323008d003600c8d0100f222440068d5300a635043b7879f0442076c10486d700b601f46bd83eb0cca361a03ec0191a0201e4448800d1aa6014c6a0876f0f3e08840ed82090dae016c18e879500fa032c17a901f052a06346d140cb828a013c1b1407d809e49ca02dc76d0f161dbc3bb80191a022e7c5ce8c790262039404091c1217a05340a78505071a21041dc91a280a7006468088910eda1e2c3b7877700f207ac0298c790262039404091c1029a0e3416b86bd069e0ee41f887b905fd014e00c8d0100a60c341878c2c80a70c747358cab064635ec0a288e6801b354c00c8d0111221dbc3cf8781112635040238cab00fa014c00680e5040e31e402d898280fb006468088910ede1e040238cab0f3e224c6a08131026e31e46bd805b861a39aa029c0191a0222443b6878b00f21dbc3cf8d53112635040a7814d0f02011c65587630eee052404f8053076e07242b2806107ca3a9c1f08373061239ac63c80812382141435e8da305fe06443db8bf5100a3a8c14d405380323404448876f0f02011c6558d8f00a306fc6d2804980321952023c12b2079006600c8cab008e36940d581a1199a06b46c7804900a6354c1928c39054e04bc2908f6d1b321e143c187a30ee242c402880cb041a367c2d8842e80a7011c6d281a1199a006465580e7035a363c027812f00a61e0c74d81151af60c7410a8fb7105a3b9c04840538092006465585211b32014c6d3812f008e36940d08ccd01ce06b46c781ab1872013c3b8807d00b6112c6cf80cb217635040ee80d51ea1016e07381ad0342016c10a80d5863a4b2c08a877f011f1e2c2c1853b122501f661c849d096a40e40658d9e80b7009c416842d1dce084c0484053889a31842df8a768093011c6d281a1199a006465580e700721dfc0248d9f035630e43c1877100f2032c05184d900b501260238da5035a363c0d58c3900fa0124029407d80fa013c46f407d803232ac0238da50342333407380390f061fcc0d58c3900f200fc027843308a6113c2258d931b3200cc1fc8cc9002216c46a781d9042d011e03e8ccd02da074c023407d803232ac28f80e700721dfc3b1878b01aa2fd403b812d029a06a461c8da3124206241c78d86808f067c6c7819d18720064655851f009e31e4071858d1b3e03740238071187a014e6a982a71161013e027801900a5013e1e7804f199a067c0dc84fd1a01014e655804f199a01f41a6819f02da05c46138c7905a2361a027c07d069a013c65580191a02163c19b404f809e11d403e80531a02023c3b1829b17ea04ce08c80a9891e368a047c07d009e11d40298d0101ce00fc09d821f0efe242474d88a31b4a363c19181c11aa630e411d82350176369c6a0844700621d52029c0e70276016c3bf81171d36147c029405b8ec61e2c06a8bf521f230e40d4812c80a7023c6c7404f80a601f41a6821f00ce01bc0278d01026e04cc5fa805b1b4a02a468080c1005a0bb461c85911b3e13dc24e90d50ede1db45f987591b46063c88e8c791b260394205405b80b606c46d1405b82662fd40278d0100a6087c48381bd1b3e32ac02d90f08363013c680813317ea00b403e813700a60d341768c3903621a7c5568caa836330e41768bf3031e31e40d8849d096a41242708d9e8363087c033806f09ee367c14b84451b26369c2ef85ba826701f40278d01036a368a054c90720ed013e03e8019009e32ac0548c390352363c74d877f0eea1e2c0968bf5030a05fc6c3889918f104b66c78019195601dc7568790815301f400c8cab025a013c1a6821f00ce01bc06a8bf5015236940d68d8f184e3a6c780877f0f0612743b1909109ee43e426b8d9e815300646558da3030631e42378079025a226417b87730b520cf43b580a880a7014c680813301aa2fd2099cda30362333403b802d00fa36640298d01003232ac07381330f061dfc3c5812d04f602e461c81a91b1e3ab4237427b8086087c21c8e6882670064655812d1d36045c6c78523011f06b46d24053836233340298d9900fa0d3410f806700de073413d8bf5011e30e421a8d9f086e43c40998caa886b01bc033821f00fa366402981b1199a09ec5fa808f1872446c27e408f818200b409b808f086a367a047c437011d10d627b849d207222843b7427b84f6368a0dac1cd036909ee0e6807d036b0d340c88bf28363368c0d88d9902f62fd40da8d01087209ea0dacbf5036a36940dc8434836b32ac2918435036a30e425490d50ede1e04503817918f110d60e683cf80fa0d3403041b180fa0d3400c81b0866f2ab46d2413383760182029cda31b32010c03e821f00a62fd401681331a020064655812d066e367c5df84371cd21d2c13d87830ed6333486480e718723a6c0d48d8e866f01f40998d01003232ac096805317ea00b423a8d990912364c21a83f904f633340738337017230e40d48d8f1d361dfc3f2840d03063bda19bc4350086087c73489d884f7))))) (q (q (q (ReplayFast.packedGroup 6 0x232c561852b157d095e46582358a4a086e2988ace842f0e44109c88f0dfd08362c092bd000a2d1400280ab11962d0c1c8820d0a4a295c566888f1fc908361c88ac1167a292c79783c500b21f3c1a782b1103e2a5c79d89ee840f0b5c50a40058b020012101c6c311821aba100c63104ae183a0f6c4e308ae2dda0edca9900f9073e6c58d4c836324f453040ab87a2232c8f883651fd21aa48fa836f093a073c05581b102aa20b41c1821d031206140c091771b7633445fc8c7d00ee03940a6878d0f1e1e043b890d5187e31246578c77215506c61e881b1039f3fa435483d123ea16042318f3909d22a543118e3502aa12541c141b18b02222c46591ef02aa071c0e48d29060a35e2055c3d11e72073c055858107a2434c33e865123de05548cb8ecd038e07243068cc51d624ab4012806f1d2d02ae2c083d121a63ce40e7867d015647c42c083d11fd21aa40ed88cb06ca222c8f7815511920e0c0c48857100a370c0d888f283b70e2c1ce839b1f36269a0e7c0ab07a23ce42c08651119647c41b28fe90d52222c37a91ef02aa3b341c186070c1a0e2c47888c90bc2217442b87bb100a073c0c481b111e628a44d68aab143635d491a8bf8839f0f4444585630ff502ae445856323de0f4479c91f11fd21a842c0865121a647d444588cb01562a4c7aa40ab86ca076c4ef80ab0ace23ca055cde91ad2073c153867918b202ac164823d21f5076e6ab8dbb053e35d433e8dc2839f37a46b4829f1b4106c60d881b58a5629820d8c83f0a5628ea0cfc61509c618248614175890634e2099c8fd0625012e0258c1f086104b635e91b28037189437b801b1a6d023e04783d6800b1d0c002411995d214c458040ff8afa480a07bc6190c861bac2b88f0310be215c3fc87fd1c3a38e47a38ebf0e32496c15286930ea503562d086ae815315ac405886d105e14fa051c2bb00fb0b2c006405b8d6e0e647ca4053993a3482028c5cd1e15013e07b8fa8809303bc090404787d20032022c0411ed10066289819280231934593400d8a660064680800d187200440278ccc8023003461c80491b3e034c00c8d01008a2fd4060802d008e1e2c3b18011195604ac01f80e700ee0a6c0a68475120e366421c90bf0f06163c7348da5038212f488d8ea71b1e495422783b91b4e364c985805d044e31e46a0819f1aa5012600c85931a01011600c8d010232003461c8045002232ac2908d990152241a022c0191a0204640068c3900a201243c187f3008a241c6c98d99112e12747d34051803204cc680404f836e13f2024c011195600640278d00808f004465580191a021dfc0238049009f211c6ff817518f101260088cab008e003461c851f0a4236946cc84c51f4d011e02380191a02003461c80610b1e07046d24047803234045fa877f002232ac0068c39009e163c6d281b7038233346c78ea7008e01dc18e83b924e62384028878c8023006468085e5001b003466680191a02368c0248da5037205f4753400d80a601f465580191a02004403c80bb009e00343c6878f0f021dc46ff804701460c7402d8d7b028a0daa02dc49d063a0064027834d06462fcc6a9830f042a3504013906b0866107406a400d80a6052404f801900fa071465580e71a0204ac02d801100f202ec01e8913029a14ec1b7800d1da240e471b876f063a1e541eb872b01fe35ec5f98353061e04b46a040ff8d862e8407982f5009e0c34183830b1a821abc6c3838f0361003600c8d0100fa32ac05d80e700f205341b789130a76014c02d8011009e12740068d7b028a0c2c6c3838f206603fa0d8d01f1aa6100c10d40ff8616361c1868d41060e1b0c17a8cab01ce052400c8d01009e011c3c2877f0f321d8c80f89311aa62fd419981cf042a086c01180cb8806392a006c00d0c8e014c17a807d1956039c00c805b076e004468080bb069a06c41f58bf30f060c3c6a088a720d6032c29a80fe8197094419181ed1db5014e00680cb0c8e0064680805b00fa32ac0a4809f038a023c07383b7002201e405d804f1efe35ec0298913029a09441f581b50f620aa4191822503b6430c3e8880d23da455c55f41db81fe14ac53a41b584a2201c3e591ed1db6430c5394053803234043c6878f0f0237fc0298d531ea23504294906a8363011c16e805307d639fc78b83ae81970064680805b00fa32ac0a4809f038a023c0958011017600f476890391c6e1dbc3c080cb1af6014c1a98d53025a3d446a0408f825602ec18e83d3008e38dc3bf849d011d01f602d801101de2e3c0088da3031e00645f9405b802200340a4809f0032363c0e182a700fa354a008c00d00f200646808c7901ca0044655805b0ee616ac3c48da5029a06fc8ee405b802232ac63c80191a0204c400691c105ea016c00c804f1b1e018415381410f6a354a008cc7901ca00646808131001a01e405d80510ede1e34051814d029e00443bf87750102388c8e04011801a09443238149013e006408981c3076e03946808131005e01e405d803d1bfe011c36c82dd1a864ba43bc80111cfe1f043d883eb18b9004624e8201040639a40088433083a0fdc06ac4291b31014600c8d0118f21ddc3c080810a4a37fa006c1490032340404f8b9f173a22443b7876d0eee1e043c5800d03fe014465581c3025637fc02383b70db2035463c80812382251c48940d581aa) (q (ReplayFast.packedGroup 6 0x3c618382010dea192c311837f0c1e119404582e51fda233410091972316396c18980f103f200a2183c64b1fda3af48f8920f015b188c37a85851aaa34941d186f5222e136c765844d0c4602b436d872b1ad6214c0bd9004815b0b9436186f5015a3d3217fc3bb0772289217bccfd0b1a33e2168c64b0c1d0b0e31b8ce885533a7c69a429f8ada15a4596429da40a14ca147c28f03220a7214bcde709463792144c24b11d509be27d91ec84030804492852b123508062988525125d06c60d88d9683cf18e473841cf984237ea0d8cc37094636720a9c2cb136e0032028c153015604642c0805904ae232c328872f0e6a1a9c1db902b03620e2c02881cf16b62c045358b6716ca0e3410285671d6a362c6b641cf87160e6c1c88eb515e62bbc51a8afb1b163d9a028c0510722351a028ca4f06aa09bc2988b4105ba45b40288fcc836306c40e78355149e09bc10081e684df2bbc57a8afd040a159c94242019e5e0f143e88b57145a2d8a0f3cb0f078a2b7a0e7c1b1039e3b8c4319008839f06c4329826303ce3cbc5778b0706aa0b447de82ad039e217a0f3c6b306aa402442e886310021d448a4835b07e60fc429585350462074445588af058506c60f382011e5e29ac51d81b114b1080656e8af3160224f457d41e78fa220340f08b1116b620fc5b241e19dc6218c58441cf9a2247aa0a9c58100b20ecc576411980b2026c2c08a951dca1bd402c865108c6080446584e910fe38d4056c5dd2351016612b85810ca21bd402c84631136046479f84e90c46445c54a80ad03c21ce40558dbf0986079c0a981cf076a26ec143826f0352310c144428786aa0d3c75a426f9b6636bc2c88d0282a7016408c85811e7e02b437a865111362a5431181e10e7202ac26180271196301c0a941e1823201642c08f89050d054e0a98e96839f4ad418982610316063c8cd411983c23ff202cc58100b2078408c838b15da2d640e791f507a22d0c1c7829e839f095c2c0805903c204641c58aed16b20d5415481cf07a209bc706853115c909be4d889d522da28220e7c0590b0204641c58aed059607845ac82a904ae0a5c74c853115ca0ee41c78d8d13f6159c501411984ae160402c81e104de2d641aa81190552073c8fa83b707a22bc456d83f1052e1f646ec8af8839f09bc165811900b20aa40f0825711963a645778a3313aa092c1028ecf15060ec40e7426f8232160402c82a904ae232c328873915da3e2439a83d115de0bdc4eb8a3504963b3c13742f786aa2bbc0068e47232e462c6ad8531040a28ba08cc58100b20aa40f0825702322d647078aed1db638ec3eb83b907e20d3c137c3b11d69046612b83b905520d542988e0d07e21f643e58f2f1355016608c858101560aa412b88cb04de3e2417b902d1c1e274476d8ee310c620ec535805916cd0bde2c0826f1f12095c08c83b905520d5417b82ff05a22c1a17fc257055204642c0826f1f120d5417b8e0d136a016450642f787220e3c4da916d141909be12b811907720b74154826f06aa14c47068b0705ee0e444f942f785a20fc44da87d90f96385a137c25702320ee42c080ab055240b47078edb0f9e1f447718e3b0f56203443187d707e20fd41a6834f039a3ad417f883b16b62504588883f0c3a2d94137815705d207ac17b42ff8232095c055902d1c1e3b6c7718863160e3fe450842f786260c5c0c78cfb25fe34aa168c3f11d76389208cc0ab02322bcc2928ae68233046429586b304ae0d5405589d3235e28c208cc0ab02310aa627382b116310a7e29889ee83cb1b6c0f242499e86295a0f0c653041a160414f8f8905521c2c0f091f505960f441248eef160e138c6bf84e7071e0aae01d8b0a855316040f0865305963bbc152cd9b0b1a36820f0c653053e092415280d30b02194c10688cb04920a7c152918f01ba01a449f91f507a2287c36d86510dea1afc3138bd1038a022c07e82a9052e05e420186af03c211ac130860e8553194c2c08249053e0a9406e82cb1dde33ea152c4ff11de170a14fc653041a09242c0825711960a5c74c8b0709c6185414f82a50c6a2bbc29889ec854b14c44d591a7145d0a7e58c86531532138c30a863b0cb620d441988070f961ebc1df8839107e2bcc78e89fc84932c6446582570ca6083414f824905960d5415c83bf001a1c946b891b506c9092612b829f0ca2194c106862d0dea118c30785811d6643141db82a5234e0aa412483990a6246d453f42a9a34e14c451742a58b0243141db8653041a1944759829f0dea095c31684630c1e158458e824907162342124caa7057218ec1aa8249103a0fc457787dd0f6620a415582a909aa07fc7e2865c853f194c106858104ae194417f8eb315320a7c4eb89b31a860bda14fc6170b02194c10682ff153243141db86511d660a7c31686f508c6183c1248257236a3ad41cc834f05a20a941f88db90fb90bfe14f8653041a1b6c50582bb05a20bde8da8eb485a3095c1a78e9915de0ee4703429f8ca6083412b8e99236a3ad414f89d7069e0e341e289b2853f19442c08653041a0a7c8da8eb511960d9474c862d0dea118c307824904ae0aec1a78ecf054a1c941658a35077235c2152c257069e160486283b71c0e28d214fc72f0d423a9214bc55f1a610a1e79f84630ca21bd47658f23048a406c6768ee084f73904861425784ae) (ReplayFast.packedGroup 6 0x796045805b03ca47c45a3408b80b60e94361808b1c42265459c856b049e203443787c9254d093e59c805b236a2c1c41f898c842b292471389ea811707944c8405b83ca085402d8b4713222a5c01d922113de292c9548ac10732463202dc05b2442258c02d9221042a265459c83ab0ad600ec1e18905101a1afc7c88b071d4620fc34a89e91f22389c583405b842a2ce449c803b049e29444d58a27149a15ac1e0881705aa21ac3dd87bf0a56022c02d424f8c0600ec1278b4b13e2458c90d424f8076093c56392371399093e301803b0c42093c91b84e6849f27d41cc84c323cd08560f283ab0076085439c924f13ba0f44301836512e647fc4a94215952e2d641ac803b13de0e641d58a4b05960ac46b78365244226420f2c03b167208540f2817523e20dbc95b887b10f2093c4b141e587562c8c32982cb042a01f435f85b51f222c1c27181e5130a0d943018d7309ea0a6602c853283cb189c35f82cb0e521c9c845917b13b646147c583fb1f1e07941b2860322fa35cc0338b28842b194c7ac41fb8e1600320cfc74102a505d68da8b06807705d4317803b0ca623dc0cf862f02ea0ecc01d8653042a1b0c2d281fb1c5a0914146429389c62c1a10ac17503f618bc0ba83b30922063418c82e3062200ec329819f122a16920cfc175236a1b6c327819f02ea0ecc3178491236a00ec32986f305263e3414c81fb042a0a3411c91e8853305d437991b50db6467a149c6db1516467c8c58848833f172c8708f8282eb067c0ba826fa3de14ca0cfc175033e3fec924803a833f05d49108e290076194c1d986f3033e0ab4149817b1a5d067e0ba92211c5205d40ae83530076194c3a08d2f0b0e00340b990730e8e029a0bac1751246157c59c8561007614c475a8b0d15f6067c5304253a3da42940f3417589d609bc01d817504a614c447c88f5146a093c2b38af284a7138c30a8ae711d223b453f8a2f0d6e0d648f98837100246fc577824f0aca1d7c1ea8ab3076e0a62127c61509c647cc41a8807057218ec22b83671d46150c12782530a12142c8e741758076185413184e3163218ec15c825123e60d9c41a88330ad21fdc3d78175236d11a6250880a88bf150422f853e883718dc22b84a101510d462b08b0684df00ec32983b31df508d62868d4883a73bd46bb8686839b24e41c682aa8297052c1f482f68297164c2c783e91b3902b60568d070b1a342a01dc5331ffa00ec26d868a8133415c44e403b9ffa074c26d83b300762ce43e4856b046a0ef438e88690f96026458391b50ac2025c0e6814b19ce3ad20a5c6b51271026659c856b077a2414406814b107e29242348939258e0b8c04c423583a600ec59c8ffd076618bc11a8ae716660f3c65a4235967215ac3e484db076618bc1558eed091645748d583cf076e1aa438f890510d61ffc49c8b190a562e443df880124fe191455f841b0b9a0d448808b2e80773ff40e983b30c5e09bc298852500762d3c24583cf0a0a08d42fe8b9084df3ff40e984db077a13844c78b910a62149475f826f169d13861de8ffd03a613841a38b06879f055412c83ce868f14c4486929e82972ce441f814a83a73ff426d83b306a617dc2af923b02ae1a8435186a5012e15540ea81d30aca069c0d6834701221a2c78f871d10d21f2c49c8b1921860aaa255c55f24b1106e20d84ab09d7444c58344e18ac23e1226dc3b3228903ce079811080fb194c03e44d7827e352203ecb2300f9130e3ed86bf141d12be1de83c3145d128622b84e30b8d0e5e1cb824d0f59126665d841d25b9125616b83bd071a410c43a44938c72490a245c3cd1dd911be22184471bed11ae0698b2688d30b5c1c6855888cb148425544638b1e36ca051c6530145080e2808e7c84030804101401b8402006a0aec20102b910f6100873084b7080412d42ef84020bba21bc20113c110d61008c1e885b0804749441d84022c6a20ac2011171102e10084ea880f080492f43ff8402380a04bc201012d0fe610084f082d708040b543cf840217d21e2c20126010ebe10084ae86ff080497d40138402004a1b9c20111bd0d8e10088dc86b7080446d4353840221421a7c201119d0cde10088648133080404c42e984020ba2197c20111850c9610088be862f08042dc430f84022a12183c201108907e610088b482c708044594101840211a2078c20110cd00a6100802880e30804038408ba0ae297a044c2010c461bd4361808901161ca439188850aa247c47ed8fdd0b0a03f4274851101e20ffc769408b8116192c759853281f3164c6ce40ad8b1e164c6e2408b81121c947ee808901161c9431180ad01e3080412e825f1fb605640bd8029082a179a056c60d093234ac0b78fda8117080404487250d4e13cc056808b1fba183412f855323e23f6c0b8816d1c923222056c6770d861224923408b81121ce497f87250746345468f83df19f502261d180f10402192c79186230d021bd40568ebd1e263b9c802881921161a9c607808b080e022401481630b0902b6100864b1e46188c340868508a613cc1728fed0d861bd41e880f9015a392c3578c0f0e5607e41238fb125f6101c74a8d5f06fe04020fcc20105ca396c1898241021e13c2056c2010c963fb43538ec7116e02b2078c20105ca192c7f6862301e2456c1c391970c1a462c189823d059213c484285a30cfd))) (q (q (ReplayFast.packedGroup 6 0x10fc20784751766060c5c58001170205e45c180e70b2e12742138baf120e12d45ba8bb50a3e3b4202bc179170501565d88477007b2dc40c68bb2804f10ac0138c60806300c45c587d50ef600045c0803d16f6038c28a9146809f1484700403d80661f8c0188b8b007a2e0c0bc8bb2807b1df40008b81007e166c2cc8dff01ce24242908745176a2ebc039807900ee2dd45b884c5019a02ca018c7e3006600f428a803116f500f63ea877b00022e0401e906516f500f63f18033006300045c0803f0b3616640bf816d16e22e0c03b80e70e890006018826500aa00c40278b8300022eb4019859b0b32039402b81a316ea00f403c87450fc609f202bc055202a00c60008bad0066166c2cc8b8b0062015c5bd8081176a06f40df81b316ea2eac5c1803d017601e407291cf0e921db41dd90b08103163c5c5405780aa34a2018cb8b00aa04745bd8001175a10fc28a80d50faa1dec0408eb9170500060008bb10262015480a8057172e00c45da81a7037e04dc5c54031800216345d84001889e015c5cb80ef1716048c018800103c605040d741e380aa04740388e7b01b2064a018c02f005a2dec5b8813d01b201c2000c001176e111c02b8b97046203bc5c5820f03e100060778b8b00ae2e5c02a8b6f041200045c981e3175e00c410782290415083e02180c7009216642cb874b0fde109428e8bb5037e04da018c0310417168c5c641e387f612dc2ce81e28003088c000420981de2e2c21c81f1975e0fec82e858f1769078e10c85bf03c612c4307412380ae2e5c0778b8b024607c45db8247035d07c610f844700022e4c11c81af87de2e8a000c0c7009200045ba81bb026f0f9c5d540018082166c2cb82a104121e6c3cf874b0ede0004050412380d6015409140ef889e015446380dd202a01540278b83043e04fc02b8b970b36165c0d281a317562dd405e82a321621dbc3cf87e704122e4c11c8d3d174608dc5db405780ae2ecc5dc8489092d0346121820e80af015c5c580698b262ec202bc0db027e01a45d18bb10092110c0688c4d00e22e4c10f8245047a01045db8b8d046e00c4413881100ae118405f8b7114722dd2068c13f00aa16642288449176e2ebc11b88210fde44bc9758bb480d301540a0918a80ab01a45c981f1028201545d680d1043e089c1118bb7172e0c3c18b813681a303445bd802f00aa2eb40f8814100d22e4c020831d0092166c2cc859704161e943cd87a30fea03bc11f81af172e083c5d884430ba61d5c5b880b7019202fc5f78b8b16ea2ebc0d19045093a108a107c44f01be00520d7c1f101de08fc18e859b0b2e01a45c9820b0f3603445bd802f00aa2eb419a8bab008201248988bb1089e231c1f38b8a81df0c742cd859700d22e4c105879d0f2601545d681f102822e34446826301de110c2238bb1176e0c5c1238b970f8609a45b840ef863a166c2cb80691726082c3ce8793171a22340f8833101a20c643d288270f462dec0178055175a050402080490eae02dc1e28bb70baa0af48f18b9681a307c40348b93063a166c2cb80ef1cd6174417a8b8d0442415202ac1f100d22e4c02a8b7b01de08ec11085d11719015621f81f1066a2eac0348b93063a01242cd85970a2a03543f587d50f461dec105820f04460a9c5cb8b7501a206bc02a41f180d22e4c18e859b0b2e2e8c112820b0f3a1f941278b7b03e22eb413ec43f01a907c65d180691726089418e859b0b2e082c3ce8793049e2dec0f88b8d0f4a209c11b85a3176d07c62cd82f903e1093e5d1831d0b36165c0348b93044a082c3d28827046e2edc11d8bad1cd6168c3d0423b863a166c2cb80691726082c3cd8041009200cc21f874b1766060c0c68b8b01822dc211bc5970dce08cc22385d680d30d045d5833917460cfc18e80490b2e01a45db86e70466111c2eb8823104e20443f287c706ba0f941f182f517162e5c735813f01b608dc5bd807105f22e3442d827d16e203545d68449089e2ebc5d8804308c103562cc8515082101a619c8ba306860cfc5b780690d5e3f842d08e6b171a2dec17c893880d30d0c19f8b6f0d4603540348baf089a1bf206ac34316de03545d880c9017e2e2c5ba81a31401035605b823b08a6231c1798b8b0236030405d8b7121422dd2034c439008601a419c8ba30092166c06a8bad0b461e845c68e6b00622dec3aa82f918a5035621c8043063a01242cc8597006642cc02b87c50fea1f5421284110a4e14541ae92fd16f501a611d833917460cfc5b780d5045608bc07d8b8d172e077418d827f10b604f412780690bc60b3213fc27f066e45fa127c31700e204de5d880db0263164c5c540d596de0894119822b17262edc5c6833f0686035202ad05f170501262cd859700aa093c5c58131026e04ac5bd8ba31702012418e83391cd62e4c82982e28093093c5c5812b170204c45bd81270091013e0cd804e849f093c09a8b7a85c7166c17a830d05c50ece03b836782fe2dc2188c079060305b45c142e383e22e32132cb7b049f060c5d942158ada116c283892683cf115431c86150ff21ff4414860108fa3d1c13281e683cb3a24784871883970d64180417589d219343118f3d1e45022e0e581c7019e02ca02dc08b02aa2ce40f2805b074a022c8ad8fc91d6e0edc8b18175120a20342b58519107e08520f2c05b074a1b0c0f28e210d15) (ReplayFast.packedGroup 6 0x17a02bc033196e010c82b8c828083061c020404d8912017427b4043809a346c0218cd71bbe00cc65b812b031a300403b80571bfe412c3bf853b0ec60a6c23a8e450ac5015e68d80db0086335c6ef818d18023d2c03d8033196e04ac01f85211bae12d42258429004a015c06f8407128a13dc6db8de308ea08cc2564057801a0fbc6db85d1052a0a34273404382f2377a019c0331bc2010c06a404f818202fc60040438086376c019858d1bc1010e01980dd00ae335c6ef84d70346060c6418055026a03940838777008600cc6f081a3009e311202bc19b09ad015690c83cb089e122459484f721c23962027c0790ede1e342d390d48087061c60040338066069c021804f1802031426b8dda8087010c600804f818e00ca021c0951b6e04ec02b8cd7006604fc0d380431bae013c08f890b004a0384641905d1bb6015401e84771baa01a403a875a80ab00b46db813b243201a485a807521c231143aa84752249010e02b8cd7005a02546db813b0066069c021843901a2228473487570eca1de4408909b04c601549148c83243242f48e08d4505ea168c84685311bc635842d985d680ab02546db813b087200b402180d11cd21de402b8cd70066417c02a40d180ae335c03b80951b6e00cc09f81a7045e08cc91480751b0e378c02283171bb5025601981a7019a358406880951ba103460d38769205d033619c82391f9e1b2204ac095188a015c66b80790066069c07782ed177613e4361813f054e0344050876f019a0c7408e83691906378c09a844718a1033604a8c450066069c5dd84f9019a04060638c0081df02f477a8d8681a300cc0d38bbb09f21b0c09f822721a2378a066c2a70d86496c97882630ede1e7c4498d4503fa16840ec8de3044e31d202bc057006502566248032808b375490c80948067346c0778f4b1bbe01ec06692cf1392335c6e88033037a317c7a74033828204e41768c4507ce361c12180d101be0c5c00a8dd51bc600cc08090b10ede01140eb8d61045a0ce46b38d4482030a9c08b8d60819b03340918cd71b6e346c7a58ddf00f604e407792291906064c62f848f05da0fbc6c381010cf614946f182331921048e6ef8f4b177606cc7fb8eb90a960e7c2c2858717e60d0425d8345151619d40b54117867244b2051c263014501d66db822b00ea3512080cdb7190600bc33d80df1bc648fc11987570a72204490c8b290ca6176a077c0c9018202ec6ed8c0118be3112066c1bf0c21013e221804f20ba376a03dc43f088e10e4027858f1baa378c6eb8de1091212d47af867b204213d202ec0dd09fe01ec600802d0972375c25e8de10a4612fc01f8bbb01ce045c3c180cd1b6e0174754800d0186187c235866f1bc5017624e84b91bae12f46f0852301ce045c3c187f3112e37540d48dd101de19ec6f1843b08420fdc02e40ef87c60032066c41d060e378c0068231123d01ee03d80c7830e377a03dc0cd00f6031c05940db9bc203562c78d1a818f346c25e858f1bc102fe5dd80c9018e02ec6ed8d87188a02fc1828277050a431c7d340bf8192376c2478dde810304048e840759b6e08cc2d18de280d3010c17690b51bad017622784188083376c600814701b61fa40208de3082e0f146eb8dd508ee123402acc83009b060c6ef40418ee2376c60080c5060e01346a28041190642ec65b816d19ae01dc02a8dd50892375c8648c49188901563b390dc809b30046ed8147060e090c026836d00a901366eb804d12a2320a026cddb180203140168135178e35646b08ddf009a05cc66b404d8ece1dc4600804d2192098c9088c4480af05cc6ef40558fd210cc2248dd5243211dc2094041818a0c1c21980db026a42ec02e8cb7008224ac6b0404f887210fc6eb83fb1ba9012609a802f08864bb201ecd9120bd00c60a18070800300045c0804916f6038c02a80390efe00c45d6804f0b2e00f424e8427175e015c8908b70807b16642cd8001170201245bd80e3007a00fc3a48031175a013c2278a8916e201d45d98b750912446202bc001170201245bd80e3007a013c01f849d09722dd405c8075010101260278031175a00045c08055176644745d784390092060c3fa8b8b0f0e37fc02b4055809e00c45d680011702147c2908bb504f22eba01ec02f005a00f45bd404f80d22e2c5d8805516f600045c0804f01ce0c02027cbb100d22e2c02a8b7b017e2dd402780d502da0ecc5c1404f80022e0428f804f176903560008b81007e166c2cc80390efe03bc3a440bf976201a45c5805516f6035405f80ef805a0d9a05fc0bf00622eb40008b81007e020424e84a31eae2eba06ac05506222dea02ac031175a00045c0803f005e038c2c68bb500aa14840278baf16ea3d5c05f849d010201d403c8b7102de2e0a040c59b0b323d7202ac58d176a00045c080e3005e110c01f859b0b32165c42390e30efe2ebc3a48bb3030e2dc403a807716ea24745c1404f80622eb40008b810a4242d45d740498b32165c290842480631664018843f04fa103c5bd805500622ecc13e8b7b00022e042cb81791706039c0278049175d013e85f84cb009d0126040803104fa2dec2cc843f081e11d45d98183171600045c081791706039c019803f0092166c483844b1ba62dd427b8b71178a01e406f87490e8a2e5c3b687550ec24bdc15792f0810300c413e8b7b0b32)) (q (ReplayFast.packedGroup 6 0x1cac3574011800e003c1728109209e1b0c37c801112a23d240bc8383070e22f475b807b0c0e183412f805701e9004600880090a65004600781791f91003e1728e5b0212003c427836b0742465a007c2e50632003c06b8192801f001c04b80a70a9605542c3400785ca1be408f8007209e003c00880df021204744c58387012e153c24285628023003c0188007023e0b9400892dd1cca0e1c0638bf320620bd41458097001600340bd83ed179e31cc64f8be70462111c01f80c315190046003800f17e600c408f84530cde004404a830d17e60b9417a8097001600341f683df18e630946909031193e04143bc8767017a2f9c06c817b020229a205ec0bd17d102560188007001e2fcc1238453023e0b9418c915906fe0ffc06c858b05520a542bc8122801f003c018c00705ca44147b5811d25ba114c04a80dd09320c540188312812b3dac08e800725ba09643058607220a047c04b84530df205548f08009231e0dfc0c9848f0bc1003e06e8d491c92043a003c11f0e7a001c0aa82e50d860e0c1db868b09be3e44583834700b5001e08f80070e7a0d4c2c34007825619cc33b867d023e04c4443800f245200445cc8095017e163c6898c151cc632645c38c1d17123434223851f017a21f44cd899f1eb61d6437286e3000e03ac074876f10864a7405040bf8cfa19dc0958131001e221c9148b99012a163c6784095812a02fc1f58c971b2a100205fcca90a5a361204ac3e907de045c68c840080231be40698010801f0b940988313110e04ac33b867d023e194c20a8135093a05541c1915b070e3adc05f825f1a5207148338b9913ee0254158858f19e233ac67b8cff192e3654191800e826b0b940988887025605541c38eb704be390c73c41318cee047c39e8131061a3a12098c11f0e7a04ac172867d012e18f437c86c31f220f640c981550a6504ae33986770cce047c17286c30e7a1c540c18e5b062a44140e94123852a257a018c2410061047e8f88532823b0b9406f810924c1043e0878886812b02542b79028822f326c8918ca88213090c390400985ca0c4c1e683d1235600240d48bf3010308f480d400982aa40347b5825d0c16181c443810f05ca0f441e691ab11060c4c36186f900120b2c06b8df5020e3a3c0cc867f0b46020409081c50ac6151c37086ae8013220c443810f079a04841728313017e221c5f981830011041e06f8f2682030d7c1b08070805f00fc0178f5281df0e6c00540e386ca372a032c65300c9036e03c8bc281ab152c2c48d2681a3073c5478dc2818f05e404b40bf879a3d4205ac39b0e76002a058c2871e5a45da055c6f505a1025624f8a6480f70cb41ed4075852e312a034c5871c15014672e86db00a1017e1da89bb001501762e58fe70b89015e2a380f08023004405a4055874e0f3a027cbdb04910136302828e808b10e423740058ca60012021c3a9015501063778b60807b0c846a54033956e3932010c19506160662005c00b0042013c68d4021806632dc0108d830a42375c0208c45035643b401e4041801602e4080403d801630040628e131bb5008600580b7006632dc0218c830252415c6ef921902e6061c66b8c01018a02e46ed8c45089e0132005c033196e010c64180e3004231140058ddb1e96377c01e852502e6061c66b8c0100721dfc3c187630ee2245c26c90d4807b00cc65b80431906038c0948107006632dc02b85211bae002c6ed84430086320c094802f007e1de4734803d1b6e121c11282331a8a35846f181dd18c100f60198cb7007e010c641802f0252002c6ed84430ef239a43b9877d00ae14846eb8ddf1e96010400682310446378c6b092f31ca1002e0108033196e010c641804500ba375c225800b006632dc0218c8301c600f402a8d1b00ae451c29487791eae10a43f48dd507ee104202ac00b007a01746eb844b006632dc0218c8301c604a401f8bbb01ba236427b862308ea01542948f57085210bc2608dd507ee19241fe8b9b081a183c03887d5028e1dec6db8109045e08cc17a8f371b0e378c13981de80ab002c02a405d801600846228033196e010c64184390a421ac46f0805580ae00f60219219089e2a246ef848909ee03747228c330325002e0108c45006632dc0218c83093a00f402a8dd70a42002a02ac021006632dc0218c83096a01166f08d830b1e346c6ef80dd00aa415a01ec043190600cc01e8cb6804300846f0858d1bb6034c2c78d1b0066360c65b80431906038c094802f007e00e43bf87830eea0114734805d2432041a02ec44f00e901160198cb70086320c07181290a5e041a010c043190600cc65b8021007b14a42979056804301746eb805f1bb63d2c6ef81ab02e6033c66b8021093a061c6008069007a010c6418033196e01d40718129005e00fc03b875b00f60fdc17e4021819e00cc65b8043190602c4822802100e63004022806900f601d610f8075028e01c203dc02f22563c12034c0cf252d017e0198cb70a42034c25e8043190600cc65b8ddf20ae48642448dc880bb010c6418033196e131402e805f1e96034c22584f71bbe122490c905680bf13140d59012807b00cc65b8043190604a46ea921908ee00f202ec4c5006632dc0218c8301c604a429290b51baa041c3bc87670fd201746ed8f4b21da06ac0588c0100e6437202ec0d30896439427b83f708ea) (ReplayFast.packedGroup 6 0x8c02d8d3a819709341c783bd263e1c7c34e81088083043406580f1007615848da85311d6a010408f80d316b214cc30b82bb00b2094c58f40d38e1a034c1db91ed1dd20e4a08fc11f23da202c414812509262d62092c5612465047e08f87390e262bca08fd1b51d6a0e642b0803b16b20aec094803b15c201644c340d3807605a44cd4041819646d42988eb5021a03c40208b5d0b621af41cc85050ad604940988ed705b60b64436886b10d2207c181880701a6117a020c10d019646d42988eb501e215841cc8eb5007616d408f804102761b7c09f85fb159d010635e8b6915de0b5c020411f80761a5c362813b16d22bbc2b5855914cd043607880cb236a0432065c0f10196008c795410d80462a7c01180fd169d032e08680cb244203c459a410d821a2c1c0788dfd1a762432027c2cb009d043606586dd160e03c401d853113360f4c02c8825163e2d642b48f330c7211a2065c0f10436032c58384570dde03c430e853114b21c245aa40cb960e047c09680f10076032c08681590e1e14c45798929125a2d640d788ff02d30164589415981e237f2086c68b0c4e1b0c1728e4b074a193c01d80230de6056445e8fb5080646a4441810d0bbe3ec48c78f6482b30b943618e4b0046056420140cb823e1b0c0788023076e05a41d282e51fc6422c7ed8fb502b2477c065874082d314c455a8ca507722b3a096c90d14460edc8f0853112d1047e5838505007604b42b58519101a21bc4be80fd0bf63b5c20d8b59023e2b52096c97d160e187422b86ef01e204b40b483990e72002c35e80fd08ae1414377803b0046047c7bb8903159e2d5430e8fcb0e121f3478e8ca482d303f401d8ad9023e2da43848a6c825b03f45ac8b070076194c27182bb0d1614c475a85330732016427a82cb1b3607ec6bf40d585ee163c06a41258ad61bb2078c1d902d603c4096812501fa07ba092c739024a15847bb412d81fa0bd40ef803b08ea04b45099145075627c408f89d70d7a282c16b8168825b077c41f880f1dc62024405847501fa1bbc0e987390c96078c8a283ab03ce0b5c1c98f1d076e4824561812d15a9079e30e8aef051232920f1c2f503c5074e0ef883f08ea0bd4377803b03a6079c36f8ef083cf077c41f861d101603f45b4828914d9074e17a81e3101e3b8c40480fd05ea008c56c8b6905aa3c74096805b03a5078e01d811e81e3076434581df02d603f45ac85250076008c35f805b01e220fc22b861509c6202c2e387f90f5620a431d86390a6611ec652805908120e3477f89e481e3008c02d80fd16b20d447bb88d101fa00ec4f88ae701e229320b5c5250a6614ac01d81e302d6139a0f1c02300b62b9a0b5c1d903be14ac0f18b071d6a0ec441f880b02d6159c377803b071e00045a58e2100b22d6458b85af03cd078e8da898883bb149459c41d983d214ac0ee81e30ac216d40ec41dd8a5607a4368856f077a1c74434880703ba141c7518b070a4a1afc7c8838b00761b442b783bd0e3a21a43e58eb5078e4b344d541dd80462ce4368856f077a1c7443487cb0a5607740f4c52b236a078e58385250076008c02d8b3913e22b9c283838f263d042671892c2820b33d4082810907ca0fbc6be41df8046075e439817fa53e2ce20bdc56d0ad22d3a011c0230e2e137c0bf8b9103ae008c1de85711d7e21a43e5836f0e2e00ec49c80fd259a05ea0eec3bd1d6a0e3428192cd007627f20ebc35300461c5c26f81d703b3149457380fd14fd075e54080fd15e5074e54380fd1605008e011868a827f2d7407e8aa4823f1afc313813e8047008c299817f240a047c39c84f48047008c299857f0076157c08f873905960a944b380fd1531008e299857f0abe008a0e7c3ed058506c62a68012835f09341c786f10c72137415d8e870c2e20d441e87cb0f5247643a88f9f06ee09c422a845908ba0fd417082df23aa0a6a0cdcded0b1e348200ec01d04b505fe255853282f727f450989d71d5627c20b7c2ff194a0efc558416b8d863ad2078c24d0576430c31d80f10f9d05a62cb86d4827f3bc42de91de81fb03f42998169111604fa021c04300b105a66a3816906b247e458c41698a6205a4365803b13d105a60b483590d6e09ec26385cd03d63a120b4c03b135503f635b868b0d8e0d6407e82d7071a0ef424a8f2503d6212c93f85cd1d0903f601d80fd1d8a05a409f40fd82d204fc07e868a82d30d4c01d868b1a8e1ad41de858f1006139a0a1c65305963bbc006413f8a62016a09dc6bf1eee3d843a041398a0a141c5484137859625640064135859626bc0064131877a1f4a07ed237194903c630b838b0cb1008e248815724c9005e00b81b0803b008c00e80fd01e1005e61880168257194c1654129875646ea091c6eb08aa3a84382411f8afe055c78a404f809e003208ec3910d661bc42f68e3f20d9045e17381e903ea0c4c11c8f48821f18ec31c8a1682130d341c583eb19e9041667a8d0507c20f9c6b740f985ca0c5207ac443225503a61d682c881ab03e467e40d38b6e24da063c2e703e502fe81088fa812b11cc014407b9942156a02bc741001500fe26a858d18e100be330866d0c1d003e1728007001e32ec1c3904f0df24b64053838101aa30ca008c129005d003e00392d9001e413c00880890ac605e4018c2e502d21b0c37c8383070e22f41a7860d00ae)))) (q (q (ReplayFast.packedGroup 6 0x4748f7814903c205ec283824a82f70e6c75a86b302d205ea0f0c39b023a3ad4018887282f724044b84169815605a41d0817a8077001c01d417b873a139a0b4c39b015605741ce89c680d3264c034411d874202aa077c39b1e3100c601880ef07362a74055811d25a20e2c1ad8161069e15243968e82823b00c407780ab07360e744e5888b129500c607780ab07160d6c0b0839d22b600c497140ef81560e2c192839d01de2c1c1ad8161069e15947ed83b70a8e2214362871d10d21d348ad86191ef62d4c4f840ef87360e74077894b01de1c5c05580f782c238a2077c0ab071605841a78565064a0e6c1ce8eb71b0203dc077881710d21d3458382b31e0503de4de89bf134e238c4dc40efa2b629cc53786b901de03dc53c843714e103be6968c8c81c730d469940ab87220aaa00ec6250dea0074055403986aa146c01c40d198ca060c66140af815e3ad401e8653043608941d380ee815f0e8401ec653007901060f980af00822d7404c8af3162a2962057c0d113fa01045ae80e301322bcc0f98a59015e186408e40e381322bcc1c881f2814715ec62392888083026457981f30722266c0208b4f240a04245838acf1666186416e83b90d721c0c52c40418146086c4cd81f301322bcc1c880e3163e14ec0208a5901322bcc0f983bb10e21a343478eb50c3227f408ec32f160d038e04c8af303e6095c08c8a5903c23cba051c09915e607cc1c8800b01a20eb44fe899b01c62b3c051920716b1038e04c8af303e60b741dc90071665034604c8af303e60e445558eb50dfe215c71d90c314b102664cd8099169e07cc0aa811d01c6034208eca5903e602645a791ef008627f458f80410d1d026604c888b133502660b081f316ba266c0718aab0132159489c88d3160e29642f58ace8133047442b8e1d01322d7209bc2510792191438d411d83e6038c75a8aab1c663c0c4fe80eb82ba2c1a071c1f322b60e8c4fe839d049d03465558eb501a2215c7198f030dfe27f4583839502ba2bca068cb5d0ad6387404cd2a514b1024e12491f1050e2aac04983bf02d247bc13889fd13821bfc16a853110ba1eec3df809904b9024e52c808b8a62292201cc6cd0d660e441dc82dd0be2426408e87bd0fb2227419383f307e203ac01c81d104461e1410980928113201c3a685ee80c7091c7d8403b99760b3c62a4025804a1b74044852b0a4a2b0a012c53300761b7436d86a907a2010c0aa91f10e660e0c1c4836504be2a4c04580250346390c14380ac804b0d940aa81c91276062401284311632018c11b80d0807b086c0ed400f8746003a01dc03d0e461cac0bd80890db61aa47f880830076010c0aa91f107060acc1c586ff10ae20142928b3922ae2e4201dc16b0b0a00ec09b4083911614ca01ec7230dba00f41d1828701c500f6391872b0dba1b6c3548f9b21160e0c5d2821d007a463c77c81550106077e6178b1882f7022436e86db02f6010c8f8852b048905ee0f8852b011105a655591ae811302240b491f1041505a636e8089043207cc1aa86db03be1b140bd82d5040a0f4402181fd0c7e3bb40b48209077e38f2102c20b01130224102824b073609a2125d1ef12e90816125808915561b744798205138246bc50d4205811209c4027824b15561b7447986a105aa081441591af10ba319c52c4205811209c41258aab0dba23cc36d86c513f226b41df8205064e3cd437f4271873a0e6c4e0424b8dba022453a839b04d21b6c36e8acb0b2e2b3c37580f11452186c44a89810c82092c42f80591116180455d845b159109a635483a704d23e6a044c3a10d520e8c36d804f01122c1c30c8271073a20ec005885f0e4a0e0c0b091f1132e2594144899884e347c44aa404f8436013a134c725001509967f28b3884bb0b548e4425b84b632f4660425b997a3eba129c2eb0705093e10f800a816b039479891c08043055c0104023804602d2058c02301610836011820c800b008c002424d804615da124c0231e510916011841e8487008c76f4241804637e211ec0230fd908ee0118478846f008c97f423380462bfa116c023148908ae011922a8453008c8bb422580462daa110c02312d5087e011873c8437008c3a1421980462b42107c02314c5082e011899c8413008c52d41fd80462c820fdc023142107e60118b1083eb008c59541f380462d6a0f8c023134907be0118b6483db008c5a841e980462d320f3c02315ad078e0118b6c83bf008c5ab41d980460ed20e9c02314f506be0118aae82f7008c551417580462aa20b5c0230ac505a601189fe82b3008c5a4413f80462b1209dc023168104c60118a9a825b008c4f9412981863c1a092ccef248900a60fc882d08160e24238847305e200a208fc0231e822d7a086c4ed099d0256202850f01290426011857f15fd03f61e9853281e3273c29289cc81a739d442f88290ffa184c2b484dd1ffe386c34c884c813b008c04e40cb850e28aa019c0230065017e011805e80a3008c028820c8077188c326803a80b734a40e1404182f62c942b38b1e80773c8c2668174804703c401d802313fa14c44f4402381e201040658b37008203c4011805b15c60e3c59c8b3301fa2a448da83b1160e1c3c000861d166207b452440cb808203c40658a9101fa2cca065c04100462ce42b5805b236a2c1c0658ae70d8e034c7138ca481a7) (q (ReplayFast.packedGroup 6 0x1e0038ffc805f00bc7fe40bf817e3ff203dc07b1ff9015e32980568047194c011421ba48a3ff202ac0551ff9054e32981528037006c7fe40f181e23ff2065c0cb1ff908661778ffc842735747fe42118b823ff2107c6831ff908366368ffc84170fe47fe420991e23ff2102c2111ff907f69338ffc83f74b747fe41f38d0e3ff20f2ce531ff907866278ffc83b73c447fe41b59d7a3ff20d2c6771ff9067e33a8ffc833b19bc7fe417b8cd63ff20b4c6631ff905563268ffc82a3192c7fe41458c463ff2094c2c71ff9047633e8ffc823313bc7fe410d89da3ff2085c4e91ff902ae2b580aa820b01d405e40f9841e15ac2ca40f59436149450c403184de00c202ac62500a90136306804c81e30c7c08640d1828a05a2067c009262d033608c820c8197037c4c540c98436002a061c009127902f63218e18817318c46158629093500fe638803f0b1e31ba024c3131346163c08e82670e7d00ee299803b0392071c10682331f4e012201dc533038e192c70887371a521aa4353803b014b050465f8365180e2f4c038403b8a66071c3258e110e6e1aa46948e5b1d7a0294114803b015902960048ebd020a19f44e2405b82f2016a03ac6c70da20102024cd290325011e1a08f50805b06ec63240278192003405c8c05018600b4023838b1d4e34840a38e491aee033c6f382ed189602f43b287610ec61dac052849d00ea009c02480f5190a45a465c40278462088c6f780271ac90296176800d018600b405282b5185e012407a80cd01a1032600680b9180a09ac023838b1d4e34840a381d5019237b406581a3033a32e466c851f025e134477e92f88197312c241925b094a12a46178de71bca112c45640c9980a00b40a3800d034206ac0d38cd905da312c1be8cb924b604bc15a8c2f025210cc45640b987163a9c69081871bd5011e0238dbc81432f942c68be2804b00941e8822a813339a4085877923822a82049c4c924dd010e05c8099043e222c02191ef23e200941e8822b0aca028406480cb0126141c121839d202e215c43188050ea239f48f38a3c8197032c121839d0c3614ac0bd40cb94ea2aec10c839b033d032605c8099043e222c02191ef23e200941e8822b0aca0284064809315910326064852b15a503261218a37202e218c3a891e7036902e604c821f23de139a058c00920110286065822913be2a3c347828701e102660aa836f03c202641db80a1031206b40d48187034a060c07c834f06ca02c466a8c4117fa32c41be80b901ce05343c7876721d205aa050c099076e078400780b1001e0d9404c81e11a1e032434583651a1e055466a836f014207942b58dcc81430d94687815519aa0edc1b781510f1e1dc40f98dcd038206fc6208cb11aa201e405090390d82191424e923110da076c3fe855d08ca2c1a0f9c78f0ee207cc0dd8c410ae240e20f9c78d0f0232c42b78dfe8193030406480bb17fa371c620848f1f4e0bbc18241e5838206fc6208cb1017601e4073814d0f1a1e3c3c087711bfe15d481c40b1a302032c32286030452460435c86fb13be15740f288690e9a3dec05886fe83cb460478f81e4813307848f0868b06ca02641e08cb281331494298809883e3149447941e1804a0f4478941db931e160c6e641d18bde2ce20cfc61b1cda1a3c514417b8082079c5698e6d157905ce27680a682cb037c053402982ca00a2062ccdb19c2324c6348bd7018a1114008411d99e60c341468bdd19ca09b408e416d828208e48774169847e0db20a4c677043504b60048242823b00240fd8531025903be30d8009072e2cfc3488e1f0f4d038e004800a815700240448e1480d34184244843502d5013e0808348807719f408240318436013c29581da801305a4583811d043e05a401880ab071603bc034803b02da05ac7ed80e31b960024764804680770e740188069015603bc172811d071600ec7ed91e1029205ec59d894902e505ee4fb8e8d1cee20344308f030d66284c95289b280770edc0b9821f113e257c7618f6b033e463c01d41738c322cec50289f716a501a6055803102d2047410f80ef22ba05ac034416d9dd605ac0b680e281df047410f839b1d6a1acc78188571c3a03bc1cd8eb50d663c0c42b8e1d006205cc59d86c7244e28720b9c39b1d6a1acc78188571c3a02ac1c5817b02e6454c1db81d082e702ac12c838b06ca07841db83e107ba0e1468781731b9507860bd839b1d6a1acc78188571c3a074638f897e82f70e6c75a86b31e06215c402883f10be1fe423f84571c3a217440087bf01560e2c37581551d863bb47b78365076e0b4c38f88d7230229f46e58ba919aa1b348a48329064e0d5c3ae85cd222a15142d482270a7a3d8c6408f5b035a07040c681d11cbd03be1cd8031023a02ac1ce838b1386272c077871f1d86268208ec03107360e7408e817b03c23ad44e18fbd10ae201441f827083c302ac8f8817b023a00c41ce895b12ae3ef442b895d12a905ee08e80ab02d20e6c1ce89bd23e2253a08ec16901560e6c1c5825923de04740bd8385029225c40558025045615941cd8eb50d6600c47818857100a39dc4bb417b823a02ac8f7838b20d225ec055811d23de05ec7b782d3076e0e6c0b48971073602ac1c5906912da0e6c75a86b31e06217440087bf0d9a0c9c8a4853103fe17348d49279073625e20bdc0ab0736) (ReplayFast.packedGroup 6 0xcbc079403b806249240ba8142806b439c702402f87862c62012c36503e2372a00fc07524a1007614e82930001005e10188808027090c0eb8b9100261acc34480d30115004e299817f002600740028031002d007630981670c2600c4573868d1499005e4878ae112220dec52140159cda0102009c0410a4a0562000ce55000100460e6814508ce15740b181d9001500062998001019e0544012920d00b2004439b8edd03921a9c0af8013231e02ca009c03b02a21cdc35481b50dea00bc0f88013015900460a8920d004a000406780150022005c00e8d29085900760e681f108c6340a00bc011002a033c00080170d4e1c94031816517e5005e0e2805902a2009421a86f50e5e004c69589c5015a073436182e9062606c400e80810295004e02a8e43010a0832008c015019e016400081510dea004c0e2801100aa390c2ad80850d4e0834397401180b207147d38d1302a2483401284351a56029c056872503e20bd436182e9036200740c78133007e3d44040805d01aa2fc4025822f0ce20fbc73080a1002209046474013802a033c02c8151241a000421a86f50376004c35186a717a201b47798b91003e0114056801707de00d2022c0cf00b2480c286403590b216b200fc1510d4e1cbc351811d232e028c6954013837600540a8920d004a0004067853b0aaa156c302818f0322004c00f82e9005f04cc1d681eb09ce090c1558b19056203ba00fc0b700ce07640f8826302520a4400f802f0b1e2fec4f18c7e805f2f7c60e803524b5007e663858f19a5004e0008015019e15540c78ab90322156c233860d037601640a8920d004a14ec00f872f002607640f88263015a2f3411b81a50a1a13dc32f821b0866112c0238c3b172a04843a5875901c21e243b2802f008a163c6634045a136036c0a7402f99a6426c5fd401f819e15540c8855b08ce06ec00a805902a24834000853b0e4a029c03d850d09ee048403780e1059203a413181f117b20b1466981f7208d0056067805902a2483437a8365231e301c36182e900920c2c00f8b8f1e42005407d8725178201ea00fc151241a0d941858309180e033c21a805908521b0c17a918f000214ec37a81c500c634fc1458fa70d4e007c0398087010a2f2c3979089024a08340178fb71df219c401f804521ee03545f8833d1a12031404c8759002216443b289348093033c0a8920d06ca0ba402c80510091016600d8058809305440678001241a463c03186a7038a0d9417486c3180e10d469f8fa7010e064c00e8407061a01242734063a512057c69f40519a522e3c07d80a48003033c0a8800100a2475c2aa85571d3a143c5828533046606a404183d1012a051c8c78c0700c6462c27b820e812b075404a81cd03e236c204ac5570aaa025435386ad23ae10d40638313022e0b240ad805d0096096c075834a81070004067805123ae3a741db80830716090c5c882ab160e2c6458486190d364ae2028c0cf00a206241a7405183120142051c54d0039014600080510d5a060c05180dd0399028e35381830002033c21a854d0d46007435680a301bb03f418a40a382a21cbc00080cf0aba061c14c80a280a30004067843502a21bd4944855b08e6119c0c3818300a21cbc10081cd014703f41b281f11b6631ec8f2806901ba08dc0d282351b562ffc96f8d6f035214546568db5177a449a028c6a90dba1c9418a80508003033c0a8873707aa384405183631dba1aa4353804b1f32060c0c4831506ca07340f880011b5236cc6678dad04862e441558b070a3a129c1dc83750c32048c55f40eb80120922067c1570a6502be0ca8197232902a6404885d1fca074202ac0870966390a011c3a104de02a401180af019e087401181ef02b2141408681e70bfa07d402a8532819f03ac06780a9004602bc08691ab04320b4c35480f901ee2ce429381ec81f30edc776822081ef08b41b281f10d8e08ec744886b10d21efc40086e90b9a03dc09f81311e3608f40ff81da81ef17cc8bc824d00862e9a067c0a9047603ac78188571c3a05247868b18815f0e9c920835b01ee0bac02140a9843a06bc0f14023874e00c406780230062057409d80a9035e057458381190c6e0e9c0ae813b01521b1c1db8e8910da20a4935886f0e9e138c018805705720fb407c40a98062078c0f781f90c6e115c0548829015e49aa09dc031074e015c920816125a20d3c35286a905d60edc2b2813b03c607e40f386370c2a138c36981cf102504ee09d81af8a6207a209dcb07117621b441485311be617342e7862b0b9204ea067c1751d6a08ec0674175874e027604e80e2819f096406781d3006206bc0ae8b1903e246ac55381e102ea173431586a50d520bac2e441e18e0e05261db81199dda14ca086c259019f3df42994051839a002a003c1490a6604640aa810d0216001c08083cd00be07841b9805102d6055c00d40518a66014406740078446001c1b24223829214cc02883d68293087c0a482330a65052610f814906ca14cc2d28058800f0e8c00340cf843e3a5203ec0cf10ae38ec42f87b31d5e26a478e8a24807b00f404e853100f9087600483a7049d03ce0798194819300241d680c883e307c430140318ca600c2064c653019102e632980b88127024c7fe417382e63ff2021c0431ff9007600e8ffc801f003c7fe4125824a3ff209ac6530269))) (q (q (ReplayFast.packedGroup 6 0x3b640688e4f0426017a008c001001a001408980150a66087c001809f038600441e6800f801e0092008c001001a14cc00a80050226027c0e1821f19be0004047400d800214cc10f81b902ee3a441274005800214cc10f8005001a06cc6328179198500360008005043e00346328cc3031e0072006c001002a14cc10f81bf001a004400c8195027a160c7178199032a000c0108ed91c9e07f4499401980020044006821f0a6606fc00c818f190a2dfc0198a548033000410f8533037a00540df824f032600642c1805b0dee151c19d801b1ac50046000821f0a6600540df8d2118e6004400dc18f0a6606fc0de801500b6094c00b40118002087c2998015037e348400d8582801b000410f8015001a31cc0c5818d00210036000821f002a0034008818b191500460008096801b000410f8533037e06340c880111909001600080150a66087c0068027005606f40df8c25000a316c0148191002100a6000821f0a6606f400a8c1901ca040c68b819300522f22015c001043e14cc00680270206005464f8c17192a03947d38bd503260304014c38b0059009e0d981b7182d003600080150a66087c00681b90366327c65c8cc302fa00461f0824e801b00040818015004e093c01580310b0600040c8821f25b20364299809f03860034035811b028200940748060801b000429980290dee087c96c80d9000600340b4819d24aa0ebc03f8011013609840f2400d800214cc01486f7043e4b645448df1000600d46ee86ad006e00346f584af0546294201bc003032e05ec0cf8e6f00be2f04105403588e6119c05781fc8063000400a821f013e345c01a8ccb00622f9a01ac001020600540ca821f006a33645c2803314b900d6000821f013e005468b803116e63014272803387ce00342c180df000615742a484f7002e01bc065403181ca00b2015c001004e093c00a8533043e06fc64f8c95017603940158bd5005b00042b285830a76411c121868b020a2e42015c1911985009e0008103002a14cc10f838b0326009c0df8c9f192a362403c83eb19620fb4006802b238202d43bc836f071e1e5c06b83d719460ccc8518ca680570bec06b8ca2804f000408180150716064c04f8533043e070c0138ccb07c23362013c0010716040c00a821f005a34841f58dbd0056009a016c00101ca01e41c5809f0206005410f8371029a1e343bb8899005a0f84687402d8002087c0b681df005705048c58ed50662035c18c4015800200540c4801d825a093a00ac0010b06000429981a7034206ac0d6821f0a76005418e801d000a336465c891301ce1e343c0812f02290076299801b8052005e0008aea802b000429981ad0052087c00a81f106ca02446de40158a6606b401481a7034206ac00a800105ea14ec299802b0122000410f800519b232e46428079025e0cf200ac0010a6600a410f824f1bd6000400480328027055c2be801a800b000410f8c4a8003090c29980130012000400280150046000c12b80cd160e030c643804100722b8a009c001000a005401180030ace14cc02082570072351a000c5330006000459c8005002a008c465853100262bea00ac299000b14cc00a8b91000a000c00091f100820acc09686ff10ae20148ab81dc802b14c45c880050006000459c85690006000459c802316321a3c4f48517016100160028b9080270adc530821715a500160018001000a01040098afb15ce455c406886100123f92009c0050082000c00081dd0012010400a8215127a186c15986b9160e0cbc4f8400580260aac00280030002253401c8857100a14c42958873002e2afa009c52b000a0aac00180010026116c3598009201202a404488570f76200440a88051cfa3ccc2a186950d3a03b409c89190395004e001800110e500160018001053d000e29982430006004c15b80050012015c924800300262cec30992c910ae387401781351d1622941d386d10b3e21dc5294013800a004c01d8af71a7602aa009c0130c2600dc002801d10aa4b9a00ec0090c261c0442f87b311aa3abc5104013800a002402b9249075a00dc0a94005800a004c001c0090c26000c0168031000a481400e8109160e1c0442f87f9105212048f98ca501920024309870110be20a4273927d00f900b6001800900ae0eb401e4003801201140018031074e015a001c045007e2c1c27180090006015c9248045007e098c0ab853b008e0b0401a81890322063c0168cdd13ce3022016c2b90582492401f826302ae439c2be80690092066c0ab853b058a496c671904713c6039c0168c1280930f9c6918bea806b055c91c8034808f002400682750506382437b86330c1e11b44444003808a00fc58380090c26001400e870110be20a48f98ca5013a000c7048047065618cc906816e800700743098009008a00fc583870110be20a48f988571c7621743dd87f9000a439c2bf826302ae14ec15682c1057e000c76e80f503121aec140834d10ea07ac0268f870d4e08aa001c481076e0f4c103837706f217e42ff82550cae11ec23e808d0882496c823876501c2000c07280e70eb2049c0888c110376318a023c0090c261c0470488570bf218ec0878e3b12863292022c009008a017c0ec9249000a481400e84e70256439c15d8d7e808b00c49248142807f31ac04d84670aba1bdc0ab929501fe1a8c35380b900ca) (ReplayFast.packedGroup 4 0x5c40c48c8b1816337c03b80e5029e1e343c787810ee2211c86a8cc30346316a00ac00f002a163c6994015801e15ac000817d031e06442b2858f0a6214dc67182c518e601dc82f80e521fd003e3638243001e17a47878718801f090c8138b18800f000c00c846d0afa0824815850f0d5a055c91c801302aa005400d8133171e001c1b0835f1df2024c454800e8037000c236857d041240ac35386ad0026006c0dd8081035202fc0b9804e8037000c236857d041240ac35386ad0d46004c0aa86f701e2134c10881011e9a041c10280bf256201c200cc00302ae48e421e8042800f000c00381c7031204b4000c001049d003e00081f2801b000410f4005801e00340008533000a480c0078b910d16090c321807511ca002415587df017a300c0118a04802b00041eb400f80020014299898f24062c1c007811f008200247fc88571c3a00442b88a3e80230004345400f8ada2e42006c12d001900160968001000a160c2ae8565001b0004121868b17222c24740801e800b00042c18001001a001408980150a66087c0018157032a4b645448df104861a2c73985d9063a003c155400d8002005410f8d33000200340c58015012d0036000821f0a66003400a81990032004462d81c11c5d0066001830b1db20d94727801903f63df200cc0030616)) (q (ReplayFast.packedGroup 2 0x33c00092390a650006008800b0002090c004802f0156003c5308afb026e215a005c5330022002c58c824300020f0c32280ab001e215c70e8f4515a5003e004826480172c641e6800500220f0c00182430012002c6f5818902d6042c02940018022090c0048005093a0004007856b0ade14cc00a8181030a) (ReplayFast.packedGroup 1 0x680050a66000400c80170006000400c801300be001c004824300160624071400b800215f40cd40098002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25418 : (runProg 6 (evenMask 217) (s25418,get4 s25418 0) p25418).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h44 h46 h48 h64 h78 h87 h96 h106 h107 h112 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s25418 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3710,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z922,(R Z5164 u107 107),Z922,Z922⟩,⟨(R u65 Z1698 65),(R Z6847 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2736 53),(R Z7832 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4114 u15 15),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1116,(R Z5331 u107 107),Z1116,Z1116⟩,⟨(R Z1950 u46 46),(R Z7127 u64 64),(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z2907⟩,⟨⟨Z436,(R Z4478 u107 107),Z436,Z436⟩,⟨Z1311,(R Z5584 u124 124),Z1311,Z1311⟩,⟨Z2083,(R Z7433 u64 64),Z2083,Z2083⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u78 Z690 78),(R (R Z4957 u15 15) u107 107),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1495,Z6193,Z1495,Z1495⟩,⟨Z2447,(R Z7648 u46 46),Z2447,Z2447⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3793,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z973 4),(R Z5207 u87 87),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1787,Z6940,Z1787,Z1787⟩,(R u117 Z2781 117)⟩,⟨⟨(R Z302 u15 15),(R Z4194 u87 87),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1135,(R (R Z5387 u107 107) u124 124),Z1135,Z1135⟩,⟨Z1982,Z7209,Z1982,Z1982⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z543 u107 107),(R (R Z4578 u106 106) u124 124),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1347,(R Z5723 u107 107),Z1347,Z1347⟩,⟨(R u44 Z2198 44),(R Z7460 u64 64),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3237⟩,⟨⟨Z735,(R Z5035 u15 15),Z735,Z735⟩,⟨Z1531,(R Z6492 u64 64),Z1531,Z1531⟩,⟨(R u114 Z2601 114),(R Z7682 u46 46),(R u114 Z2601 114),(R u114 Z2601 114)⟩,Z3503⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3835,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5260 u87 87),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1834 4),(R Z6991 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u4 Z345 4),(R Z4250 u87 87),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 Z1202 32),(R Z5469 u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2014,(R Z7287 u46 46),Z2014,Z2014⟩,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z580 68),(R Z4724 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1384,(R Z5781 u106 106),Z1384,Z1384⟩,⟨(R Z2318 u46 46),(R Z7511 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨Z751,(R Z5079 u107 107),Z751,Z751⟩,⟨(R u32 Z1560 32),Z6719,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2659,(R Z7717 u64 64),Z2659,Z2659⟩,Z3577⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3878,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1070 u87 87),(R (R Z5289 u87 87) u124 124),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u53 Z1891 53),Z7038,(R u53 Z1891 53),(R u53 Z1891 53)⟩,Z2890⟩,⟨⟨Z387,(R Z4358 u124 124),Z387,Z387⟩,⟨(R u57 Z1254 57),(R Z5539 u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u48 Z2041 48),Z7395,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R (R Z3050 u107 107) u124 124)⟩,⟨⟨(R u78 Z635 78),(R (R Z4926 u15 15) u87 87),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1423,(R Z5829 u124 124),Z1423,Z1423⟩,⟨(R u78 Z2394 78),(R Z7596 u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3372⟩,⟨⟨(R u65 Z845 65),(R Z5138 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1609 32),Z6783,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2699,(R Z7767 u64 64),Z2699,Z2699⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3737,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z940,Z5183,Z940,Z940⟩,⟨Z1712,(R Z6873 u64 64),Z1712,Z1712⟩,⟨(R u117 Z2744 117),(R Z7842 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4134,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1121,(R Z5353 u106 106),Z1121,Z1121⟩,⟨Z1961,(R Z7162 u64 64),Z1961,Z1961⟩,Z2911⟩,⟨⟨Z464,Z4510,Z464,Z464⟩,⟨Z1325,(R (R Z5669 u106 106) u124 124),Z1325,Z1325⟩,⟨(R u57 Z2100 57),(R Z7440 u46 46),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3199⟩,⟨⟨(R u78 Z694 78),(R Z4977 u15 15),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1499,Z6307,Z1499,Z1499⟩,⟨(R Z2451 u112 112),Z7654,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3800,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z982 4),(R (R Z5213 u87 87) u107 107),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1813 u107 107),(R Z6958 u64 64),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u117 (R u114 Z2785 114) 117)⟩,⟨⟨(R Z307 u15 15),(R (R Z4214 u87 87) u106 106),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1151,Z5410,Z1151,Z1151⟩,⟨Z1995,Z7228,Z1995,Z1995⟩,(R u121 Z2938 121)⟩,⟨⟨(R u4 Z548 4),(R (R Z4609 u107 107) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1364,(R Z5744 u124 124),Z1364,Z1364⟩,⟨(R u48 (R u44 Z2247 44) 48),(R Z7473 u64 64),(R u48 (R u44 Z2247 44) 48),(R u48 (R u44 Z2247 44) 48)⟩,Z3247⟩,⟨⟨Z739,(R Z5062 u87 87),Z739,Z739⟩,⟨Z1535,(R Z6529 u64 64),Z1535,Z1535⟩,⟨(R u114 (R Z2608 u113 113) 114),Z7688,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,Z3528⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3854,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,(R (R (R Z5268 u87 87) u106 106) u107 107),Z1023,Z1023⟩,⟨(R u68 Z1848 68),(R Z7005 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2833 117)⟩,⟨⟨(R u4 Z352 4),(R Z4274 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5473 u107 107),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2024,Z7299,Z2024,Z2024⟩,(R u57 Z3001 57)⟩,⟨⟨Z599,(R (R Z4904 u15 15) u87 87),Z599,Z599⟩,⟨Z1391,(R (R Z5786 u106 106) u124 124),Z1391,Z1391⟩,⟨Z2323,(R Z7565 u64 64),Z2323,Z2323⟩,Z3319⟩,⟨⟨Z755,Z5086,Z755,Z755⟩,⟨Z1568,(R Z6730 u64 64),Z1568,Z1568⟩,⟨(R Z2663 u113 113),(R Z7727 u46 46),(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3882,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1088,(R Z5309 u87 87),Z1088,Z1088⟩,⟨(R u117 Z1907 117),Z7065,(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z2894⟩,⟨⟨(R u1 Z401 1),(R Z4381 u106 106),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1271 121),(R Z5549 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2059,(R Z7410 u64 64),Z2059,Z2059⟩,(R Z3074 u64 64)⟩,⟨⟨Z645,(R (R (R Z4934 u15 15) u87 87) u124 124),Z645,Z645⟩,⟨(R Z1444 u124 124),(R Z5867 u124 124),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u48 Z2403 48),(R Z7627 u46 46),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3380⟩,⟨⟨(R Z859 u113 113),(R (R Z5148 u106 106) u107 107),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u32 Z1617 32),Z6800,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u53 Z2721 53),(R Z7791 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z952,(R Z5190 u124 124),Z952,Z952⟩,⟨(R Z1736 u50 50),Z6895,(R Z1736 u50 50),(R Z1736 u50 50)⟩,Z2753⟩,⟨⟨Z251,(R Z4150 u106 106),Z251,Z251⟩,⟨Z1125,(R (R Z5373 u106 106) u107 107),Z1125,Z1125⟩,⟨Z1966,Z7182,Z1966,Z1966⟩,(R u57 Z2918 57)⟩,⟨⟨(R Z490 u106 106),(R Z4543 u124 124),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1335,(R Z5705 u124 124),Z1335,Z1335⟩,⟨(R (R Z2131 u106 106) u107 107),Z7444,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3207⟩,⟨⟨(R u78 Z698 78),(R (R Z5017 u15 15) u106 106),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u32 Z1504 32),Z6379,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u48 Z2463 48),Z7661,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3488⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3823,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z5226 u87 87) u107 107),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1817 u107 107),Z6975,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u117 Z2789 117)⟩,⟨⟨Z329,(R (R Z4220 u87 87) u107 107),Z329,Z329⟩,⟨(R u32 Z1184 32),Z5420,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2004,(R Z7247 u64 64),Z2004,Z2004⟩,Z2946⟩,⟨⟨(R u4 Z557 4),(R Z4614 u107 107),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1370,(R (R Z5757 u106 106) u107 107),Z1370,Z1370⟩,⟨(R u48 (R u44 Z2254 44) 48),(R Z7483 u46 46),(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,Z3259⟩,⟨⟨Z743,(R Z5069 u87 87),Z743,Z743⟩,⟨(R u78 Z1545 78),Z6545,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2613,(R Z7693 u46 46),Z2613,Z2613⟩,Z3538⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3861,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1038 53),(R (R Z5276 u87 87) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1860 68),(R Z7018 u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2846 117)⟩,⟨⟨(R u68 Z366 68),(R Z4303 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z5479 u107 107),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2028,(R Z7349 u46 46),Z2028,Z2028⟩,(R u57 Z3011 57)⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4910 u15 15),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1398,(R Z5794 u107 107),Z1398,Z1398⟩,⟨Z2334,Z7576,Z2334,Z2334⟩,Z3339⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R Z5099 u124 124),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1595,(R Z6747 u64 64),Z1595,Z1595⟩,⟨Z2672,(R Z7740 u64 64),Z2672,Z2672⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3886,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1100,Z5316,Z1100,Z1100⟩,⟨(R u117 Z1914 117),Z7079,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2898⟩,⟨⟨(R u65 Z418 65),Z4390,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R Z5555 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2068,Z7423,Z2068,Z2068⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u78 Z681 78),(R Z4940 u15 15),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1450,Z5989,Z1450,Z1450⟩,⟨(R u48 Z2409 48),Z7634,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3386⟩,⟨⟨(R Z888 u50 50),(R (R Z5154 u106 106) u124 124),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R (R u32 Z1628 32) u64 64),Z6823,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u53 Z2725 53),(R (R Z7814 u46 46) u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z967,(R (R Z5198 u87 87) u106 106),Z967,Z967⟩,⟨(R Z1760 u106 106),(R Z6931 u64 64),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u53 Z2761 53)⟩,⟨⟨(R u78 Z268 78),(R Z4178 u124 124),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1130,(R (R Z5379 u106 106) u124 124),Z1130,Z1130⟩,⟨Z1974,Z7191,Z1974,Z1974⟩,(R u57 Z2926 57)⟩,⟨⟨(R Z518 u15 15),(R (R Z4555 u106 106) u107 107),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1339,(R Z5715 u106 106),Z1339,Z1339⟩,⟨(R u44 Z2190 44),Z7451,(R u44 Z2190 44),(R u44 Z2190 44)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u78 Z702 78),(R (R Z5024 u15 15) u107 107),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u32 Z1511 32),Z6469,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7672 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3495⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3829,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z5249 u87 87) u107 107),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u44 (R u4 Z1827 4) 44),(R Z6981 u64 64),(R u44 (R u4 Z1827 4) 44),(R u44 (R u4 Z1827 4) 44)⟩,(R u53 Z2809 53)⟩,⟨⟨(R u4 Z335 4),(R (R Z4242 u87 87) u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1191 32),Z5430,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2010,(R Z7264 u64 64),Z2010,Z2010⟩,(R u57 Z2952 57)⟩,⟨⟨(R u44 (R u4 Z564 4) 44),Z4706,(R u44 (R u4 Z564 4) 44),(R u44 (R u4 Z564 4) 44)⟩,⟨Z1375,(R (R Z5765 u106 106) u124 124),Z1375,Z1375⟩,⟨(R u44 Z2266 44),Z7495,(R u44 Z2266 44),(R u44 Z2266 44)⟩,Z3292⟩,⟨⟨Z747,Z5073,Z747,Z747⟩,⟨(R u32 Z1554 32),(R Z6565 u64 64),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2645,Z7699,Z2645,Z2645⟩,Z3564⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3874,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u117 Z1058 117),(R (R (R Z5282 u87 87) u107 107) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1883 53),(R Z7031 u46 46),(R u53 Z1883 53),(R u53 Z1883 53)⟩,(R Z2881 u64 64)⟩,⟨⟨(R u68 Z373 68),Z4314,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1244 57),(R Z5507 u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u48 Z2032 48),(R Z7369 u64 64),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u78 Z631 78),(R Z4917 u15 15),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1407 32),(R (R Z5811 u107 107) u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2346,Z7586,Z2346,Z2346⟩,Z3353⟩,⟨⟨Z811,Z5113,Z811,Z811⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z6778 u64 64),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2691,Z7756,Z2691,Z2691⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4081 u15 15) u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1108,Z5323,Z1108,Z1108⟩,⟨Z1943,(R Z7117 u64 64),Z1943,Z1943⟩,Z2903⟩,⟨⟨(R u65 Z427 65),(R Z4411 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1302,Z5562,Z1302,Z1302⟩,⟨Z2079,Z7428,Z2079,Z2079⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 Z685 78),(R Z4947 u15 15),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1470,(R Z6100 u64 64),Z1470,Z1470⟩,⟨Z2418,Z7641,Z2418,Z2418⟩,Z3417⟩,⟨⟨(R u114 Z899 114),(R Z5160 u107 107),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u1 Z1663 1),(R Z6835 u46 46),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2729 53),(R Z7822 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3729,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z928,Z5168,Z928,Z928⟩,⟨(R u65 Z1700 65),Z6850,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2737 117),(R Z7837 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4122 u87 87),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1117,Z5336,Z1117,Z1117⟩,⟨Z1951,(R Z7136 u64 64),Z1951,Z1951⟩,Z2908⟩,⟨⟨Z440,Z4498,Z440,Z440⟩,⟨Z1313,(R Z5585 u124 124),Z1313,Z1313⟩,⟨(R u57 Z2086 57),Z7434,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3183 u46 46)⟩,⟨⟨(R u78 Z691 78),(R (R Z4963 u15 15) u124 124),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1496,Z6253,Z1496,Z1496⟩,⟨(R (R Z2448 u107 107) u112 112),Z7649,(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3794,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z976 4),(R Z5208 u87 87),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1788,Z6943,Z1788,Z1788⟩,(R u117 Z2782 117)⟩,⟨⟨(R Z303 u15 15),(R Z4198 u87 87),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1137,(R Z5388 u107 107),Z1137,Z1137⟩,⟨Z1984,(R Z7214 u64 64),Z1984,Z1984⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z544 u107 107),(R (R Z4579 u106 106) u124 124),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1349,(R Z5724 u107 107),Z1349,Z1349⟩,⟨Z2207,(R Z7467 u64 64),Z2207,Z2207⟩,Z3243⟩,⟨⟨Z736,(R (R Z5048 u15 15) u124 124),Z736,Z736⟩,⟨(R u78 Z1532 78),Z6493,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u114 Z2602 114),(R (R Z7684 u46 46) u64 64),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3837,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z5265 u87 87) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u44 (R u4 Z1836 4) 44),(R Z6997 u46 46),(R u44 (R u4 Z1836 4) 44),(R u44 (R u4 Z1836 4) 44)⟩,(R u53 Z2820 53)⟩,⟨⟨(R u4 Z346 4),Z4254,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1205,(R (R Z5470 u106 106) u124 124),Z1205,Z1205⟩,⟨Z2016,(R (R Z7289 u46 46) u64 64),Z2016,Z2016⟩,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R u68 Z583 68),(R Z4726 u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1387,(R (R Z5783 u106 106) u124 124),Z1387,Z1387⟩,⟨(R Z2319 u46 46),Z7528,(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨⟨Z752,Z5080,Z752,Z752⟩,⟨(R u32 Z1562 32),Z6720,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2660 u113 113),(R Z7719 u46 46),(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3879,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1076,(R Z5290 u87 87),Z1076,Z1076⟩,⟨(R u117 Z1900 117),Z7047,(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2891⟩,⟨⟨(R u1 Z389 1),Z4362,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),(R (R Z5542 u106 106) u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u48 Z2044 48),(R Z7396 u64 64),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u44 Z3060 44)⟩,⟨⟨Z637,(R (R (R Z4927 u15 15) u87 87) u106 106),Z637,Z637⟩,⟨(R Z1441 u96 96),Z5830,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z7601 u46 46),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3373⟩,⟨⟨(R u65 Z849 65),Z5143,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1611 32),Z6787,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u114 Z2704 114),(R Z7768 u64 64),(R u114 Z2704 114),(R u114 Z2704 114)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3738,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z941,(R Z5184 u124 124),Z941,Z941⟩,⟨Z1723,(R (R Z6880 u46 46) u64 64),Z1723,Z1723⟩,⟨(R u117 Z2745 117),(R (R Z7850 u46 46) u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4142,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1122,(R Z5360 u124 124),Z1122,Z1122⟩,⟨Z1963,(R (R Z7169 u46 46) u64 64),Z1963,Z1963⟩,(R u57 Z2914 57)⟩,⟨⟨(R Z466 u14 14),(R Z4514 u106 106),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1326,(R (R Z5677 u107 107) u124 124),Z1326,Z1326⟩,⟨(R u57 Z2102 57),Z7441,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3200⟩,⟨⟨(R u78 Z695 78),(R Z5010 u15 15),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1500,Z6309,Z1500,Z1500⟩,⟨(R (R Z2452 u107 107) u112 112),(R Z7656 u46 46),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,Z3443⟩⟩,⟨⟨⟨Z35,Z3801,Z35,Z35⟩,⟨(R u4 Z984 4),(R (R Z5219 u87 87) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1814,Z6965,Z1814,Z1814⟩,(R u117 (R u114 Z2786 114) 117)⟩,⟨⟨Z316,(R (R Z4217 u87 87) u107 107),Z316,Z316⟩,⟨Z1153,(R Z5415 u124 124),Z1153,Z1153⟩,⟨Z1998,(R Z7237 u64 64),Z1998,Z1998⟩,(R u121 Z2941 121)⟩,⟨⟨(R u4 Z551 4),(R (R Z4610 u107 107) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1367,(R Z5750 u124 124),Z1367,Z1367⟩,⟨(R u48 (R u44 Z2248 44) 48),(R Z7475 u46 46),(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,Z3256⟩,⟨⟨Z740,(R (R Z5063 u87 87) u106 106),Z740,Z740⟩,⟨(R u78 Z1536 78),Z6533,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7689,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,Z3531⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3858,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z5273 u87 87) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1851 68),(R Z7008 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2834 117)⟩,⟨⟨(R u4 Z353 4),(R Z4275 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z5476 u107 107),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2025,(R Z7306 u64 64),Z2025,Z2025⟩,(R u57 Z3002 57)⟩,⟨⟨Z619,(R Z4905 u15 15),Z619,Z619⟩,⟨Z1393,(R (R Z5787 u106 106) u124 124),Z1393,Z1393⟩,⟨Z2325,Z7567,Z2325,Z2325⟩,Z3323⟩,⟨⟨Z757,Z5087,Z757,Z757⟩,⟨Z1571,Z6734,Z1571,Z1571⟩,⟨(R Z2665 u113 113),(R (R Z7729 u46 46) u64 64),(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3883,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1090,(R (R Z5310 u87 87) u124 124),Z1090,Z1090⟩,⟨(R u117 Z1909 117),(R Z7067 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2895⟩,⟨⟨(R u1 Z402 1),(R Z4382 u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1274 121),(R Z5550 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2060,Z7411,Z2060,Z2060⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z651,(R (R Z4935 u15 15) u87 87),Z651,Z651⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5869 u124 124),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u48 Z2404 48),(R (R Z7629 u46 46) u64 64),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3382⟩,⟨⟨Z864,(R Z5149 u106 106),Z864,Z864⟩,⟨(R u32 Z1618 32),Z6803,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u53 Z2722 53),(R (R Z7793 u46 46) u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z958,(R Z5191 u124 124),Z958,Z958⟩,⟨(R Z1738 u50 50),(R Z6900 u64 64),(R Z1738 u50 50),(R Z1738 u50 50)⟩,(R u53 Z2755 53)⟩,⟨⟨(R Z253 u14 14),(R Z4154 u107 107),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1126,(R Z5374 u106 106),Z1126,Z1126⟩,⟨Z1968,Z7185,Z1968,Z1968⟩,(R u57 Z2920 57)⟩,⟨⟨Z493,Z4546,Z493,Z493⟩,⟨Z1336,(R (R Z5708 u106 106) u107 107),Z1336,Z1336⟩,⟨(R u44 Z2140 44),Z7447,(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3208⟩,⟨⟨(R u78 Z699 78),(R (R (R Z5018 u15 15) u106 106) u124 124),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1505,Z6409,Z1505,Z1505⟩,⟨(R u48 (R u44 Z2472 44) 48),(R Z7666 u64 64),(R u48 (R u44 Z2472 44) 48),(R u48 (R u44 Z2472 44) 48)⟩,Z3489⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3826,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z990 4),(R Z5231 u87 87),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1818,Z6976,Z1818,Z1818⟩,Z2806⟩,⟨⟨(R Z330 u87 87),(R Z4222 u87 87),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1186,(R Z5421 u106 106),Z1186,Z1186⟩,⟨Z2007,Z7248,Z2007,Z2007⟩,(R u57 Z2947 57)⟩,⟨⟨(R u4 Z560 4),Z4694,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1372,(R (R (R Z5758 u106 106) u107 107) u124 124),Z1372,Z1372⟩,⟨(R u48 (R u44 Z2255 44) 48),(R (R Z7485 u46 46) u64 64),(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,Z3260⟩,⟨⟨Z744,(R (R Z5070 u87 87) u124 124),Z744,Z744⟩,⟨(R u78 Z1546 78),(R Z6553 u46 46),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2623,Z7694,Z2623,Z2623⟩,Z3540⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3866,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1039 53),(R (R Z5277 u87 87) u107 107),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1863 68),(R Z7021 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2859⟩,⟨⟨(R u68 Z367 68),Z4306,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1235,(R Z5485 u124 124),Z1235,Z1235⟩,⟨Z2029,Z7350,Z2029,Z2029⟩,(R u57 Z3012 57)⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4911 u15 15) u106 106),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 Z1399 32),(R Z5795 u107 107),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2342,(R Z7577 u64 64),Z2342,Z2342⟩,Z3341⟩,⟨⟨(R u78 Z785 78),(R Z5106 u107 107),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1598,Z6758,Z1598,Z1598⟩,⟨Z2673,Z7746,Z2673,Z2673⟩,Z3596⟩⟩,⟨⟨⟨Z175,Z3903,Z175,Z175⟩,⟨Z1103,(R Z5317 u106 106),Z1103,Z1103⟩,⟨(R u117 Z1917 117),(R Z7081 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,Z2899⟩,⟨⟨(R u65 Z421 65),Z4406,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1282,(R (R Z5556 u107 107) u124 124),Z1282,Z1282⟩,⟨Z2072,Z7424,Z2072,Z2072⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u78 Z682 78),(R (R Z4942 u15 15) u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1459,(R Z6028 u64 64),Z1459,Z1459⟩,⟨Z2412,Z7637,Z2412,Z2412⟩,Z3412⟩,⟨⟨Z892,(R Z5155 u106 106),Z892,Z892⟩,⟨(R (R u32 Z1629 32) u64 64),Z6826,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u53 Z2726 53),(R Z7817 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3784,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z968 u87 87),(R (R Z5199 u87 87) u107 107),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1765,Z6934,Z1765,Z1765⟩,(R u53 Z2762 53)⟩,⟨⟨(R u78 Z274 78),Z4182,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1131,(R Z5380 u106 106),Z1131,Z1131⟩,⟨Z1975,Z7192,Z1975,Z1975⟩,(R u57 Z2927 57)⟩,⟨⟨Z525,(R (R Z4556 u106 106) u107 107),Z525,Z525⟩,⟨Z1340,(R Z5717 u107 107),Z1340,Z1340⟩,⟨(R u44 Z2193 44),(R Z7452 u64 64),(R u44 Z2193 44),(R u44 Z2193 44)⟩,(R Z3233 u64 64)⟩,⟨⟨Z732,(R (R (R Z5026 u15 15) u107 107) u124 124),Z732,Z732⟩,⟨(R u32 Z1513 32),Z6471,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7674 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3498⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3830,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z5255 u87 87) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1828 4),Z6985,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2810 53)⟩,⟨⟨(R u4 Z339 4),(R (R Z4243 u87 87) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1197 32),(R Z5455 u107 107),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2011,Z7272,Z2011,Z2011⟩,(R u57 Z2953 57)⟩,⟨⟨(R u44 (R u4 Z566 4) 44),Z4714,(R u44 (R u4 Z566 4) 44),(R u44 (R u4 Z566 4) 44)⟩,⟨Z1377,(R Z5767 u106 106),Z1377,Z1377⟩,⟨Z2295,Z7499,Z2295,Z2295⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨Z748,Z5074,Z748,Z748⟩,⟨(R u32 Z1555 32),(R Z6568 u64 64),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2646,(R Z7701 u46 46),Z2646,Z2646⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3875,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1059 117),(R (R Z5283 u87 87) u107 107),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1885 53),(R (R Z7033 u46 46) u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R Z2883 u64 64)⟩,⟨⟨(R u68 Z377 68),(R Z4330 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1245 57),Z5528,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2033,Z7385,Z2033,Z2033⟩,(R u121 Z3036 121)⟩,⟨⟨(R u78 Z632 78),(R (R Z4918 u15 15) u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1413 32),(R (R Z5814 u107 107) u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2347,(R Z7587 u64 64),Z2347,Z2347⟩,Z3355⟩,⟨⟨(R u1 Z814 1),Z5127,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1604 u87 87) u96 96),Z6779,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R Z2692 u50 50),(R Z7758 u64 64),(R Z2692 u50 50),(R Z2692 u50 50)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4083 u15 15) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1110,Z5325,Z1110,Z1110⟩,⟨(R Z1945 u46 46),Z7118,(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z2904⟩,⟨⟨(R u65 Z428 65),Z4414,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1305,(R Z5563 u124 124),Z1305,Z1305⟩,⟨(R Z2080 u112 112),(R Z7430 u46 46),(R Z2080 u112 112),(R Z2080 u112 112)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u78 Z687 78),(R (R Z4949 u15 15) u124 124),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1471,Z6129,Z1471,Z1471⟩,⟨Z2441,(R Z7642 u64 64),Z2441,Z2441⟩,Z3420⟩,⟨⟨(R u114 Z908 114),(R Z5161 u107 107),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u65 Z1689 65),Z6836,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2731 53),(R Z7827 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3733,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z935,(R Z5169 u124 124),Z935,Z935⟩,⟨(R u65 Z1703 65),(R Z6855 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2740 117),(R (R Z7839 u46 46) u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4126,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1118,Z5338,Z1118,Z1118⟩,⟨Z1952,(R Z7144 u64 64),Z1952,Z1952⟩,Z2909⟩,⟨⟨(R Z461 u14 14),(R Z4502 u124 124),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1316,(R Z5660 u124 124),Z1316,Z1316⟩,⟨(R u57 Z2089 57),Z7435,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R u78 Z692 78),(R Z4964 u15 15),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1497,(R Z6292 u64 64),Z1497,Z1497⟩,⟨(R (R Z2449 u107 107) u112 112),Z7650,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3795,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z978 4),(R Z5211 u87 87),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1789,(R Z6945 u64 64),Z1789,Z1789⟩,(R u117 Z2783 117)⟩,⟨⟨Z304,(R Z4206 u87 87),Z304,Z304⟩,⟨Z1143,(R Z5389 u107 107),Z1143,Z1143⟩,⟨Z1986,Z7217,Z1986,Z1986⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z545 u107 107),(R (R Z4580 u106 106) u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1358,(R Z5729 u124 124),Z1358,Z1358⟩,⟨(R u48 (R u44 Z2243 44) 48),Z7468,(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,Z3244⟩,⟨⟨Z737,(R (R Z5054 u15 15) u124 124),Z737,Z737⟩,⟨Z1533,Z6509,Z1533,Z1533⟩,⟨(R u114 Z2606 114),(R Z7686 u64 64),(R u114 Z2606 114),(R u114 Z2606 114)⟩,Z3506⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3840,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5266 u87 87),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1837 4),(R Z7000 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2821 53)⟩,⟨⟨(R u4 Z347 4),Z4258,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1221,(R Z5471 u106 106),Z1221,Z1221⟩,⟨Z2021,(R Z7291 u64 64),Z2021,Z2021⟩,Z2999⟩,⟨⟨(R u68 Z586 68),(R Z4727 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1389,(R Z5784 u106 106),Z1389,Z1389⟩,⟨(R Z2320 u46 46),(R Z7530 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3317⟩,⟨⟨Z753,Z5084,Z753,Z753⟩,⟨Z1564,Z6721,Z1564,Z1564⟩,⟨(R Z2661 u113 113),Z7720,(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3880,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1079,(R Z5291 u87 87),Z1079,Z1079⟩,⟨(R u117 Z1903 117),(R Z7052 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2892⟩,⟨⟨(R u1 Z392 1),Z4374,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),(R Z5547 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u48 Z2050 48),Z7399,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u44 Z3066 44)⟩,⟨⟨Z641,(R (R (R Z4928 u15 15) u87 87) u107 107),Z641,Z641⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5835 u124 124),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2401,(R Z7604 u64 64),Z2401,Z2401⟩,Z3375⟩,⟨⟨(R u65 Z851 65),(R Z5145 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1612 32),Z6790,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u114 Z2705 114),(R Z7781 u64 64),(R u114 Z2705 114),(R u114 Z2705 114)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3739,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z942,Z5185,Z942,Z942⟩,⟨Z1734,(R Z6882 u64 64),Z1734,Z1734⟩,⟨(R u117 Z2751 117),(R Z7852 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4147,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1123,(R Z5363 u106 106),Z1123,Z1123⟩,⟨Z1964,(R Z7171 u64 64),Z1964,Z1964⟩,(R u57 Z2916 57)⟩,⟨⟨(R u78 Z472 78),Z4538,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1328,(R Z5684 u124 124),Z1328,Z1328⟩,⟨(R u121 Z2126 121),Z7442,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3205⟩,⟨⟨(R u78 Z696 78),(R (R (R Z5012 u15 15) u106 106) u107 107),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u32 Z1501 32),Z6361,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u48 (R u44 Z2459 44) 48),Z7657,(R u48 (R u44 Z2459 44) 48),(R u48 (R u44 Z2459 44) 48)⟩,Z3445⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3803,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z986 4),(R Z5221 u87 87),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1815 u107 107),(R Z6967 u46 46),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u117 Z2787 117)⟩,⟨⟨Z322,(R (R Z4218 u87 87) u107 107),Z322,Z322⟩,⟨Z1182,(R Z5416 u124 124),Z1182,Z1182⟩,⟨Z2000,Z7238,Z2000,Z2000⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z554 4),(R (R Z4611 u107 107) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1368,(R (R Z5753 u106 106) u107 107),Z1368,Z1368⟩,⟨(R u48 (R u44 Z2249 44) 48),Z7476,(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,Z3257⟩,⟨⟨Z741,(R (R Z5064 u87 87) u107 107),Z741,Z741⟩,⟨(R u78 Z1543 78),Z6537,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u114 (R Z2610 u113 113) 114),Z7690,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,Z3534⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3859,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u53 Z1032 53),(R (R (R Z5274 u87 87) u106 106) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1854 68),Z7010,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2835 117)⟩,⟨⟨(R u68 Z361 68),Z4282,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1231 u87 87),(R Z5477 u107 107),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2026,(R Z7342 u64 64),Z2026,Z2026⟩,(R u57 Z3003 57)⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4907 u15 15),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1394,(R Z5788 u106 106),Z1394,Z1394⟩,⟨Z2326,Z7568,Z2326,Z2326⟩,Z3331⟩,⟨⟨Z758,(R Z5092 u106 106),Z758,Z758⟩,⟨Z1591,Z6737,Z1591,Z1591⟩,⟨Z2666,(R Z7731 u64 64),Z2666,Z2666⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3884,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1093,(R (R Z5311 u87 87) u124 124),Z1093,Z1093⟩,⟨(R u117 Z1911 117),Z7071,(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2896⟩,⟨⟨(R u1 Z405 1),(R Z4383 u106 106),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1277 121),(R Z5551 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2062,Z7412,Z2062,Z2062⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u78 Z679 78),(R Z4937 u15 15),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5872 u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u48 Z2406 48),(R Z7631 u64 64),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3384⟩,⟨⟨Z885,(R Z5152 u106 106),Z885,Z885⟩,⟨(R u32 Z1620 32),(R Z6805 u64 64),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u53 Z2723 53),(R Z7795 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z964 u87 87),(R Z5193 u87 87),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u114 Z1744 114),Z6902,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u53 Z2756 53)⟩,⟨⟨(R Z254 u14 14),Z4158,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1127,(R Z5377 u106 106),Z1127,Z1127⟩,⟨Z1971,(R Z7187 u64 64),Z1971,Z1971⟩,(R u57 Z2921 57)⟩,⟨⟨(R Z514 u15 15),Z4550,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1337,(R Z5712 u106 106),Z1337,Z1337⟩,⟨(R u44 Z2151 44),(R Z7449 u46 46),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3209⟩,⟨⟨(R u78 Z700 78),(R (R Z5020 u15 15) u106 106),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1507,Z6425,Z1507,Z1507⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z7667,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,Z3491⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3827,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z5232 u87 87) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1822 4),(R Z6978 u46 46),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2807 53)⟩,⟨⟨(R Z332 u87 87),(R Z4234 u87 87),(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R u32 Z1187 32),(R Z5428 u124 124),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2008,(R Z7253 u46 46),Z2008,Z2008⟩,(R u57 Z2949 57)⟩,⟨⟨(R u44 (R u4 Z561 4) 44),(R Z4698 u124 124),(R u44 (R u4 Z561 4) 44),(R u44 (R u4 Z561 4) 44)⟩,⟨Z1373,(R (R Z5759 u106 106) u107 107),Z1373,Z1373⟩,⟨(R u48 (R u44 Z2259 44) 48),(R Z7487 u64 64),(R u48 (R u44 Z2259 44) 48),(R u48 (R u44 Z2259 44) 48)⟩,Z3261⟩,⟨⟨Z745,(R Z5071 u87 87),Z745,Z745⟩,⟨(R Z1548 u96 96),Z6557,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2635,Z7695,Z2635,Z2635⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3868,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u53 Z1043 53),(R (R Z5280 u87 87) u107 107),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1874 53),(R Z7023 u46 46),(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z2878⟩,⟨⟨(R u68 Z371 68),Z4309,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1239 57),(R Z5500 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2030,(R Z7352 u64 64),Z2030,Z2030⟩,(R u57 Z3013 57)⟩,⟨⟨(R u78 Z628 78),(R (R Z4912 u15 15) u107 107),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u32 Z1401 32),(R (R Z5808 u107 107) u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2344,Z7578,Z2344,Z2344⟩,Z3351⟩,⟨⟨(R u78 Z786 78),Z5111,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R (R Z1600 u87 87) u96 96),(R Z6763 u64 64),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R Z2689 u50 50),(R Z7747 u64 64),(R Z2689 u50 50),(R Z2689 u50 50)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4054 u15 15) u87 87),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1104,(R Z5318 u107 107),Z1104,Z1104⟩,⟨Z1924,(R Z7106 u64 64),Z1924,Z1924⟩,Z2901⟩,⟨⟨(R u65 Z422 65),(R Z4409 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,(R Z5557 u107 107),Z1288,Z1288⟩,⟨(R Z2077 u112 112),Z7425,(R Z2077 u112 112),(R Z2077 u112 112)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u78 Z683 78),(R (R Z4943 u15 15) u107 107),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1461,Z6061,Z1461,Z1461⟩,⟨Z2413,(R Z7639 u46 46),Z2413,Z2413⟩,Z3413⟩,⟨⟨Z895,(R Z5156 u106 106),Z895,Z895⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z6828 u64 64),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u53 Z2727 53),(R Z7819 u46 46),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3787,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z969 u87 87),(R Z5200 u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1770,Z6935,Z1770,Z1770⟩,(R u53 Z2763 53)⟩,⟨⟨Z277,Z4186,Z277,Z277⟩,⟨Z1132,(R Z5381 u106 106),Z1132,Z1132⟩,⟨Z1977,Z7195,Z1977,Z1977⟩,(R u57 Z2928 57)⟩,⟨⟨Z540,(R Z4570 u106 106),Z540,Z540⟩,⟨Z1341,(R Z5720 u107 107),Z1341,Z1341⟩,⟨(R u44 Z2194 44),Z7455,(R u44 Z2194 44),(R u44 Z2194 44)⟩,(R Z3234 u64 64)⟩,⟨⟨Z733,(R (R Z5027 u15 15) u107 107),Z733,Z733⟩,⟨(R u32 Z1515 32),(R Z6489 u64 64),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u114 Z2598 114),Z7675,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3500⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3832,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z5258 u87 87) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1831 4),Z6986,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2817 53)⟩,⟨⟨(R u4 Z340 4),(R (R Z4244 u87 87) u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1198,(R Z5461 u124 124),Z1198,Z1198⟩,⟨Z2012,(R Z7274 u46 46),Z2012,Z2012⟩,(R u57 Z2956 57)⟩,⟨⟨(R u68 Z574 68),Z4718,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1379,(R Z5779 u106 106),Z1379,Z1379⟩,⟨Z2308,Z7506,Z2308,Z2308⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨Z749,Z5076,Z749,Z749⟩,⟨(R u32 Z1557 32),Z6577,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2648,(R Z7704 u64 64),Z2648,Z2648⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3876,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1067 117),(R (R Z5284 u87 87) u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1887 53),(R Z7035 u64 64),(R u53 Z1887 53),(R u53 Z1887 53)⟩,(R Z2884 u64 64)⟩,⟨⟨(R u68 Z378 68),Z4350,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1248 57),(R Z5529 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2038 48),(R Z7387 u64 64),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u121 Z3038 121)⟩,⟨⟨(R u78 Z633 78),(R Z4919 u15 15),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1418,(R (R Z5815 u107 107) u124 124),Z1418,Z1418⟩,⟨(R u78 Z2383 78),Z7588,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3357⟩,⟨⟨(R u65 Z840 65),(R Z5128 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1607 32),Z6781,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u114 Z2693 114),(R Z7763 u46 46),(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4085 u15 15) u107 107),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1114,Z5326,Z1114,Z1114⟩,⟨(R Z1948 u46 46),(R Z7124 u46 46),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2905⟩,⟨⟨(R u65 Z430 65),Z4470,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1308,Z5564,Z1308,Z1308⟩,⟨(R Z2081 u112 112),Z7431,(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u78 Z688 78),(R Z4950 u15 15),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1484,Z6145,Z1484,Z1484⟩,⟨Z2442,Z7643,Z2442,Z2442⟩,Z3422⟩,⟨⟨Z911,(R (R Z5162 u107 107) u124 124),Z911,Z911⟩,⟨(R u65 Z1692 65),(R Z6838 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2732 53),(R (R Z7829 u46 46) u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3735,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z938,Z5171,Z938,Z938⟩,⟨(R Z1706 u113 113),(R Z6862 u64 64),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u117 Z2741 117),(R Z7841 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4130,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1119,Z5339,Z1119,Z1119⟩,⟨Z1954,Z7160,Z1954,Z1954⟩,Z2910⟩,⟨⟨(R Z462 u14 14),Z4506,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1317,(R (R Z5663 u106 106) u107 107),Z1317,Z1317⟩,⟨(R u57 Z2095 57),Z7438,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3196⟩,⟨⟨(R u78 Z693 78),(R (R Z4976 u15 15) u124 124),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1498,Z6305,Z1498,Z1498⟩,⟨(R (R Z2450 u107 107) u112 112),(R Z7651 u64 64),(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3799,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z980 4),(R (R Z5212 u87 87) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1790,Z6953,Z1790,Z1790⟩,(R u117 (R u114 Z2784 114) 117)⟩,⟨⟨(R Z306 u15 15),(R Z4210 u87 87),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1146,(R Z5394 u124 124),Z1146,Z1146⟩,⟨Z1994,(R Z7226 u64 64),Z1994,Z1994⟩,(R u121 Z2937 121)⟩,⟨⟨Z546,(R Z4586 u106 106),Z546,Z546⟩,⟨Z1363,Z5731,Z1363,Z1363⟩,⟨(R u44 Z2245 44),Z7471,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3245⟩,⟨⟨Z738,(R Z5057 u87 87),Z738,Z738⟩,⟨(R u78 Z1534 78),(R Z6517 u46 46),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u114 (R Z2607 u113 113) 114),(R Z7687 u64 64),(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,Z3527⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3841,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5267 u87 87),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u44 (R u4 Z1838 4) 44),Z7003,(R u44 (R u4 Z1838 4) 44),(R u44 (R u4 Z1838 4) 44)⟩,(R u53 Z2822 53)⟩,⟨⟨(R u4 Z351 4),Z4266,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1224,(R Z5472 u106 106),Z1224,Z1224⟩,⟨Z2022,Z7296,Z2022,Z2022⟩,(R u57 Z3000 57)⟩,⟨⟨(R u68 Z589 68),Z4730,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1390,(R Z5785 u106 106),Z1390,Z1390⟩,⟨Z2322,Z7533,Z2322,Z2322⟩,Z3318⟩,⟨⟨Z754,(R Z5085 u124 124),Z754,Z754⟩,⟨Z1566,Z6725,Z1566,Z1566⟩,⟨(R Z2662 u113 113),(R Z7722 u64 64),(R Z2662 u113 113),(R Z2662 u113 113)⟩,Z3587⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3881,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1087,(R (R Z5304 u87 87) u124 124),Z1087,Z1087⟩,⟨(R u117 Z1905 117),Z7053,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2893⟩,⟨⟨(R u1 Z398 1),Z4378,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),(R (R Z5548 u106 106) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2057,Z7401,Z2057,Z2057⟩,(R u44 Z3072 44)⟩,⟨⟨Z644,(R (R Z4933 u15 15) u87 87),Z644,Z644⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5866 u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u48 Z2402 48),(R Z7622 u64 64),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3376⟩,⟨⟨(R u65 Z854 65),Z5146,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u32 Z1614 32),(R Z6792 u64 64),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2717 u124 124),(R Z7786 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3741,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z943,Z5189,Z943,Z943⟩,⟨(R Z1735 u50 50),(R Z6883 u64 64),(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R u117 (R Z2752 u113 113) 117)⟩,⟨⟨(R Z250 u14 14),(R Z4149 u106 106),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1124,(R Z5370 u124 124),Z1124,Z1124⟩,⟨Z1965,Z7173,Z1965,Z1965⟩,(R u57 Z2917 57)⟩,⟨⟨(R u78 Z478 78),(R Z4541 u124 124),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1331,Z5700,Z1331,Z1331⟩,⟨(R u121 Z2128 121),(R Z7443 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3206⟩,⟨⟨(R u78 Z697 78),(R (R Z5016 u15 15) u106 106),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u32 Z1502 32),Z6377,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u48 (R u44 Z2461 44) 48),(R Z7659 u64 64),(R u48 (R u44 Z2461 44) 48),(R u48 (R u44 Z2461 44) 48)⟩,Z3446⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3806,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z5225 u87 87) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1816 u107 107),(R Z6970 u64 64),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u117 Z2788 117)⟩,⟨⟨(R Z328 u87 87),(R (R Z4219 u87 87) u107 107),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1183,Z5417,Z1183,Z1183⟩,⟨Z2001,(R Z7244 u46 46),Z2001,Z2001⟩,(R u121 (R Z2945 u113 113) 121)⟩,⟨⟨(R u44 (R u4 Z555 4) 44),(R (R Z4612 u107 107) u124 124),(R u44 (R u4 Z555 4) 44),(R u44 (R u4 Z555 4) 44)⟩,⟨Z1369,(R (R Z5756 u106 106) u107 107),Z1369,Z1369⟩,⟨(R u48 (R u44 Z2253 44) 48),(R Z7478 u64 64),(R u48 (R u44 Z2253 44) 48),(R u48 (R u44 Z2253 44) 48)⟩,Z3258⟩,⟨⟨Z742,(R Z5065 u87 87),Z742,Z742⟩,⟨Z1544,Z6541,Z1544,Z1544⟩,⟨(R u114 (R Z2611 u113 113) 114),Z7691,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,Z3536⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3860,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1036 53),(R (R Z5275 u87 87) u106 106),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1857 68),(R Z7015 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2843 117)⟩,⟨⟨(R u68 Z365 68),(R Z4302 u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R Z5478 u107 107) u124 124),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2027,Z7343,Z2027,Z2027⟩,(R u57 Z3010 57)⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4909 u15 15),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1395 32),(R (R Z5793 u107 107) u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2330,(R Z7574 u46 46),Z2330,Z2330⟩,Z3337⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R Z5093 u107 107),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1592,Z6742,Z1592,Z1592⟩,⟨Z2671,(R Z7732 u64 64),Z2671,Z2671⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3885,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1098,Z5315,Z1098,Z1098⟩,⟨(R u117 Z1913 117),Z7076,(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z2897⟩,⟨⟨(R u65 Z415 65),(R Z4386 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R Z5554 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2066,(R Z7422 u64 64),Z2066,Z2066⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u78 Z680 78),(R Z4938 u15 15),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1447,Z5914,Z1447,Z1447⟩,⟨(R u48 Z2407 48),Z7633,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3385⟩,⟨⟨(R Z887 u50 50),(R Z5153 u106 106),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u32 Z1623 32),Z6812,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u53 Z2724 53),(R Z7796 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z966 u87 87),(R Z5197 u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u114 Z1750 114),(R Z6916 u64 64),(R u114 Z1750 114),(R u114 Z1750 114)⟩,(R u53 Z2757 53)⟩,⟨⟨(R u78 Z262 78),Z4174,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1128,(R Z5378 u106 106),Z1128,Z1128⟩,⟨Z1973,Z7190,Z1973,Z1973⟩,(R u57 Z2922 57)⟩,⟨⟨(R Z515 u15 15),(R (R Z4554 u106 106) u107 107),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1338,(R (R Z5714 u106 106) u124 124),Z1338,Z1338⟩,⟨(R Z2161 u46 46),Z7450,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3211⟩,⟨⟨(R u78 Z701 78),(R (R Z5021 u15 15) u107 107),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1509,Z6453,Z1509,Z1509⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7670,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3493⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3828,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1002 68),(R Z5234 u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1825 4),Z6979,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2808 53)⟩,⟨⟨Z334,(R Z4238 u87 87),Z334,Z334⟩,⟨(R u32 Z1190 32),Z5429,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2009,(R Z7256 u64 64),Z2009,Z2009⟩,(R u57 Z2950 57)⟩,⟨⟨(R u4 Z563 4),(R Z4699 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1374,(R (R Z5760 u106 106) u107 107),Z1374,Z1374⟩,⟨(R u48 (R u44 Z2261 44) 48),(R Z7488 u64 64),(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,Z3263⟩,⟨⟨Z746,(R Z5072 u87 87),Z746,Z746⟩,⟨Z1553,Z6561,Z1553,Z1553⟩,⟨Z2639,(R Z7696 u64 64),Z2639,Z2639⟩,Z3563⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3873,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1056 117),(R (R Z5281 u87 87) u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1879 53),(R Z7026 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R Z2880 u64 64)⟩,⟨⟨(R u68 Z372 68),Z4311,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1242 57),(R Z5506 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2031,(R Z7361 u64 64),Z2031,Z2031⟩,(R u57 Z3014 57)⟩,⟨⟨(R u78 Z629 78),(R Z4913 u15 15),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1404,(R Z5809 u107 107),Z1404,Z1404⟩,⟨Z2345,(R Z7584 u46 46),Z2345,Z2345⟩,Z3352⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z5112 u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R (R Z1601 u87 87) u96 96),Z6776,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R Z2690 u50 50),(R Z7753 u64 64),(R Z2690 u50 50),(R Z2690 u50 50)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4058 u15 15),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1105,Z5319,Z1105,Z1105⟩,⟨Z1937,Z7112,Z1937,Z1937⟩,Z2902⟩,⟨⟨(R u65 Z424 65),(R Z4410 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1300,(R Z5558 u107 107),Z1300,Z1300⟩,⟨(R Z2078 u112 112),Z7427,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u78 Z684 78),(R Z4944 u15 15),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1469,Z6077,Z1469,Z1469⟩,⟨Z2415,Z7640,Z2415,Z2415⟩,Z3415⟩,⟨⟨(R u114 Z897 114),(R Z5157 u107 107),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1659,Z6833,Z1659,Z1659⟩,⟨(R u53 Z2728 53),Z7821,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3789,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z970,(R Z5204 u87 87),Z970,Z970⟩,⟨Z1782,Z6939,Z1782,Z1782⟩,(R u117 (R u114 Z2780 114) 117)⟩,⟨⟨Z281,(R Z4190 u87 87),Z281,Z281⟩,⟨Z1134,(R Z5382 u107 107),Z1134,Z1134⟩,⟨Z1981,(R Z7201 u64 64),Z1981,Z1981⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z541 u107 107),(R Z4574 u106 106),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1346,(R (R Z5722 u107 107) u124 124),Z1346,Z1346⟩,⟨(R u44 Z2196 44),(R Z7457 u46 46),(R u44 Z2196 44),(R u44 Z2196 44)⟩,(R Z3235 u64 64)⟩,⟨⟨Z734,(R (R Z5028 u15 15) u107 107),Z734,Z734⟩,⟨Z1518,(R Z6491 u64 64),Z1518,Z1518⟩,⟨(R u114 Z2600 114),(R Z7677 u64 64),(R u114 Z2600 114),(R u114 Z2600 114)⟩,Z3501⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3833,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5259 u87 87) u107 107),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u44 (R u4 Z1833 4) 44),(R Z6988 u46 46),(R u44 (R u4 Z1833 4) 44),(R u44 (R u4 Z1833 4) 44)⟩,(R u53 Z2818 53)⟩,⟨⟨(R u4 Z341 4),(R Z4246 u87 87),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1200 32),(R (R Z5464 u106 106) u107 107),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2013,(R Z7282 u64 64),Z2013,Z2013⟩,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R u68 Z577 68),(R Z4722 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1381,(R (R Z5780 u106 106) u124 124),Z1381,Z1381⟩,⟨(R Z2316 u46 46),Z7509,(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z750,(R Z5078 u106 106),Z750,Z750⟩,⟨(R u32 Z1558 32),Z6716,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2649,(R Z7711 u64 64),Z2649,Z2649⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3877,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1069 117),(R Z5288 u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1888 53),(R Z7036 u64 64),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R Z2885 u64 64)⟩,⟨⟨(R u68 Z379 68),Z4354,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1253 57),Z5530,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u48 Z2039 48),(R (R Z7394 u46 46) u64 64),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u121 Z3040 121)⟩,⟨⟨(R u78 Z634 78),(R Z4920 u15 15),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1422,(R Z5816 u107 107),Z1422,Z1422⟩,⟨(R u78 Z2384 78),(R Z7593 u46 46),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3359⟩,⟨⟨(R u65 Z843 65),(R Z5135 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1608 32),Z6782,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u114 Z2696 114),(R (R Z7765 u46 46) u64 64),(R u114 Z2696 114),(R u114 Z2696 114)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4106 u15 15),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1115,(R Z5330 u106 106),Z1115,Z1115⟩,⟨(R Z1949 u46 46),Z7125,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z2906⟩,⟨⟨(R u65 Z431 65),(R Z4474 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1310,(R Z5578 u124 124),Z1310,Z1310⟩,⟨(R Z2082 u112 112),Z7432,(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u78 Z689 78),(R Z4951 u15 15),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1487,(R Z6168 u64 64),Z1487,Z1487⟩,⟨Z2443,Z7646,Z2443,Z2443⟩,Z3424⟩,⟨⟨Z917,(R Z5163 u107 107),Z917,Z917⟩,⟨(R u65 Z1694 65),Z6845,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2735 53),(R Z7831 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3686⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25418 ok25418)
