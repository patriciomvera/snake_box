import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s33665 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3408215) (lf 7969885240535582031904) (lf 286725)) (node (lf 8486322021408760414342) (lf 8265069181109560524844) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047094345) (lf 1022424876948422668) (lf 7047094345) (lf 7047094345)) (node (lf 108807751456828358694338600) (lf 6936669404126758780942) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1646745) (lf 963864887183458348) (lf 7674692312553558081592) (lf 1646745)) (node (lf 11476983951) (lf 1117018059967332404) (lf 11476983951) (lf 11476983951)) (node (lf 8781650092566125297862) (lf 124804905369626) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057660081) (lf 6789095454835348815892) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013723795) (lf 1116994971229945914) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 8265105217603160948794) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038389123694614) (lf 1022431477910601798) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 66527500640313) (lf 6125012669280108625942) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1279055281267048460) (lf 1080987064797626464) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 1564859) (lf 9298276019115222040654) (lf 1564859) (lf 1564859)) (node (lf 15101321431) (lf 8191075021639542636556) (lf 15101321431) (lf 15101321431)) (node (lf 3326247) (lf 6789149501329412243482) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597579) (lf 3424613) (lf 828752498369429540) (lf 1597579)) (node (lf 12416524453) (lf 9150593961442522431532) (lf 12416524453) (lf 12416524453)) (node (lf 13893197963) (lf 1022424877082640398) (lf 13893197963) (lf 13893197963)) (node (lf 1958115) (lf 8191075022739054264334) (lf 1958115) (lf 1958115))) (node (node (lf 5167489035) (lf 8926167092) (lf 7674728343549600366652) (lf 5167489035)) (node (lf 11216124826914660876304) (lf 9150503894947532996662) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709085573325) (lf 1022418281489170468) (lf 123709085573325) (lf 123709085573325)) (node (lf 13651122103079349665842) (lf 7674566191972782178324) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 84023517546404981246148614) (lf 1080976069681348684) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11511025036863824265240) (lf 9298239979323086733370) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9076798001593970114710) (lf 7010402336126691033100) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 909375) (lf 7231844335302459260950) (lf 909375) (lf 909375))) (node (node (lf 6375563279) (lf 1117018059967332357) (lf 6375563279) (lf 6375563279)) (node (lf 104465954111648) (lf 1135033558256894036) (lf 104465954111648) (lf 104465954111648)) (node (lf 12986944728738332016672) (lf 8191183108030599725068) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3359031) (lf 8191201130125690634266) (lf 3359031) (lf 3359031)))) (node (node (node (lf 188423) (lf 3424627) (lf 6936804525309719674918) (lf 188423)) (node (lf 33538393350181) (lf 102260219002932) (lf 33538393350181) (lf 33538393350181)) (node (lf 112713566560397) (lf 1022425976996937748) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389500973) (lf 7674692289463813898254) (lf 8389500973) (lf 8389500973))) (node (node (lf 13892706443) (lf 918834388467810358) (lf 8191291221909447508030) (lf 13892706443)) (node (lf 3959873587) (lf 9150593966940080570422) (lf 3959873587) (lf 3959873587)) (node (lf 8855378520966094717072) (lf 124805710676006) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8121131061) (lf 7010555462912068419604) (lf 8121131061) (lf 8121131061))) (node (node (lf 5972893717) (lf 1080977169327194190) (lf 5972893717) (lf 5972893717)) (node (lf 105016045559963) (lf 8412724216084984234060) (lf 105016045559963) (lf 105016045559963)) (node (lf 136903762043033) (lf 8191020978444014092300) (lf 136903762043033) (lf 136903762043033)) (node (lf 3416479) (lf 7969822184643240591382) (lf 3416479) (lf 3416479))) (node (node (lf 123156108083344) (lf 1135043453861691397) (lf 123156108083344) (lf 123156108083344)) (node (lf 97926681115941660810297348) (lf 8486529217773582450784) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859779) (lf 8191246158425383026700) (lf 1859779) (lf 1859779)) (node (lf 3350935) (lf 6936714450018637217824) (lf 3350935) (lf 3350935)))) (node (node (node (lf 335897) (lf 3383707) (lf 8191201142220318539824) (lf 335897)) (node (lf 130304812884109) (lf 125351037141044) (lf 130304812884109) (lf 130304812884109)) (node (lf 100949364644900102929465414) (lf 1022431474689376278) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584211023) (lf 999877189581914126) (lf 7584211023) (lf 7584211023))) (node (node (lf 14026940559) (lf 927843786745823290) (lf 14026940559) (lf 14026940559)) (node (lf 93091568025198314593222676) (lf 8486421110491804434490) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544308436063486623812) (lf 1022421581634715708) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 974951) (lf 8191201126827155750932) (lf 974951) (lf 974951))) (node (node (lf 483355) (lf 138547391594580) (lf 483355) (lf 483355)) (node (lf 8389107771) (lf 1080977167783460942) (lf 8389107771) (lf 8389107771)) (node (lf 122059885199514) (lf 6789095450437302304780) (lf 122059885199514) (lf 122059885199514)) (node (lf 3277079) (lf 8191327228716233981974) (lf 3277079) (lf 3277079))) (node (node (lf 774711505958748292) (lf 8412535047308448284716) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 118211393151171) (lf 9150666050922397696102) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563847118798918) (lf 666610817155891214) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359055) (lf 8191183119025716002848) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 286739) (lf 3539287) (lf 8191291205416773091360) (lf 286739)) (node (lf 3825541159) (lf 1026915279752036396) (lf 3825541159) (lf 3825541159)) (node (lf 14564270279) (lf 1022439170599796748) (lf 14564270279) (lf 14564270279)) (node (lf 893003) (lf 7674539167076483022862) (lf 893003) (lf 893003))) (node (node (lf 1812062219) (lf 1026915282100977708) (lf 7969849224932702535736) (lf 1812062219)) (node (lf 16040583311) (lf 1135039055815114804) (lf 16040583311) (lf 16040583311)) (node (lf 8781650092566125265038) (lf 1022418281220735008) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1085498367919390896) (lf 7305604288900155785236) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7748434236364146507923) (lf 927853682350473292) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 8412724206189379584058) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441649815) (lf 1022435876628267088) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905708437688) (lf 7010456384819777716246) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 4228128795) (lf 1117015860944044039) (lf 4228128795) (lf 4228128795)) (node (lf 12819341489) (lf 1117010363385823316) (lf 12819341489) (lf 12819341489)) (node (lf 123160269340878) (lf 8191093036038052151308) (lf 123160269340878) (lf 123160269340878)) (node (lf 3506477) (lf 7010555466210603302938) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7158066364012550996100) (lf 3359079) (lf 7969840206738331500580) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 9298185928430976794668) (lf 3959791659) (lf 3959791659)) (node (lf 44535388921925) (lf 1022439170734014478) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859755) (lf 6936723447322287325198) (lf 1859755) (lf 1859755))) (node (node (lf 81000834017446539126980612) (lf 123154362794036) (lf 8191246184813662093372) (lf 81000834017446539126980612)) (node (lf 1450153) (lf 9298086854736732602422) (lf 1450153) (lf 1450153)) (node (lf 132505178595529) (lf 1022425978070679588) (lf 132505178595529) (lf 132505178595529)) (node (lf 2007219) (lf 6493992585651732906004) (lf 2007219) (lf 2007219))) (node (node (lf 819738705199775878) (lf 1135019264605519877) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12416639145) (lf 9298086866831360507980) (lf 12416639145) (lf 12416639145)) (node (lf 66526963769431) (lf 5534689831825006821388) (lf 66526963769431) (lf 66526963769431)) (node (lf 1024113) (lf 8191075027137100775446) (lf 1024113) (lf 1024113))) (node (node (lf 6375858199) (lf 1080990361923141637) (lf 6375858199) (lf 6375858199)) (node (lf 13624713411) (lf 8412724221582542372950) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179345) (lf 7969840193544191967244) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522871) (lf 7969849208440028119066) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1237127) (lf 3252619) (lf 8191237165519779430438) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 1116994970222805044) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15906513101) (lf 1022435872601735188) (lf 15906513101) (lf 15906513101)) (node (lf 16175177933) (lf 7674701296663068655630) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214731791) (lf 1026920777309929477) (lf 8191246189211708604484) (lf 2214731791)) (node (lf 12550824099) (lf 9150611981338590085174) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 1022425978875985968) (lf 1728595) (lf 1728595)) (node (lf 7852564565) (lf 792714905257377812) (lf 7852564565) (lf 7852564565))) (node (node (lf 10268893333) (lf 117656670355540) (lf 10268893333) (lf 10268893333)) (node (lf 105015911211163) (lf 9298167931624653324364) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008925627905540248) (lf 6051207673089068548108) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3178761) (lf 7969840199041750106134) (lf 3178761) (lf 3178761))) (node (node (lf 12013838499) (lf 837764092583641132) (lf 12013838499) (lf 12013838499)) (node (lf 8412634141899923931268) (lf 8855473106447699329120) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304280644) (lf 999876090070286348) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3342661) (lf 7010510433512864399392) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1187975) (lf 3506559) (lf 7969849220534656024624) (lf 1187975)) (node (lf 8707709976289488486540) (lf 1008923970718318644) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858300559) (lf 124804636934166) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194343) (lf 6124994653782087483412) (lf 16175194343) (lf 16175194343))) (node (node (lf 11879587985) (lf 102263641767994) (lf 11879587985) (lf 11879587985)) (node (lf 31339772698647) (lf 8265069188806141919290) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308434414017740820) (lf 1022439173821022268) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986798647) (lf 7674701299961603538964) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214813717) (lf 1035945568885194757) (lf 2214813717) (lf 2214813717)) (node (lf 8389107757) (lf 8412679181188222074958) (lf 8389107757) (lf 8389107757)) (node (lf 16980385997) (lf 7674539165976971395084) (lf 16980385997) (lf 16980385997)) (node (lf 3440925) (lf 6493974574551758274586) (lf 3440925) (lf 3440925))) (node (node (lf 1026915284316102788) (lf 7527109346167288709164) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8486466154191170060422) (lf 1022395190134030348) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1108016365720846534) (lf 6789077437138304417806) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3490127) (lf 7969840204539308245024) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 6789194542823244169252) (lf 1204357)) (node (lf 7046766629) (lf 8265105209906579554348) (lf 7046766629) (lf 7046766629)) (node (lf 972891882211819716) (lf 1022401787338113038) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 909355) (lf 6051252710184853962766) (lf 909355) (lf 909355))) (node (node (lf 13624254603) (lf 1080958476085460999) (lf 8191246182614638837816) (lf 13624254603)) (node (lf 1071961176731369614) (lf 8264979114614571089974) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 62127843434573) (lf 1022425977802244128) (lf 62127843434573) (lf 62127843434573)) (node (lf 958547) (lf 693635713455046676) (lf 958547) (lf 958547))) (node (node (lf 83418980840614172431630340) (lf 963882479503720524) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651925158) (lf 9298167921729048674362) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976533143) (lf 124809066119256) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905573990584) (lf 7969687076654419230742) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 6375612439) (lf 1135030259721961479) (lf 6375612439) (lf 6375612439)) (node (lf 12819243169) (lf 1117015860944044116) (lf 12819243169) (lf 12819243169)) (node (lf 53332690018337) (lf 7010555458514021908492) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244337) (lf 792718203792261146) (lf 3244337) (lf 3244337)))) (node (node (node (lf 303109) (lf 3342697) (lf 8191210142822503530532) (lf 303109)) (node (lf 11611234443) (lf 9298276000423524368428) (lf 11611234443) (lf 11611234443)) (node (lf 12248998395249496195084) (lf 1022407285298987028) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7584194661) (lf 7231916388498450808846) (lf 7584194661) (lf 7584194661))) (node (node (lf 918813498284261508) (lf 131948911951877) (lf 972880880585080892) (lf 918813498284261508)) (node (lf 11879686289) (lf 1135007169977679926) (lf 11879686289) (lf 11879686289)) (node (lf 123709085556937) (lf 124805576458276) (lf 123709085556937) (lf 123709085556937)) (node (lf 1859795) (lf 7674584206371291693076) (lf 1859795) (lf 1859795))) (node (node (lf 963870385950048390) (lf 963883575726948357) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16711622809) (lf 1080976068271833164) (lf 16711622809) (lf 16711622809)) (node (lf 103972048137830297584173080) (lf 6124985642184786214924) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 925793) (lf 8191102048734865047574) (lf 925793) (lf 925793))) (node (node (lf 1318945) (lf 1135033558256893957) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 8486529212276024311894) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101272225) (lf 7305766414088694906892) (lf 15101272225) (lf 15101272225)) (node (lf 3309881) (lf 7674737332057157451802) (lf 3309881) (lf 3309881)))) (node (node (node (lf 335879) (lf 3375485) (lf 999890383721447462) (lf 335879)) (node (lf 103915460059301) (lf 1080976068271767604) (lf 103915460059301) (lf 103915460059301)) (node (lf 13758931085) (lf 1022401787874983958) (lf 13758931085) (lf 13758931085)) (node (lf 15906676909) (lf 7674728318260832927758) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473613) (lf 1080963975053443126) (lf 972885278631592004) (lf 3288473613)) (node (lf 33538930286629) (lf 9150666024534118629430) (lf 33538930286629) (lf 33538930286629)) (node (lf 1761491) (lf 124806381764656) (lf 1761491) (lf 1761491)) (node (lf 16712114405) (lf 7674674278363839266836) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805780629) (lf 125353251864660) (lf 10805780629) (lf 10805780629)) (node (lf 846779546229620890) (lf 8855473095452583051340) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1117015867454455960) (lf 7010438364923710062604) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3293449) (lf 7969849206241004863510) (lf 3293449) (lf 3293449))) (node (node (lf 55528894275619) (lf 1008900880973856812) (lf 55528894275619) (lf 55528894275619)) (node (lf 1630279) (lf 9298240000213807661152) (lf 1630279) (lf 1630279)) (node (lf 134706081079461) (lf 6493920524759159963662) (lf 134706081079461) (lf 134706081079461)) (node (lf 3260743) (lf 7231916398394055458848) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1187973) (lf 9060384773) (lf 7674728336952530599984) (lf 1187973)) (node (lf 12819243179) (lf 1135024762163740724) (lf 12819243179) (lf 12819243179)) (node (lf 131406606508239) (lf 1022413882771505178) (lf 131406606508239) (lf 131406606508239)) (node (lf 1958119) (lf 7305586274501646270484) (lf 1958119) (lf 1958119))) (node (node (lf 1204243) (lf 1026922976333217797) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 9298086856935755857978) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775721031) (lf 1022435875420307518) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130743) (lf 8191237155624174780436) (lf 16712130743) (lf 16712130743))) (node (node (lf 4093861909) (lf 1080981567373705302) (lf 4093861909) (lf 4093861909)) (node (lf 16980091053) (lf 9298122896727891165262) (lf 16980091053) (lf 16980091053)) (node (lf 6510338135) (lf 6051252709085342334988) (lf 6510338135) (lf 6510338135)) (node (lf 3490079) (lf 7231844337501482516506) (lf 3490079) (lf 3490079))) (node (node (lf 88859811120682653817520134) (lf 8486340038001930223660) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4899528773) (lf 1022405085738827788) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243941) (lf 7305586271203111387150) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342673) (lf 7305766425083811184672) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 792723701350400036) (lf 1335431)) (node (lf 11342766245) (lf 9298122878036193493036) (lf 11342766245) (lf 11342766245)) (node (lf 1679563) (lf 1022413881966198798) (lf 1679563) (lf 1679563)) (node (lf 1958125) (lf 7010483402019495477262) (lf 1958125) (lf 1958125))) (node (node (lf 11476885643) (lf 102263507337268) (lf 7674701321951836094524) (lf 11476885643)) (node (lf 62125695672361) (lf 918834385179476022) (lf 62125695672361) (lf 62125695672361)) (node (lf 101553310987325458780586000) (lf 1022439171941974048) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974899) (lf 6789122476433113088020) (lf 974899) (lf 974899))) (node (node (lf 10201768068) (lf 1026932874152804428) (lf 10201768068) (lf 10201768068)) (node (lf 9076653868811560468630) (lf 8855473085556978401338) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 5682236762817187397644) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549821) (lf 6493974572352735019030) (lf 16980549821) (lf 16980549821))) (node (node (lf 1812127759) (lf 1035953267681312868) (lf 1812127759) (lf 1812127759)) (node (lf 12416589985) (lf 1117018059967332436) (lf 12416589985) (lf 12416589985)) (node (lf 6510288977) (lf 792710507210866700) (lf 6510288977) (lf 6510288977)) (node (lf 3424565) (lf 8191183115727181119514) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1351813) (lf 3285391) (lf 6789194543922755797030) (lf 1351813)) (node (lf 12550758563) (lf 1080963973643681844) (lf 12550758563) (lf 12550758563)) (node (lf 12249124497688531337228) (lf 1022420479438716948) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8389501029) (lf 792711606722494478) (lf 8389501029) (lf 8389501029))) (node (node (lf 1171471) (lf 136348502523956) (lf 7969885257028256448574) (lf 1171471)) (node (lf 16174686353) (lf 9298122883533751631926) (lf 16174686353) (lf 16174686353)) (node (lf 132506252353737) (lf 1022424878693253158) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007157) (lf 7010510426915794632724) (lf 2007157) (lf 2007157))) (node (node (lf 3825410071) (lf 1026933971449659397) (lf 3825410071) (lf 3825410071)) (node (lf 11584834534455804051482) (lf 8486466156383682871372) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123709622509769) (lf 7010429357724455305228) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121098337) (lf 8191147084731138834454) (lf 8121098337) (lf 8121098337))) (node (node (lf 6509830169) (lf 1135039055815114757) (lf 6509830169) (lf 6509830169)) (node (lf 55531042054213) (lf 9150621006130030886998) (lf 55531042054213) (lf 55531042054213)) (node (lf 827491) (lf 855760901994168332) (lf 827491) (lf 827491)) (node (lf 3440955) (lf 8191327230915257237530) (lf 3440955) (lf 3440955)))) (node (node (node (lf 598021) (lf 3473789) (lf 7231970450385677025328) (lf 598021)) (node (lf 97318390243469) (lf 1117005965339246644) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232238784583) (lf 1022413882503069718) (lf 52232238784583) (lf 52232238784583)) (node (lf 9298240007367613317292) (lf 891790798524825614) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5436219409) (lf 1135007169977434117) (lf 8191327260602071187536) (lf 5436219409)) (node (lf 93091568025198314593337380) (lf 918836584202731578) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728659) (lf 1022424879901212728) (lf 1728659) (lf 1728659)) (node (lf 991351) (lf 7010609506107596963860) (lf 991351) (lf 991351))) (node (node (lf 14563942553) (lf 131950321729620) (lf 14563942553) (lf 14563942553)) (node (lf 4094124085) (lf 9298276018015710412876) (lf 4094124085) (lf 4094124085)) (node (lf 1728667) (lf 5903651734897633214476) (lf 1728667) (lf 1728667)) (node (lf 3244303) (lf 8191237156723686408214) (lf 3244303) (lf 3244303))) (node (node (lf 88255274378863047984037892) (lf 1135001672419278892) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 9298194966416557129828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1099004218327990436) (lf 7231790287708884205582) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391821) (lf 792721502327144480) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1253521) (lf 837764097751072812) (lf 891809490222497840) (lf 1253521)) (node (lf 12819243151) (lf 1117015860944044084) (lf 12819243151) (lf 12819243151)) (node (lf 113813078204559) (lf 1022425977399590938) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584161841) (lf 5903651739295679725588) (lf 7584161841) (lf 7584161841))) (node (node (lf 10403094675) (lf 1080966174076698682) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957911) (lf 1035930175722389562) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232641372183) (lf 1022431477776384068) (lf 52232641372183) (lf 52232641372183)) (node (lf 2039929) (lf 936830093333495828) (lf 2039929) (lf 2039929))) (node (node (lf 4093911053) (lf 1135024762768031830) (lf 4093911053) (lf 4093911053)) (node (lf 4228341815) (lf 8486529207877977800782) (lf 4228341815) (lf 4228341815)) (node (lf 6376054863) (lf 6936696424625011425292) (lf 6376054863) (lf 6376054863)) (node (lf 3309861) (lf 8191075029336124031002) (lf 3309861) (lf 3309861))) (node (node (lf 127005875314855) (lf 8265060173910305767468) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436416069) (lf 1022418279878557708) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243881) (lf 675618016410648590) (lf 62129454243881) (lf 62129454243881)) (node (lf 3473749) (lf 855771897110446112) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 548869) (lf 3424599) (lf 8191246169420499304480) (lf 548869)) (node (lf 1384489) (lf 9298086849239174463532) (lf 1384489) (lf 1384489)) (node (lf 7047159881) (lf 1022425976460066828) (lf 7047159881) (lf 7047159881)) (node (lf 108807751488355205353373736) (lf 7010456380421731205134) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1646761) (lf 1008900883457245228) (lf 7969840217733447778360) (lf 1646761)) (node (lf 12819193999) (lf 1080990361923141684) (lf 12819193999) (lf 12819193999)) (node (lf 8191291231262545068174) (lf 1022407286104293408) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507124990160) (lf 6936669407425293664276) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14161207443) (lf 1135009369605242938) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 8855401027962940342330) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748119) (lf 1022435875957178438) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775325369) (lf 6493947550754970746902) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1279055281669701644) (lf 1080987064931844192) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 1564855) (lf 1026938369496236116) (lf 1564855) (lf 1564855)) (node (lf 15101321423) (lf 720652913172807692) (lf 15101321423) (lf 15101321423)) (node (lf 3375405) (lf 7010510430214329516058) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335443) (lf 3457381) (lf 7010609514903689986084) (lf 1335443)) (node (lf 12416589993) (lf 9298167914032467279916) (lf 12416589993) (lf 12416589993)) (node (lf 1663171) (lf 1022425976594284558) (lf 1663171) (lf 1663171)) (node (lf 1958091) (lf 720654012684435470) (lf 1958091) (lf 1958091))) (node (node (lf 3020038157) (lf 117656670355508) (lf 8191237177614407335996) (lf 3020038157)) (node (lf 11879686313) (lf 9298077847537477845046) (lf 11879686313) (lf 11879686313)) (node (lf 132505178595533) (lf 1022420480512458788) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023669) (lf 7969714097152671875092) (lf 2023669) (lf 2023669))) (node (node (lf 118207768879251) (lf 1080976068271767559) (lf 118207768879251) (lf 118207768879251)) (node (lf 94300641405253634983526424) (lf 9298276008120105762874) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1777753) (lf 7674485122781442850828) (lf 1777753) (lf 1777753)) (node (lf 778303) (lf 7305631311597431685142) (lf 778303) (lf 778303))) (node (node (lf 6375858203) (lf 1117018060839911524) (lf 6375858203) (lf 6375858203)) (node (lf 103366442483872) (lf 1117024657037197396) (lf 103366442483872) (lf 103366442483872)) (node (lf 15101321433) (lf 7010609501709550452748) (lf 15101321433) (lf 15101321433)) (node (lf 3408183) (lf 846761399320805402) (lf 3408183) (lf 3408183)))) (node (node (node (lf 319495) (lf 3473779) (lf 828753597881057318) (lf 319495)) (node (lf 26941055082509) (lf 1008908577555300404) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980237) (lf 936830092997951508) (lf 13758980237) (lf 13758980237)) (node (lf 7315497005) (lf 7969840194643703595022) (lf 7315497005) (lf 7315497005))) (node (node (lf 927820697673220230) (lf 100061195714565) (lf 936853183077679166) (lf 927820697673220230)) (node (lf 12550856883) (lf 9298167919530025418806) (lf 12550856883) (lf 12550856883)) (node (lf 8855446076609906966672) (lf 1022418282294476848) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8389566565) (lf 7231916391796985692180) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825475609) (lf 1117005965339246597) (lf 3825475609) (lf 3825475609)) (node (lf 103916399648923) (lf 8486511192379956658252) (lf 103916399648923) (lf 103916399648923)) (node (lf 136904298930377) (lf 666609717644263436) (lf 136904298930377) (lf 136904298930377)) (node (lf 3449251) (lf 8191183113528157863958) (lf 3449251) (lf 3449251))) (node (node (lf 2617548835) (lf 1135043454465704056) (lf 2617548835) (lf 2617548835)) (node (lf 97926681115943860034904068) (lf 8855464099248444571744) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1859747) (lf 8191291194421656813580) (lf 1859747) (lf 1859747)) (node (lf 3547567) (lf 7010501426313609642016) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598041) (lf 3408255) (lf 846773493948710960) (lf 598041)) (node (lf 6936768500368374268044) (lf 131948912214068) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364644900102929465358) (lf 1022435872735952918) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 909415) (lf 5682272796012252938260) (lf 909415) (lf 909415))) (node (node (lf 10805715085) (lf 927843786880041018) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 8855355991966666555450) (lf 1499191) (lf 1499191)) (node (lf 12544182333624451366932) (lf 1022424880169648188) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 974935) (lf 846758100785922068) (lf 974935) (lf 974935))) (node (node (lf 12550627475) (lf 1008923973335646294) (lf 12550627475) (lf 12550627475)) (node (lf 4094074925) (lf 1117005965339295822) (lf 4094074925) (lf 4094074925)) (node (lf 1843405) (lf 6936669403027247153164) (lf 1843405) (lf 1843405)) (node (lf 3293463) (lf 999881587628425238) (lf 3293463) (lf 3293463))) (node (node (lf 8412490009117514285188) (lf 8855256905078282829868) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023109831) (lf 9298240003512342544486) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798886) (lf 5682272792713718054926) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408207) (lf 828750299346173984) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 548899) (lf 3178841) (lf 936836690403262496) (lf 548899)) (node (lf 7046766631) (lf 1080958476085788716) (lf 7046766631) (lf 7046766631)) (node (lf 14027399365) (lf 124803965845516) (lf 14027399365) (lf 14027399365)) (node (lf 892971) (lf 7969687072256372719630) (lf 892971) (lf 892971))) (node (node (lf 9597722763) (lf 1035922479140667397) (lf 8191210153817619808312) (lf 9597722763)) (node (lf 855780697633505422) (lf 1135043453861691444) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8781650092016033906830) (lf 1022420480244023328) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507124760752) (lf 7674539170375017906196) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1220629) (lf 927853682484691020) (lf 1220629) (lf 1220629)) (node (lf 135802505322647) (lf 8486511182484352008250) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804250415255) (lf 1022439175163199568) (lf 135804250415255) (lf 135804250415255)) (node (lf 1121531563521802424) (lf 7231817313704694988822) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6375612443) (lf 1117015861950873696) (lf 6375612443) (lf 6375612443)) (node (lf 12819341473) (lf 1026943867054456916) (lf 12819341473) (lf 12819341473)) (node (lf 1843297) (lf 7010510422517748121612) (lf 1843297) (lf 1843297)) (node (lf 3522861) (lf 7305703371390492999706) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1089541) (lf 3457383) (lf 8191201135623248773156) (lf 1089541)) (node (lf 1417387) (lf 8855473077860397006892) (lf 1417387) (lf 1417387)) (node (lf 42336231399437) (lf 124804100063246) (lf 42336231399437) (lf 42336231399437)) (node (lf 1663147) (lf 7305658328797149446158) (lf 1663147) (lf 1663147))) (node (node (lf 112711552835723) (lf 125351036878853) (lf 7969930291925018607676) (lf 112711552835723)) (node (lf 1450129) (lf 1008906378532257846) (lf 1450129) (lf 1450129)) (node (lf 132506252353743) (lf 1022431475628900388) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023651) (lf 6789140490831622602772) (lf 2023651) (lf 2023651))) (node (node (lf 963853893275631750) (lf 1135019265209892940) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416639129) (lf 963882476215369804) (lf 12416639129) (lf 12416639129)) (node (lf 66526963769429) (lf 5682263784414951669772) (lf 66526963769429) (lf 66526963769429)) (node (lf 1024097) (lf 720658410730946582) (lf 1024097) (lf 1024097))) (node (node (lf 6375858191) (lf 1080990363332509798) (lf 6375858191) (lf 6375858191)) (node (lf 14161584323) (lf 8855446079352376918102) (lf 14161584323) (lf 14161584323)) (node (lf 123710025179297) (lf 8191201122429109239820) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178809) (lf 8191210137324945391642) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1368199) (lf 3449251) (lf 8191246172719034187814) (lf 1368199)) (node (lf 90673421184014633310388236) (lf 1135009369000722484) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14027432077) (lf 999880487781253140) (lf 14027432077) (lf 14027432077)) (node (lf 16175177901) (lf 7969849201842958352398) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288473615) (lf 1026920779524898870) (lf 7969930296323065118788) (lf 3288473615)) (node (lf 12550824083) (lf 9298185933928534933558) (lf 12550824083) (lf 12550824083)) (node (lf 5839167571) (lf 1022431476434206768) (lf 5839167571) (lf 5839167571)) (node (lf 7852564533) (lf 6936804515414115024916) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805780631) (lf 117656804573268) (lf 10805780631) (lf 10805780631)) (node (lf 855787295844221098) (lf 8486529206778466173004) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1117015867454570648) (lf 6124994649384040972300) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3211529) (lf 8191201127926667378710) (lf 3211529) (lf 3211529))) (node (node (lf 11476983971) (lf 918828887084269612) (lf 11476983971) (lf 11476983971)) (node (lf 1026930679425286276) (lf 9150621011627589025888) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598678076773038304280612) (lf 5534689832924518449166) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162439) (lf 8191102054232423186464) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1253511) (lf 3539327) (lf 8191210149419573297200) (lf 1253511)) (node (lf 8707709974640019669132) (lf 1026938369496236084) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609573945543) (lf 1022405086678351898) (lf 122609573945543) (lf 122609573945543)) (node (lf 16175194319) (lf 6789077440436839301140) (lf 16175194319) (lf 16175194319))) (node (node (lf 14027071633) (lf 963872583764852794) (lf 14027071633) (lf 14027071633)) (node (lf 65424767508503) (lf 8486430117691059191866) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544308436063486509076) (lf 124807187071036) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7986667575) (lf 7969849205141493235732) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214813709) (lf 1035945571099918422) (lf 2214813709) (lf 2214813709)) (node (lf 12685107373) (lf 8486466157483194499150) (lf 12685107373) (lf 12685107373)) (node (lf 16913268940) (lf 7969687071156861091852) (lf 16913268940) (lf 16913268940)) (node (lf 3473693) (lf 6789122479731647971354) (lf 3473693) (lf 3473693))) (node (node (lf 1368103) (lf 7896044227642150830124) (lf 1368103) (lf 1368103)) (node (lf 8486466157489772093574) (lf 1022398488668962828) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1108016365720846502) (lf 6936651389728249266190) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3178833) (lf 8191201133424225517600) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335429) (lf 3293529) (lf 6936768495413189017636) (lf 1335429)) (node (lf 3825606697) (lf 8412679162496524402732) (lf 3825606697) (lf 3825606697)) (node (lf 5302231115) (lf 1022405085873045518) (lf 5302231115) (lf 5302231115)) (node (lf 811051) (lf 6493974567954688507918) (lf 811051) (lf 811051))) (node (node (lf 10403045515) (lf 1116987274514333740) (lf 8191327247407931654200) (lf 10403045515)) (node (lf 1071961176731336846) (lf 8486340043499488362550) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 62128917192783) (lf 1022431475360464928) (lf 62128917192783) (lf 62128917192783)) (node (lf 958515) (lf 6051252713483388846100) (lf 958515) (lf 958515))) (node (node (lf 83572884127876) (lf 1008918475643289676) (lf 83572884127876) (lf 83572884127876)) (node (lf 9076653869361651925142) (lf 8486529196882861523002) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068439) (lf 124809468772446) (lf 135804653068439) (lf 135804653068439)) (node (lf 2072701) (lf 8191048005539336503318) (lf 2072701) (lf 2072701))) (node (node (lf 4228128783) (lf 1135030260460388448) (lf 4228128783) (lf 4228128783)) (node (lf 12685090993) (lf 1135030259721961556) (lf 12685090993) (lf 12685090993)) (node (lf 6510338129) (lf 7231916387398939181068) (lf 6510338129) (lf 6510338129)) (node (lf 3260721) (lf 6936804518712649908250) (lf 3260721) (lf 3260721)))) (node (node (node (lf 565253) (lf 3391851) (lf 7674728330355460833316) (lf 565253)) (node (lf 1400995) (lf 837769590141796404) (lf 1400995) (lf 1400995)) (node (lf 100344827885064449117683724) (lf 792714904921833492) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389533805) (lf 7305703364793423233038) (lf 8389533805) (lf 8389533805))) (node (node (lf 7527046280383705464964) (lf 131950321729588) (lf 999902478349353020) (lf 7527046280383705464964)) (node (lf 16174686381) (lf 8486466144289054965814) (lf 16174686381) (lf 16174686381)) (node (lf 132505178579145) (lf 1022413883576811558) (lf 132505178579145) (lf 132505178579145)) (node (lf 1859763) (lf 8191093040436098662420) (lf 1859763) (lf 1859763))) (node (node (lf 1253401) (lf 963883579015348302) (lf 1253401) (lf 1253401)) (node (lf 1116994424628641944) (lf 1117004865827668044) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 103972048106303450790821912) (lf 6493920523659648335884) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8389599345) (lf 6936768487716607623190) (lf 8389599345) (lf 8389599345))) (node (node (lf 270361) (lf 1135033558861054054) (lf 270361) (lf 270361)) (node (lf 1613893) (lf 8855464093750886432854) (lf 1613893) (lf 1613893)) (node (lf 15101206689) (lf 7674701295563557027852) (lf 15101206689) (lf 15101206689)) (node (lf 3326265) (lf 8191246166121964421146) (lf 3326265) (lf 3326265)))) (node (node (node (lf 139269) (lf 3391869) (lf 6936804530807277813808) (lf 139269)) (node (lf 95119232770189) (lf 1117004865827602484) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906480269) (lf 1022405086409916438) (lf 15906480269) (lf 15906480269)) (node (lf 16980484301) (lf 882783599270068238) (lf 16980484301) (lf 16980484301))) (node (node (lf 5435957261) (lf 1080963973643681799) (lf 999906876395864132) (lf 5435957261)) (node (lf 33538930286613) (lf 9298239977124063477814) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134467) (lf 1022420481854636088) (lf 14430134467) (lf 14430134467)) (node (lf 16980549861) (lf 7969822183543728963604) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416393365) (lf 126450682986501) (lf 12416393365) (lf 12416393365)) (node (lf 855786745484361882) (lf 9150621000632472748108) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1827027) (lf 7674521151578461880332) (lf 1827027) (lf 1827027)) (node (lf 3326217) (lf 8191210135125922136086) (lf 3326217) (lf 3326217))) (node (node (lf 55528894308389) (lf 1026915279751774252) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687948871) (lf 9298276029010826690656) (lf 56630687948871) (lf 56630687948871)) (node (lf 134705543946405) (lf 6789068429939049660430) (lf 134705543946405) (lf 134705543946405)) (node (lf 3293511) (lf 7305703374689027883040) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1253509) (lf 94566925893676) (lf 8191237171017337569328) (lf 1253509)) (node (lf 11879669903) (lf 1026943867054456884) (lf 11879669903) (lf 11879669903)) (node (lf 122609573945487) (lf 846761398985261082) (lf 122609573945487) (lf 122609573945487)) (node (lf 1958095) (lf 7674521155976508391444) (lf 1958095) (lf 1958095))) (node (node (lf 1543675923) (lf 1026922978548154426) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 963872580610719802) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232775720983) (lf 1022439173955239998) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577781975) (lf 882786897804951572) (lf 16577781975) (lf 16577781975))) (node (node (lf 4093861901) (lf 1117010363385823237) (lf 4093861901) (lf 4093861901)) (node (lf 138551150198956) (lf 8855446074954330406990) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510338127) (lf 6125039685380314759180) (lf 6510338127) (lf 6510338127)) (node (lf 3178789) (lf 7305631313796454940698) (lf 3178789) (lf 3178789))) (node (node (lf 10847144912192706764806) (lf 8855274919476792344620) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 5436416071) (lf 1022407284762116108) (lf 5436416071) (lf 5436416071)) (node (lf 66527500755045) (lf 7674521152677973508110) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375445) (lf 7674701306558673305632) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597575) (lf 3473761) (lf 6936804524210208047140) (lf 1597575)) (node (lf 11879653543) (lf 8412724198492798189612) (lf 11879653543) (lf 11879653543)) (node (lf 13758980235) (lf 1022418280012775438) (lf 13758980235) (lf 13758980235)) (node (lf 1941731) (lf 7231844330904412749838) (lf 1941731) (lf 1941731))) (node (node (lf 13624369291) (lf 112159112134708) (lf 7969849227131725791292) (lf 13624369291)) (node (lf 1369121227708629008) (lf 8265060179407863906358) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 101553901283135817486237712) (lf 124805308022816) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 811091) (lf 6936696429023057936404) (lf 811091) (lf 811091))) (node (node (lf 1237015) (lf 1035940071326973957) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 9150620990736868098106) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 5903597691702104670220) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980484285) (lf 6789122477532624715798) (lf 16980484285) (lf 16980484285))) (node (node (lf 4228079639) (lf 1080989263820882020) (lf 4228079639) (lf 4228079639)) (node (lf 104466222612656) (lf 1135032458745249876) (lf 104466222612656) (lf 104466222612656)) (node (lf 53332287299617) (lf 6936804511016068513804) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473717) (lf 7010609509406131847194) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1613957) (lf 3482023) (lf 6936768496512700645414) (lf 1613957)) (node (lf 12550758539) (lf 1116992771199516724) (lf 12550758539) (lf 12550758539)) (node (lf 14027432139) (lf 855765299705135124) (lf 14027432139) (lf 14027432139)) (node (lf 7315693645) (lf 7010591488410552565774) (lf 7315693645) (lf 7315693645))) (node (node (lf 5301739535) (lf 138546787024901) (lf 8191246185913173721150) (lf 5301739535)) (node (lf 1466419) (lf 8412724203990356328502) (lf 1466419) (lf 1466419)) (node (lf 132506252353681) (lf 1022425978204897318) (lf 132506252353681) (lf 132506252353681)) (node (lf 8389599349) (lf 8191102047635353419796) (lf 8389599349) (lf 8389599349))) (node (node (lf 5972893719) (lf 1035941170838618117) (lf 5972893719) (lf 5972893719)) (node (lf 11584834534455803985946) (lf 8855401037858544992332) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 136904298930391) (lf 7231790286609372577804) (lf 136904298930391) (lf 136904298930391)) (node (lf 1729450434685173856) (lf 792716004769005590) (lf 1729450434685173856) (lf 1729450434685173856))) (node (node (lf 6509830161) (lf 1135039056419192944) (lf 6509830161) (lf 6509830161)) (node (lf 55531042086981) (lf 9150666042126304673878) (lf 55531042086981) (lf 55531042086981)) (node (lf 843875) (lf 7674728317161321299980) (lf 843875) (lf 843875)) (node (lf 3473723) (lf 999883786651680794) (lf 3473723) (lf 3473723)))) (node (node (node (lf 204817) (lf 3506557) (lf 7305757426680649449520) (lf 204817)) (node (lf 103915728511117) (lf 1135020364117164084) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535523106831) (lf 1022418280549646358) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 8191291195521168441358) (lf 1957999) (lf 1957999))) (node (node (lf 9731956877) (lf 1135007170581987382) (lf 972891875701358672) (lf 9731956877)) (node (lf 93091568025198314593337364) (lf 7896125300132025040954) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972369477) (lf 1022431476971077688) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147495) (lf 7231970434992514236436) (lf 8121147495) (lf 8121147495))) (node (node (lf 14564139161) (lf 136347495596037) (lf 14564139161) (lf 14564139161)) (node (lf 68723570860085) (lf 1008919572671791182) (lf 68723570860085) (lf 68723570860085)) (node (lf 1663131) (lf 6051225687487578062860) (lf 1663131) (lf 1663131)) (node (lf 3277077) (lf 8191246163922941165590) (lf 3277077) (lf 3277077))) (node (node (lf 88255274414891845003001860) (lf 6863008545114027376684) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821735768226848774) (lf 9150666049822886068324) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003074083391570215076) (lf 7674512145478718750734) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440973) (lf 6936804522011184791584) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1384593) (lf 918828890909671468) (lf 8191291214212866113584) (lf 1384593)) (node (lf 16040583345) (lf 1135030259721961524) (lf 16040583345) (lf 16040583345)) (node (lf 122609439694991) (lf 1022431474957811738) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129454063665) (lf 6051225691885624573972) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013707411) (lf 1080966172666970119) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 1080966172667183162) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151174) (lf 1022435875822960708) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121032793) (lf 8191327227616722354196) (lf 8121032793) (lf 8121032793))) (node (node (lf 4093812749) (lf 1135024762902249558) (lf 4093812749) (lf 4093812749)) (node (lf 516155) (lf 9298185947122674466894) (lf 516155) (lf 516155)) (node (lf 6376054863) (lf 7010483400919983849484) (lf 6376054863) (lf 6376054863)) (node (lf 3162407) (lf 720660609754202138) (lf 3162407) (lf 3162407))) (node (node (lf 12282290339) (lf 8412634126500250615852) (lf 12282290339) (lf 12282290339)) (node (lf 5973286981) (lf 846753702403866636) (lf 5973286981) (lf 5973286981)) (node (lf 66527500754985) (lf 5903651735997144842254) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490133) (lf 7305793446681575456800) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 90119) (lf 3473751) (lf 891800694129475616) (lf 90119)) (node (lf 2751782949) (lf 963864884029325356) (lf 2751782949) (lf 2751782949)) (node (lf 13490512069) (lf 1022431474018287628) (lf 13490512069) (lf 13490512069)) (node (lf 909421) (lf 7231817309306648477710) (lf 909421) (lf 909421))) (node (node (lf 7379454317793767374980) (lf 1026915281966759980) (lf 8191201146618365050936) (lf 7379454317793767374980)) (node (lf 12819161231) (lf 1117019159478976564) (lf 12819161231) (lf 12819161231)) (node (lf 8781587041621250719886) (lf 1022408385615937568) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507124990128) (lf 7010456383720266088468) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 12013756563) (lf 1135009369739460666) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841239) (lf 9150548933142830039098) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610110881991) (lf 1022439174492110918) (lf 122610110881991) (lf 122610110881991)) (node (lf 136905641107641) (lf 6789095455934860443670) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 2214813719) (lf 1117015860944044037) (lf 2214813719) (lf 2214813719)) (node (lf 12819325111) (lf 1035945568885194836) (lf 12819325111) (lf 12819325111)) (node (lf 123710025162959) (lf 6936714439023520940044) (lf 123710025162959) (lf 123710025162959)) (node (lf 3440941) (lf 8191102050933888303130) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597587) (lf 3506533) (lf 7231970443788607258660) (lf 1597587)) (node (lf 828759099802173604) (lf 8855464070661142249516) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1663115) (lf 1022431474152505358) (lf 1663115) (lf 1663115)) (node (lf 1958059) (lf 6936714440123032567822) (lf 1958059) (lf 1958059))) (node (node (lf 5167521805) (lf 123151745187845) (lf 882808888037507132) (lf 5167521805)) (node (lf 1450157) (lf 8855364996966898057270) (lf 1450157) (lf 1450157)) (node (lf 114912858316945) (lf 1022421580024102948) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007267) (lf 8191075026037589147668) (lf 2007267) (lf 2007267))) (node (node (lf 118209782161559) (lf 1117004865827602437) (lf 118209782161559) (lf 118209782161559)) (node (lf 11511308765289750265880) (lf 8855365009061525962828) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332287348821) (lf 8190993956846249820172) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720439936224313406) (lf 7674566193072293806102) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 4228046863) (lf 1135032458745249797) (lf 4228046863) (lf 4228046863)) (node (lf 4765294659) (lf 1135039055815114836) (lf 4765294659) (lf 4765294659)) (node (lf 15101321425) (lf 7231970430594467725324) (lf 15101321425) (lf 15101321425)) (node (lf 3424567) (lf 7231979445490303877146) (lf 3424567) (lf 3424567)))) (node (node (node (lf 581639) (lf 3506547) (lf 7010609516003201613862) (lf 581639)) (node (lf 33538393350157) (lf 1035930175722176564) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027432133) (lf 1022431474555158548) (lf 14027432133) (lf 14027432133)) (node (lf 16175177957) (lf 8191201123528620867598) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187857) (lf 100064484294710) (lf 8191327250706466537534) (lf 1187857)) (node (lf 12282388643) (lf 8486529194683838267446) (lf 12282388643) (lf 12282388643)) (node (lf 8855446076609906933904) (lf 1022420481317765168) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8389566549) (lf 7674638249566820237332) (lf 8389566549) (lf 8389566549))) (node (node (lf 5972959257) (lf 1135020364721520718) (lf 5972959257) (lf 5972959257)) (node (lf 103916399583387) (lf 8855446073854818779212) (lf 103916399583387) (lf 103916399583387)) (node (lf 136904298930329) (lf 5682272791614206427148) (lf 136904298930329) (lf 136904298930329)) (node (lf 3514795) (lf 7010609507207108591638) (lf 3514795) (lf 3514795))) (node (node (lf 11208532131) (lf 1135043453861691399) (lf 11208532131) (lf 11208532131)) (node (lf 125907840344261) (lf 9150612004428334268512) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 936825695286984716) (lf 1876069) (lf 1876069)) (node (lf 3178821) (lf 8191093047033168429088) (lf 3178821) (lf 3178821)))) (node (node (node (lf 598057) (lf 3441023) (lf 7305766433879904206896) (lf 598057)) (node (lf 8707709976289488486564) (lf 136347495596084) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644899552838074382) (lf 999881587292880918) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449927759) (lf 5903633724897170210836) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456909) (lf 102260219002885) (lf 11879456909) (lf 11879456909)) (node (lf 34638441930791) (lf 9150503897146556252218) (lf 34638441930791) (lf 34638441930791)) (node (lf 12544308436063486623764) (lf 1022431477239513148) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 974903) (lf 7231979442191768993812) (lf 974903) (lf 974903))) (node (node (lf 12550627467) (lf 1026938369496236037) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810925) (lf 1135020364117213262) (lf 68723570810925) (lf 68723570810925)) (node (lf 2072801) (lf 7010456379322219577356) (lf 2072801) (lf 2072801)) (node (lf 3326231) (lf 6051252716781923729434) (lf 3326231) (lf 3326231))) (node (node (lf 1026913085091496068) (lf 9150404810258172526636) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7896134315035445444742) (lf 9298276032309361573990) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563297027211302) (lf 5903633721598635327502) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440975) (lf 7010609512704666730528) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211609) (lf 8191327234213792120864) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 1116987273641623596) (lf 3288670245) (lf 3288670245)) (node (lf 14564270277) (lf 1022398488803180558) (lf 14564270277) (lf 14564270277)) (node (lf 909411) (lf 8191048001141289992206) (lf 909411) (lf 909411))) (node (node (lf 10403029131) (lf 1035922481221517356) (lf 855785091249979448) (lf 10403029131)) (node (lf 1071961176731369638) (lf 7527109351664846848054) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1712209) (lf 1022421579755667488) (lf 1712209) (lf 1712209)) (node (lf 132506990543024) (lf 7969687075554907602964) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 5704458261) (lf 112159112200268) (lf 5704458261) (lf 5704458261)) (node (lf 135801968320663) (lf 8855446063959214129210) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976631447) (lf 124808529248336) (lf 122609976631447) (lf 122609976631447)) (node (lf 1121531563521802424) (lf 7305604289999667413014) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2214780943) (lf 1135030259721961477) (lf 2214780943) (lf 2214780943)) (node (lf 12819308721) (lf 1035951066443415636) (lf 12819308721) (lf 12819308721)) (node (lf 53332690018385) (lf 8191102043237306908684) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178801) (lf 7674638252865355120666) (lf 3178801) (lf 3178801)))) (node (node (node (lf 106501) (lf 3211625) (lf 846766896878944292) (lf 106501)) (node (lf 11611234467) (lf 9150666019036560490540) (lf 11611234467) (lf 11611234467)) (node (lf 44535388872717) (lf 1022401787740766228) (lf 44535388872717) (lf 44535388872717)) (node (lf 1071986468854513834) (lf 6936768483318561112078) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 112711552868493) (lf 125353251864628) (lf 936852083566051388) (lf 112711552868493)) (node (lf 1974449) (lf 1035927976699134006) (lf 1974449) (lf 1974449)) (node (lf 123709085573265) (lf 1022435873675477028) (lf 123709085573265) (lf 123709085573265)) (node (lf 2023635) (lf 6936714443421567451156) (lf 2023635) (lf 2023635))) (node (node (lf 7896026202252887867526) (lf 113255335444485) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711622839) (lf 1008918473160163404) (lf 16711622839) (lf 16711622839)) (node (lf 103972048137830297584173128) (lf 5903624713299868942348) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 991345) (lf 8191093041535610290198) (lf 991345) (lf 991345))) (node (node (lf 10551960982613844508694) (lf 1080990363466727526) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 13624729795) (lf 9150593984532266614870) (lf 13624729795) (lf 13624729795)) (node (lf 123710025113761) (lf 846753702739410956) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227961) (lf 855768598575562778) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1630343) (lf 3187075) (lf 8191291208715307974694) (lf 1630343)) (node (lf 90673421238059478307651596) (lf 112155823800372) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306155323533) (lf 1022439171136667668) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484325) (lf 8191210130727875624974) (lf 16980484325) (lf 16980484325))) (node (node (lf 5435957263) (lf 1035927976698888197) (lf 8191291225207982391364) (lf 5435957263)) (node (lf 837769598262853778) (lf 8855473083357955145782) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5704933443) (lf 1022435874480783408) (lf 5704933443) (lf 5704933443)) (node (lf 7852433461) (lf 7010591491709087449108) (lf 7852433461) (lf 7852433461))) (node (node (lf 12416393367) (lf 123154228576340) (lf 12416393367) (lf 12416393367)) (node (lf 855787295844221082) (lf 8855464088253328293964) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1117012018962432152) (lf 6789077436038792790028) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3227913) (lf 7305766419586253045782) (lf 3227913) (lf 3227913))) (node (node (lf 8338730055520019054755) (lf 927836086473228332) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026932878448541828) (lf 9298194964217533874272) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598382910851810972958756) (lf 5682263785514463297550) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3211591) (lf 6936768493214165762080) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1384583) (lf 3277185) (lf 855780693203468336) (lf 1384583)) (node (lf 8707709976289488437388) (lf 1080981565829988404) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405666967751) (lf 1022407285701640218) (lf 131405666967751) (lf 131405666967751)) (node (lf 1974511) (lf 6936651393026784149524) (lf 1974511) (lf 1974511))) (node (node (lf 14027202705) (lf 963872583899070522) (lf 14027202705) (lf 14027202705)) (node (lf 34638307680295) (lf 8855364999165921312826) (lf 34638307680295) (lf 34638307680295)) (node (lf 1761367) (lf 1022424880303865918) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 8191210134026410508308) (lf 16712130791) (lf 16712130791))) (node (node (lf 4093911067) (lf 1080981565829988357) (lf 4093911067) (lf 4093911067)) (node (lf 16980091067) (lf 8855401038958056620110) (lf 16980091067) (lf 16980091067)) (node (lf 1826911) (lf 8191048000041778364428) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 6936696432321592819738) (lf 3490077) (lf 3490077))) (node (node (lf 10846928731713944436742) (lf 8264979109117012951084) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8486466157489704943750) (lf 1022399588180606988) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108012517094375590) (lf 7010438366023221690382) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3244369) (lf 846764697855688736) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138823) (lf 3342681) (lf 7010555471708161441828) (lf 1138823)) (node (lf 7046832169) (lf 8855401020266358947884) (lf 7046832169) (lf 7046832169)) (node (lf 13893214411) (lf 1022407284896333838) (lf 13893214411) (lf 13893214411)) (node (lf 614443) (lf 6789122473134578204686) (lf 614443) (lf 614443))) (node (node (lf 11476787339) (lf 1135001673023848492) (lf 999900279326097464) (lf 11476787339)) (node (lf 1071961176328683662) (lf 8855274924974350483510) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 62127843418185) (lf 1022435873407041568) (lf 62127843418185) (lf 62127843418185)) (node (lf 974947) (lf 6125039689778361270292) (lf 974947) (lf 974947))) (node (node (lf 83572884127876) (lf 1008918473160097799) (lf 83572884127876) (lf 83572884127876)) (node (lf 9076626847213796245654) (lf 8855464078357723643962) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 5460875833932270125068) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711436585663037500) (lf 693636812966674454) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 6375612431) (lf 1035953265466703877) (lf 6375612431) (lf 6375612431)) (node (lf 12685090977) (lf 1035953265466703956) (lf 12685090977) (lf 12685090977)) (node (lf 53332689952801) (lf 7674638245168773726220) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309873) (lf 7010591495007622332442) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1155205) (lf 3457387) (lf 7969876235535350530084) (lf 1155205)) (node (lf 1532075) (lf 100061195714612) (lf 1532075) (lf 1532075)) (node (lf 12249124497688531386380) (lf 1022413882368851988) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584194637) (lf 7674638246268285353998) (lf 7584194637) (lf 7584194637))) (node (node (lf 918828891447050372) (lf 136347495333893) (lf 8191237178713918963774) (lf 918828891447050372)) (node (lf 132503030833297) (lf 8855401025763917086774) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353741) (lf 1022418281623388198) (lf 132506252353741) (lf 132506252353741)) (node (lf 1728691) (lf 738671709728833556) (lf 1728691) (lf 1728691))) (node (node (lf 1677910037) (lf 1008919575154917454) (lf 1677910037) (lf 1677910037)) (node (lf 1531963) (lf 1135019264605585484) (lf 1531963) (lf 1531963)) (node (lf 103972048137830297584074776) (lf 6789068428839538032652) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8389599329) (lf 7010555464011580047382) (lf 8389599329) (lf 8389599329))) (node (node (lf 270353) (lf 1117024657909678192) (lf 270353) (lf 270353)) (node (lf 55530505150531) (lf 9150611998930776129622) (lf 55530505150531) (lf 55530505150531)) (node (lf 123709622460577) (lf 7969849200743446724620) (lf 123709622460577) (lf 123709622460577)) (node (lf 3359035) (lf 8191291202118238208026) (lf 3359035) (lf 3359035)))) (node (node (node (lf 204805) (lf 3416479) (lf 828759095439196208) (lf 204805)) (node (lf 103915460059277) (lf 1008919572671742004) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707800064226900869260) (lf 1022407285433204758) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484269) (lf 7674737325460087685134) (lf 16980484269) (lf 16980484269))) (node (node (lf 3288604689) (lf 1080963975187660854) (lf 8191327255104513048646) (lf 3288604689)) (node (lf 31339638464533) (lf 9298276005921082507318) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 855785090914435128) (lf 14430134419) (lf 14430134419)) (node (lf 138555110105316) (lf 8191183112428646236180) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 14563877013) (lf 126452763508820) (lf 14563877013) (lf 14563877013)) (node (lf 1548349) (lf 9150666036628746534988) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 7969669056758351577100) (lf 1827019) (lf 1827019)) (node (lf 3195149) (lf 855766399552307222) (lf 3195149) (lf 3195149))) (node (node (lf 55528894341157) (lf 1080958476085526572) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 8855473108646722584676) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1099008066820260036) (lf 6936642382528994508814) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3342663) (lf 7674638256163890004000) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1384581) (lf 819749699107340332) (lf 882802290967740464) (lf 1384581)) (node (lf 12819243175) (lf 1035951066443415604) (lf 12819243175) (lf 12819243175)) (node (lf 131405666967695) (lf 1022420479841370138) (lf 131405666967695) (lf 131405666967695)) (node (lf 1974385) (lf 7969669061156398088212) (lf 1974385) (lf 1974385))) (node (node (lf 1812127763) (lf 1026922978682372154) (lf 1812127763) (lf 1812127763)) (node (lf 93696104730989123407855638) (lf 1008908577555513402) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106488855) (lf 124807321288766) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781943) (lf 8191246162823429537812) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214764557) (lf 1117010364392734806) (lf 2214764557) (lf 2214764557)) (node (lf 1564735) (lf 9150593980134220103758) (lf 1564735) (lf 1564735)) (node (lf 6510338127) (lf 6493974566855176880140) (lf 6510338127) (lf 6510338127)) (node (lf 3195173) (lf 7674566195271317061658) (lf 3195173) (lf 3195173))) (node (node (lf 12282306727) (lf 9150422824656682041388) (lf 12282306727) (lf 12282306727)) (node (lf 5973286983) (lf 1022408384273760268) (lf 5973286983) (lf 5973286983)) (node (lf 57731273498697) (lf 7969669057857863204878) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391829) (lf 7969849211738563002400) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 7010591500505180471332) (lf 1204363)) (node (lf 12416524455) (lf 8486511174787770613804) (lf 12416524455) (lf 12416524455)) (node (lf 13893198019) (lf 1022420479036063758) (lf 13893198019) (lf 13893198019)) (node (lf 1941707) (lf 7674566188674247294990) (lf 1941707) (lf 1941707))) (node (node (lf 7453250302387237781643) (lf 113258623778868) (lf 8191210156016643063868) (lf 7453250302387237781643)) (node (lf 1369155862660481064) (lf 8486421108292781178934) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 101553901350691461298454544) (lf 1022408385884373028) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 811059) (lf 7010483405318030360596) (lf 811059) (lf 811059))) (node (node (lf 5838675991) (lf 1035940073407561804) (lf 5838675991) (lf 5838675991)) (node (lf 31339772813353) (lf 9298194943326812946490) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076770979996205891734) (lf 6493893502061884063756) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104597409980) (lf 6936696430122569564182) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 6375563287) (lf 1080989262411497479) (lf 6375563287) (lf 6375563287)) (node (lf 104466222612640) (lf 1080990361923141716) (lf 104466222612640) (lf 104466222612640)) (node (lf 6510288929) (lf 7010591487311040937996) (lf 6510288929) (lf 6510288929)) (node (lf 3506485) (lf 7674692296060883664922) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1105927) (lf 3359091) (lf 8191147093527231856678) (lf 1105927)) (node (lf 1417261) (lf 1135007169977434164) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 1022421578950361108) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693613) (lf 8191183109130111352846) (lf 7315693613) (lf 7315693613))) (node (node (lf 9961593089371192508422) (lf 138547391594548) (lf 891817186803892286) (lf 9961593089371192508422)) (node (lf 3691421747) (lf 8486511180285328752694) (lf 3691421747) (lf 3691421747)) (node (lf 8855446076609906966728) (lf 1022431475763118118) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8121131109) (lf 6789194534027151147028) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214797333) (lf 1080977167783411717) (lf 2214797333) (lf 2214797333)) (node (lf 11584825526706189451290) (lf 9150548943038434689100) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123709622509721) (lf 7674512144379207122956) (lf 123709622509721) (lf 123709622509721)) (node (lf 3162371) (lf 6936804516513626652694) (lf 3162371) (lf 3162371))) (node (node (lf 15100813465) (lf 1135039055815114759) (lf 15100813465) (lf 15100813465)) (node (lf 97926090784102505085681668) (lf 9298239994716249522262) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876195) (lf 7969876222341210996748) (lf 1876195) (lf 1876195)) (node (lf 3506491) (lf 6493992592248802672672) (lf 3506491) (lf 3506491)))) (node (node (node (lf 335889) (lf 3539325) (lf 7674692308155511570480) (lf 335889)) (node (lf 103915460010125) (lf 117653516222516) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232238784527) (lf 1022424877619511318) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584211047) (lf 936826794798612494) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805715087) (lf 918836587491065914) (lf 999913473465630800) (lf 10805715087)) (node (lf 93091568007182266614972436) (lf 8265060181606887161914) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 46734814781461) (lf 1022435875017654328) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 7674692292762348781588) (lf 8121147479) (lf 8121147479))) (node (node (lf 7969822190145161576596) (lf 136348368306260) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4094124077) (lf 1026933971449708622) (lf 4094124077) (lf 4094124077)) (node (lf 14967005339) (lf 6125012663782550487052) (lf 14967005339) (lf 14967005339)) (node (lf 3162391) (lf 8191291199919214952470) (lf 3162391) (lf 3162391))) (node (node (lf 88255274414894044227608580) (lf 7527091331768779194412) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 118211393167559) (lf 9298240002412830916708) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892455) (lf 7969660050658608447502) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 7010591498306157215776) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1646737) (lf 927836090298646572) (lf 999895881279586352) (lf 1646737)) (node (lf 16040468623) (lf 1035953265466703924) (lf 16040468623) (lf 16040468623)) (node (lf 122609439662223) (lf 1022435873004388378) (lf 122609439662223) (lf 122609439662223)) (node (lf 7583965233) (lf 6125012668180596998164) (lf 7583965233) (lf 7583965233))) (node (node (lf 14161191059) (lf 1080966174210916410) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091735) (lf 1116994970223018042) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151126) (lf 1022439174357893188) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121032761) (lf 999880488116797460) (lf 8121032761) (lf 8121032761))) (node (node (lf 1279055281669750804) (lf 1026943869269082208) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 516151) (lf 9150666037728258162766) (lf 516151) (lf 516151)) (node (lf 778327) (lf 7674566187574735667212) (lf 778327) (lf 778327)) (node (lf 3211559) (lf 6936714446720102334490) (lf 3211559) (lf 3211559))) (node (node (lf 15503515811) (lf 8855355984270085161004) (lf 15503515811) (lf 15503515811)) (node (lf 7047028805) (lf 1022420478901846028) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642341) (lf 6493947546356924235790) (lf 66528037642341) (lf 66528037642341)) (node (lf 3539285) (lf 8191237162221244547104) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 286727) (lf 3490135) (lf 7969930276531855818784) (lf 286727)) (node (lf 3288670247) (lf 1008900880974118956) (lf 3288670247) (lf 3288670247)) (node (lf 14027399367) (lf 1022435872064864268) (lf 14027399367) (lf 14027399367)) (node (lf 893027) (lf 7305604285601620901902) (lf 893027) (lf 893027))) (node (node (lf 1006739467) (lf 1026915279751708679) (lf 846777891995222072) (lf 1006739467)) (node (lf 16040386703) (lf 1117024657037197364) (lf 16040386703) (lf 16040386703)) (node (lf 8781650092566125297806) (lf 1022413883174158368) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1085498367919390896) (lf 7231817312605183361044) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14161240211) (lf 927853678659469317) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 9298122885732774887482) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881943) (lf 124807858159686) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905708437720) (lf 6936669408524805292054) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 2214813711) (lf 1117015861816655968) (lf 2214813711) (lf 2214813711)) (node (lf 12819341497) (lf 1080981565829988436) (lf 12819341497) (lf 12819341497)) (node (lf 14967038159) (lf 7010501415318493364236) (lf 14967038159) (lf 14967038159)) (node (lf 3457325) (lf 6936768489915630878746) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597603) (lf 3539301) (lf 7674692301558441803812) (lf 1597603)) (node (lf 1400875) (lf 9150611975841031946284) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1022435872199081998) (lf 1679437) (lf 1679437)) (node (lf 1859787) (lf 8191093037137563779086) (lf 1859787) (lf 1859787))) (node (node (lf 5167751181) (lf 123154228576308) (lf 7969885255928744820796) (lf 5167751181)) (node (lf 16174686381) (lf 9150512902146787754038) (lf 16174686381) (lf 16174686381)) (node (lf 123709085573321) (lf 1022424878559035428) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007251) (lf 720657311219318804) (lf 2007251) (lf 2007251))) (node (node (lf 118209782145171) (lf 1117004866700378188) (lf 118209782145171) (lf 118209782145171)) (node (lf 11511308765289616048152) (lf 9150512914241415659596) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526426882133) (lf 639588119879991308) (lf 66526426882133) (lf 66526426882133)) (node (lf 1024121) (lf 7969714098252183502870) (lf 1024121) (lf 1024121))) (node (node (lf 6375530511) (lf 1135032459349426276) (lf 6375530511) (lf 6375530511)) (node (lf 13356277955) (lf 1135043453861691476) (lf 13356277955) (lf 13356277955)) (node (lf 15101321377) (lf 7674692288364302270476) (lf 15101321377) (lf 15101321377)) (node (lf 3506487) (lf 7674701303260138422298) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1171591) (lf 3539315) (lf 8191210143922015158310) (lf 1171591)) (node (lf 33538124849165) (lf 1080966172666970164) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724033677) (lf 972858890016981012) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980517101) (lf 846754802251038734) (lf 16980517101) (lf 16980517101))) (node (node (lf 1140973581) (lf 100064618512438) (lf 972881980096708670) (lf 1140973581)) (node (lf 12282388627) (lf 8855464076158700388406) (lf 12282388627) (lf 12282388627)) (node (lf 8855446076609772716176) (lf 1022424879364341808) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8389566517) (lf 8191147083631627206676) (lf 8389566517) (lf 8389566517))) (node (node (lf 5973155865) (lf 117653516222469) (lf 5973155865) (lf 5973155865)) (node (lf 105015911276699) (lf 9150593979034708475980) (lf 105015911276699) (lf 105015911276699)) (node (lf 1117015867454570696) (lf 5903633720499123699724) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3383707) (lf 7305757412386998288406) (lf 3383707) (lf 3383707))) (node (node (lf 11476967587) (lf 1135043454599921784) (lf 11476967587) (lf 11476967587)) (node (lf 918844288368394372) (lf 9298185957018279116896) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731139018789) (lf 8191327223218675843084) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195205) (lf 6789149504627947126816) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79791760605869320014184452) (lf 3473791) (lf 7674701315354766327856) (lf 79791760605869320014184452)) (node (lf 8707655931444491223180) (lf 138546787287092) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609573945547) (lf 1022439171270885398) (lf 122609573945547) (lf 122609573945547)) (node (lf 909391) (lf 6051207677487115059220) (lf 909391) (lf 909391))) (node (node (lf 14026940557) (lf 102263507550266) (lf 14026940557) (lf 14026940557)) (node (lf 34638441930775) (lf 9298077849736501100602) (lf 34638441930775) (lf 34638441930775)) (node (lf 102762974708232082422267924) (lf 1022435875286089788) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986798679) (lf 7305766418486741418004) (lf 7986798679) (lf 7986798679))) (node (node (lf 102264984453258) (lf 1026938371845161046) (lf 102264984453258) (lf 102264984453258)) (node (lf 8389107765) (lf 8265105228598277226574) (lf 8389107765) (lf 8389107765)) (node (lf 2072781) (lf 7305604284502109274124) (lf 2072781) (lf 2072781)) (node (lf 3375389) (lf 6125039693076896153626) (lf 3375389) (lf 3375389))) (node (node (lf 1026915284114751620) (lf 9297978762848117375020) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8486430125394151096454) (lf 9298276037806919712880) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805189808295) (lf 6493929531958414721038) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457359) (lf 7674692299359418548256) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138821) (lf 3227993) (lf 999887085186564128) (lf 1138821)) (node (lf 3825541157) (lf 1135001672419541036) (lf 3825541157) (lf 3825541157)) (node (lf 14564335817) (lf 1022399588314824718) (lf 14564335817) (lf 14564335817)) (node (lf 909387) (lf 693632414920163342) (lf 909387) (lf 909387))) (node (node (lf 11476770955) (lf 1080958477495304236) (lf 7969885253729721565240) (lf 11476770955)) (node (lf 1071953479747289230) (lf 837769591886659638) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 53331750412365) (lf 1022424878290599968) (lf 53331750412365) (lf 53331750412365)) (node (lf 958563) (lf 8191048004439824875540) (lf 958563) (lf 958563))) (node (node (lf 5704687637) (lf 963882479369502796) (lf 5704687637) (lf 5704687637)) (node (lf 7010591510958326464662) (lf 9150593969139103825978) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 1022439175700070488) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905708208312) (lf 7674539171474529533974) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 4228128791) (lf 1135030260326170720) (lf 4228128791) (lf 4228128791)) (node (lf 12819308705) (lf 1080987063388209236) (lf 12819308705) (lf 12819308705)) (node (lf 6510338137) (lf 6936768482219049484300) (lf 6510338137) (lf 6510338137)) (node (lf 3211569) (lf 8191147086930162090010) (lf 3211569) (lf 3211569)))) (node (node (node (lf 172037) (lf 3309929) (lf 7969849213937586257956) (lf 172037)) (node (lf 12550774955) (lf 9298239971626505338924) (lf 12550774955) (lf 12550774955)) (node (lf 12249124497688531386436) (lf 1022405086275698708) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941613) (lf 7010555459613533536270) (lf 1941613) (lf 1941613))) (node (node (lf 774698310208405636) (lf 126450682724357) (lf 8191327249606954909756) (lf 774698310208405636)) (node (lf 11879686313) (lf 1080963973643927606) (lf 11879686313) (lf 11879686313)) (node (lf 132505178595473) (lf 1022439172210409508) (lf 132505178595473) (lf 132505178595473)) (node (lf 2023603) (lf 7010501419716539875348) (lf 2023603) (lf 2023603))) (node (node (lf 963870386017198214) (lf 113258623828046) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 16711622825) (lf 1035940071327039564) (lf 16711622825) (lf 16711622825)) (node (lf 103971162662587912732344344) (lf 6051198665889813790732) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 991329) (lf 6936723451720333836310) (lf 991329) (lf 991329))) (node (node (lf 10551960982613844508686) (lf 1117019159478976517) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 14161600707) (lf 9298167937122211463254) (lf 14161600707) (lf 14161600707)) (node (lf 15101272273) (lf 7231979437793722482700) (lf 15101272273) (lf 15101272273)) (node (lf 3277113) (lf 8191237158922709663770) (lf 3277113) (lf 3277113)))) (node (node (node (lf 139271) (lf 3219847) (lf 8191327237512327004198) (lf 139271)) (node (lf 90673421238057828838834188) (lf 1008918473160097844) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15906480325) (lf 124804502716436) (lf 15906480325) (lf 15906480325)) (node (lf 15906676941) (lf 7305793436785970806798) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731789) (lf 1080963973643681797) (lf 936856481612562500) (lf 2214731789)) (node (lf 33538661834773) (lf 9150620988537844842550) (lf 33538661834773) (lf 33538661834773)) (node (lf 5704933395) (lf 1022439173015715888) (lf 5704933395) (lf 5704933395)) (node (lf 16980582645) (lf 7231952420594004721684) (lf 16980582645) (lf 16980582645))) (node (node (lf 14563877015) (lf 125351037140997) (lf 14563877015) (lf 14563877015)) (node (lf 855787295844155546) (lf 9150611993433217990732) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 9150593986187843141784) (lf 6936651388628737638412) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3260681) (lf 7674701301061115166742) (lf 3260681) (lf 3260681))) (node (node (lf 1351717) (lf 94563637559340) (lf 1351717) (lf 1351717)) (node (lf 1026932878649892996) (lf 9150666047623862812768) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 107598678076771388835266596) (lf 5903624714399380570126) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227975) (lf 7010555469509138186272) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1646727) (lf 94566925828103) (lf 7305793455477668479024) (lf 1646727)) (node (lf 11879669927) (lf 1117010363385823284) (lf 11879669927) (lf 11879669927)) (node (lf 114912858267791) (lf 1022408385213284378) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911055) (lf 7010438369321756573716) (lf 16040911055) (lf 16040911055))) (node (node (lf 7674638256168252850316) (lf 1008908580172857402) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638307680279) (lf 9150512904345811009594) (lf 34638307680279) (lf 34638307680279)) (node (lf 48934106587159) (lf 1022431477373730878) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130775) (lf 855765300040679444) (lf 16712130775) (lf 16712130775))) (node (node (lf 1812111373) (lf 1080981567239487574) (lf 1812111373) (lf 1812111373)) (node (lf 139100906021037) (lf 9150548944137946316878) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510338135) (lf 693631315408535564) (lf 6510338135) (lf 6510338135)) (node (lf 3522845) (lf 7010483408616565243930) (lf 3522845) (lf 3522845))) (node (node (lf 10847144904496058220550) (lf 8412553061706957799468) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1646665) (lf 1022401787203895308) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 7231799294908138962958) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260753) (lf 7231979448788838760480) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 8191147092427720228900) (lf 1204359)) (node (lf 7046897705) (lf 9150548925446248644652) (lf 7046897705) (lf 7046897705)) (node (lf 13758980291) (lf 1022408384407977998) (lf 13758980291) (lf 13758980291)) (node (lf 13355938164704931299370) (lf 6936696425724523053070) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 13624270987) (lf 100064484048948) (lf 7231979464182001549372) (lf 13624270987)) (node (lf 1450033) (lf 9297996782744185028662) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 999887084851019808) (lf 62128917192781) (lf 62128917192781)) (node (lf 974931) (lf 6493974571253223391252) (lf 974931) (lf 974931))) (node (node (lf 10000416900) (lf 1008918475777507404) (lf 10000416900) (lf 10000416900)) (node (lf 9076653869361651826838) (lf 9150611983537613340730) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 5534662810227242549260) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549869) (lf 6125039690877872898070) (lf 16980549869) (lf 16980549869))) (node (node (lf 6375858209) (lf 1035953267547095140) (lf 6375858209) (lf 6375858209)) (node (lf 12685025441) (lf 1080989262411497556) (lf 12685025441) (lf 12685025441)) (node (lf 6510338081) (lf 8191147079233580695564) (lf 6510338081) (lf 6510338081)) (node (lf 3375413) (lf 7674674281662374150170) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1220741) (lf 3506539) (lf 999889284209819684) (lf 1220741)) (node (lf 1400971) (lf 1008906378532012084) (lf 1400971) (lf 1400971)) (node (lf 12249124496039062568972) (lf 1022418280415428628) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584194605) (lf 8191147080333092323342) (lf 7584194605) (lf 7584194605))) (node (node (lf 918828891648401540) (lf 136348368306228) (lf 882809987549134910) (lf 918828891648401540)) (node (lf 16174686377) (lf 9150548930943806783542) (lf 16174686377) (lf 16174686377)) (node (lf 132505178579089) (lf 1022421580158320678) (lf 132505178579089) (lf 132505178579089)) (node (lf 1108019663920054450) (lf 6789149498030877360148) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 2214797335) (lf 1008919575289135182) (lf 2214797335) (lf 2214797335)) (node (lf 11584834534455804051498) (lf 8265105227498765598796) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 103972048137830297449857048) (lf 6936642381429482881036) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8389533793) (lf 7674638250666331865110) (lf 8389533793) (lf 8389533793))) (node (node (lf 794657) (lf 1117024658043895920) (lf 794657) (lf 794657)) (node (lf 46734412161093) (lf 8855473100950141190230) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976446263456) (lf 8191210129628363997196) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3391803) (lf 936833391868379162) (lf 3391803) (lf 3391803)))) (node (node (node (lf 335877) (lf 3441021) (lf 7010609521500759752752) (lf 335877)) (node (lf 103915728511141) (lf 1080977167783411764) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 1022408384944848918) (lf 1695823) (lf 1695823)) (node (lf 15906480301) (lf 8191246159524894654478) (lf 15906480301) (lf 15906480301))) (node (node (lf 5436088337) (lf 1116992772072472630) (lf 999907975907491910) (lf 5436088337)) (node (lf 33538661720085) (lf 7600977394952135344186) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728707) (lf 1022421581366280248) (lf 1728707) (lf 1728707)) (node (lf 2023543) (lf 828743702276407316) (lf 2023543) (lf 2023543))) (node (node (lf 12416458905) (lf 131948912214021) (lf 12416458905) (lf 12416458905)) (node (lf 33539064504365) (lf 9298239989218691383372) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826971) (lf 8191029985643268849676) (lf 1826971) (lf 1826971)) (node (lf 3162383) (lf 7674728322658879438870) (lf 3162383) (lf 3162383))) (node (node (lf 88253503491431971867082756) (lf 1116987273641361452) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217785703672605851654) (lf 9150621013826612281444) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099008066820260004) (lf 7010429358823966933006) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3375437) (lf 8191147090228696973344) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1646725) (lf 837764097616855084) (lf 8191246178216592326704) (lf 1646725)) (node (lf 11879637135) (lf 1080987063388209204) (lf 11879637135) (lf 11879637135)) (node (lf 122609439695047) (lf 1022424877887946778) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584161873) (lf 8191029990041315360788) (lf 7584161873) (lf 7584161873))) (node (node (lf 10134659219) (lf 1080966172666970117) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 1026922976333430842) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232641470535) (lf 1022425980218163268) (lf 52232641470535) (lf 52232641470535)) (node (lf 16577650871) (lf 8191291198819703324692) (lf 16577650871) (lf 16577650871))) (node (node (lf 4093911061) (lf 1135024762163740677) (lf 4093911061) (lf 4093911061)) (node (lf 4228341815) (lf 9298167932724164952142) (lf 4228341815) (lf 4228341815)) (node (lf 794719) (lf 6789122472035066576908) (lf 794719) (lf 794719)) (node (lf 3227941) (lf 7969714100451206758426) (lf 3227941) (lf 3227941))) (node (node (lf 15503532199) (lf 9297996777246626889772) (lf 15503532199) (lf 15503532199)) (node (lf 7047028807) (lf 1022413881831981068) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642343) (lf 8191029986742780477454) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424597) (lf 8191210140623480274976) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335435) (lf 3375461) (lf 7674674287159932289060) (lf 1335435)) (node (lf 11879653541) (lf 8855446056262632734764) (lf 11879653541) (lf 11879653541)) (node (lf 1695947) (lf 1022421578547707918) (lf 1695947) (lf 1695947)) (node (lf 1941675) (lf 7969714093854136991758) (lf 1941675) (lf 1941675))) (node (node (lf 1155085) (lf 5637570565) (lf 855787290273235004) (lf 1155085)) (node (lf 1369155862660448272) (lf 8855355989767643299894) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 101553901350691461164236816) (lf 1022413883442593828) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 679987) (lf 7231844334202947633172) (lf 679987) (lf 679987))) (node (node (lf 5838921751) (lf 1080976068271767557) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136309) (lf 9150666026733141884986) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798002144061472918) (lf 6936615359831718608908) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 909407) (lf 7010483406417541988374) (lf 909407) (lf 909407))) (node (node (lf 4228079631) (lf 1080989263955099748) (lf 4228079631) (lf 4228079631)) (node (lf 104466222547104) (lf 1117019159478976596) (lf 104466222547104) (lf 104466222547104)) (node (lf 6510223393) (lf 7969822179145682452492) (lf 6510223393) (lf 6510223393)) (node (lf 3522869) (lf 7969840201240773361690) (lf 3522869) (lf 3522869)))) (node (node (node (lf 122887) (lf 3391859) (lf 792724800862027814) (lf 122887)) (node (lf 26941055131685) (lf 918836583665713204) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980293) (lf 1022424877485293588) (lf 13758980293) (lf 13758980293)) (node (lf 8389501005) (lf 7010609502809062080526) (lf 8389501005) (lf 8389501005))) (node (node (lf 13892722831) (lf 918834384642424837) (lf 7969930293024530235454) (lf 13892722831)) (node (lf 3959857203) (lf 8855446061760190873654) (lf 3959857203) (lf 3959857203)) (node (lf 8265082710607389065360) (lf 1022435873809694758) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8121131093) (lf 6936768486617095995412) (lf 8121131093) (lf 8121131093))) (node (node (lf 3825410069) (lf 1080977169192976462) (lf 3825410069) (lf 3825410069)) (node (lf 11584834533905444192282) (lf 9298122895628379537484) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 136903762043081) (lf 7969660049559096819724) (lf 136903762043081) (lf 136903762043081)) (node (lf 3195139) (lf 7010591492808599076886) (lf 3195139) (lf 3195139))) (node (node (lf 15100813457) (lf 1135039056553410672) (lf 15100813457) (lf 15100813457)) (node (lf 97926681079912863791333380) (lf 9298276023513268551766) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892579) (lf 8191237151226128269324) (lf 1892579) (lf 1892579)) (node (lf 3522875) (lf 6789140497428692369440) (lf 3522875) (lf 3522875)))) (node (node (node (lf 598033) (lf 3359103) (lf 7969840213335401267248) (lf 598033)) (node (lf 130304812884133) (lf 123151745450036) (lf 130304812884133) (lf 130304812884133)) (node (lf 52232104501263) (lf 1022425977131155478) (lf 52232104501263) (lf 52232104501263)) (node (lf 925807) (lf 8191327224318187470862) (lf 925807) (lf 925807))) (node (node (lf 11879456911) (lf 918836587625283642) (lf 999917871512141912) (lf 11879456911)) (node (lf 93091568025196665124454420) (lf 8412634134196832010298) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48933972254741) (lf 124806918635576) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147447) (lf 7969840197942238478356) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 138546787287045) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 1035941170838667342) (lf 68723570860077) (lf 68723570860077)) (node (lf 14966939803) (lf 6493947545257412608012) (lf 14966939803) (lf 14966939803)) (node (lf 3211543) (lf 936831192845123606) (lf 3211543) (lf 3211543))) (node (node (lf 125905692565667) (lf 8264961094718503436332) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007486189767) (lf 9298276031209849946212) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273252903) (lf 8191020979543525720078) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490125) (lf 7969822190140798730272) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1384601) (lf 94566926155820) (lf 7010609525898806263864) (lf 1384601)) (node (lf 12819194023) (lf 1080989262411497524) (lf 12819194023) (lf 12819194023)) (node (lf 131405532684431) (lf 1022439171539320858) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507191877809) (lf 6493947549655459119124) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403111059) (lf 1116994971095728186) (lf 10403111059) (lf 10403111059)) (node (lf 101717107859607) (lf 1135009369000935482) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215052822) (lf 124807723941956) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8120901689) (lf 5903651740395191353366) (lf 8120901689) (lf 8120901689))) (node (node (lf 1279055281669750796) (lf 1035951066443415557) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 12819325111) (lf 9298239990318203011150) (lf 12819325111) (lf 12819325111)) (node (lf 778319) (lf 7969714092754625363980) (lf 778319) (lf 778319)) (node (lf 3309863) (lf 7010501423015074758682) (lf 3309863) (lf 3309863))) (node (node (lf 15503646887) (lf 9150503889449974857772) (lf 15503646887) (lf 15503646887)) (node (lf 5973352521) (lf 1022421578413490188) (lf 5973352521) (lf 5973352521)) (node (lf 62129454227497) (lf 6789095451536813932558) (lf 62129454227497) (lf 62129454227497)) (node (lf 3359063) (lf 882793494874718240) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p33665 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaec37291b510a21d1c1be87a110be0bdc392811f0cce46c22afc2350abe464c35991a8a327157c8d28a8b046a22e445b8729150e0e04156866d06a60a4431682c90596025c8c951bf823e0bda8b6c3d30bc1157e8d28a8b046a179445c88b70abe05940b1918f22da18b28d2c23507020db41a586a9237646928dec34b0d521c728ddc6470e39442632180a7221146e605383bb086d46de161837f06a546d6317871506d246ce39489d70c962a1a8d8ca590b0a29ba8d6c74f00cd1eb642487aca34f204c3d8c8170f61459e3a38782906b19b43444617906a185a2f2c3810bc91d16336828c8bcb22dc45c85e5234e1594545916706d6275c320834506860d540b28163231e057c28f85630ab2156c5328a53016a1b1405387151b6e216c3a2876d02fe063c0c98d571a4a46b403c80df01c2453c6cb8dc30d6e19f436a8a87235f1914336862ca35b22e406186730e522a1c25582ad0d15459e45b85e5234e058c0b2851f22ce42742b181171dda05dc0bd8ff71b6e06fc05851a7a34e08ec21285610d6a46a28d3c8b7117246648d391a987020d4a8d3c62b0472135a8ccc6b505920b2c8c9856090a71b1453247418e82214a8c4c235233145de11a862ca24f469c40145e5a3120db42f2510782ca109488391aa8bcb46242b38a5314ca179428f88b722461c7454086a50d521ae42dc863b077646ac8d4822f224e0d440e7855b0b9e18b440f874710be196c28f911f22ee28ea8d4ca5314ca2a041dd8a79036e22dc4eb80b5014e46a28d5c23b02ca0d428d4cd811b7e0f3c8d0c07d0102070238bc71d0d5243ba2f2ca7923121c5c2f250e187c643828cec6470cd61a0a8c4ca8b0e5629e28b3c37522cd44fe335913ea2ff047c7a95167846a0d2c161837d1475458607f81308bcb1cc438e8647150d152e29284fc8a8f151c040854a8a3f08d41c09167069615fc52c851f0cd64584543451f8a3e0e048b383530afe29642be8a6f06960d542b688b9116e15dc53c816502c6463c2b28a650c5a2a2c362862f0e2a21443a388290bca1204255917e8bcb0f441f18a850b761b8433185e503d646248ce828c8a3f15fc20f8a588a33147c3568518a2cf459c35a857d14de0b2c16182c90d5e15b445c88b7234215dc53c816500520f848a585210a7a04a28d3c84b10c91076210841d005146968c48a86a34716ec2f251a18ada15fc2be8a5921d229ba8cfcdb702f642728cec2ad150d466e1568684a3330e041a7519785661a128cac09b02c6464e2118028a3230dbc32a82648bc717c42f1518f8b82170c01447dd90761f728c6c6370922462e20980a70869462639487311516461e2b28a78a30b16f4369864d0bad460e11a8290a30316f4328913ea2db1ca48b6517f8e522a1a419c8330c2d45f61b89122a2f70f4c2f25179905620ec40251778c4a45d61bf834aa2e70b0419b5171829e04a28b7c4cb09f545b63368a86a2d7217c43087d6a2d319f433b907ca2cf15fc52c516589a214828b1cfcf1e6a06147c4516186da1ca4545515f81ba037c1d0515d8ce208028adc671225545664ea872913b1455e19280670f5e1d3e41c874ea2ab0e9c1f35153807208640e281e4815f00d412d80aea2a303f407d86b6a29f04a437b812a8123024411b862c823300dc08c50e18dea43828a6c40708da13028a5c6af0d6a145a8a4c03702a602128a3c1c503c145160e281e2875b01341d6841507c9450e7f883f71ff1450610d821904c93fee7fd900507e23ffa7fdc3f707fa3fea23bc477075a0f9289fc22f0c59044e07c8153022544f689780b1227708ac32b9139883218b289bc40708d61312805c6790cfa402a89ac0f9022544ce89780b10cae0992898c34102cd44be01a80ae8eeb213c3ba512b843244aa896c38f07320e5482b512b80960714100512980960874100801301091f2e42687caa24f08bc135826506a2023407280b0a24b07541b18742a2471934369871ca2430cbc1988084a23f1b941be8724a23b447438a88510e8e1ed441e83370c261a8288ec6070c161a8419b911b9082212c3dc511981ee045a88bc37b21fe43c4392474387761b2405385b90b9e20843a187858f0a1f6c8798615086d445603c8548906f1f7c30b8745106d444e0538dc2a22319cc245510f8dde14fc28b510d89a243a42b0910b88460f9a261c8610f6912f625e807d0985442624784130869441e35a856089af135c2b0510587c200a2881d0971b4610b484c5101845e0dac1a750f38c8643ca876c5b90d9618f487650fb821e1392875c5bd0ba92f8637b86b693571cbc5f090eb0e562f8c367871d0c3e193432a90fb0e8e1ed451590ff13562c6287fc37b02c22f561ae8229067526ae4d58381069526ae5ce8a2b17aa26ac16482cb1506079c08b90fd86c607540878eaca1f71b3c38e864d17aa16e432a8a2b0ca62d44317881f173a0eec54181d50d92173a87cc40d0e0d43de268858721eb107c2b050eba1d60dec87a50eba1d643d658c872b06da2f8a878c8630f6f21543db50eb86aa43ac3da87470ece2a0c0b081b721e143ce053824ea1e305f40878b9ca1d7058487550ef846a0d2a876c1d50b9d43ae1aa8339057e2a0a874c41f09a21582419c8551065439e1d384050da20f2a872c86110bd438e3a2886889af135c26c8028a1c316fc33881ff0bdd) (ReplayFast.packedGroup 6 0x120a898c3a707d11cf639e873ea21b1c741b68371152a445c4f14d638d96485a1f9c04507e5218625c91de90ab48848d8484f8072451a426c0352279212e01a91328bab16f42ea48498dce45b2423c04d22191d0e3218742908b1ab490c484382ee358a41dc5bb23d120e6325921a9063192c9094829858647d2410c6ef2455207604691308b9316e42e445e18b7617820ecc03103b1076e01881da83af00c40eb43bf80660efa1dec03307790f0601983c0815300b4054412180820482088c02f022102f601f80bc83df010c0f741f1808607c20f6c04303d90f0e01983c283bb00c40ee41f3808607ca1ebc04507ad0f6602283d887ab01141ea43db808a0f6a3ecc8550fb11fd642a87f48ea321843a847ff90c220a23f7c8610ffd1e4e41c87928fa320e43f747cf90721f423e1c8490f9d1ea63e187a88f3f1f0c3cf478b8f861e2a3b7c7c30edd201e40e88068ff720743fd47df903a1f7a3b8c81d0ee11db640e876c8c2f20ec30b479990961e623fbc84b0fed1f2642588208f831f043e4482f8f8220c240ac7c110291fc63e087f08fab1f043ea4817902e20ba3cac8170f291dfe40b877e8ef3205c3bc400d909e00323e3c84f0f8d1cf6426873c8ef721343bd46a1908e1a8241ec8450d411d4e42186a08ea320f435040678ea6019a3a5c75100cd1d263a580668e7f1d24033400d8e7e0032924c86b0e49178e32e85bb0bc5172e2dc85ca8b9b16e42e645cf8b72173a892c6432249442e026910aa47f011c91f522f8b8248ba8b8c04922e1157e023855ea3e716fc8f95229894648a290ec649243946d611591b4a29f01248a7515d80964572057c0e5015d45560269154a32308bc8c851618092458223bc04d08ed451610c9144822700dc0895135806e44d2100c04b04010fa602683e887db01341f643e7809a0f9a1f2c04d07c90fae02683ea83c700e40f140b5806a02d2058c035016107362e181cc876317041d84117806e045a2f7c5bf0bdd446601b911882570124095412d809204b2098c049026104be024812e8187011c06140b3806a02ca05bc035016d045601b81148253012409445d78b7a175a2ecc5bd0bb117b62df85ec8bd716fc2f545e98b7e17a20f0c03903c107a601c81e883cb00e40f241e78072079a1e4c03b07910f1e01d83c6879b00ec1e643cb80760f2a1e7c03b079d176e2de85daa487011c92152478c8a47b2900c64b2401439e01d90e6a48b15342db473d8e7a00321f9c3f30fd942ae04b862c875f0fa42e083af0d6d351e6a38e6502de3bfa269c4d309aa00a27f4d0ab1fce16647f450ab8b3e167485550e38c52189c04e918e8fd340ec82982e91e65118e33384630e4a438c3f4524381c211a491f52418d4a1aac383523f812e030a91ec235070a0a4291dc57f0afa2dc291cc6d10e0d48de31e81d5049148d6377866b22f716fc8bd47118e22013428c52338826123c23145d58da243e42ea52318dde146c353870a8e231bbc28c851b075e0f9a387c70f0d461c42917c409081a0ec28f3c54323cd48b60a7814d0e1548ae2a0851ca45319ac20a8486a44f3f1475282d51fc148962ab85b6a4473934860845b21754886024804b0631487e6fd8d1b02de373a790ce1b1e4206647b8521d8cd6128c344485f90c2217c88f521b856609b28b3c13f22ad1ed68b387b4a4331a9c281870aa42f1e5c16c831b0e11485636186390e29483e2df920ea4270acc11782668f0f20ec3c3521182de31aa7b3cf691d2e05bc6ba4e958cd612ac2444d739ece35cc0b78e94a41f1bb48f94f819f023adc0b48fc6a41b19ac2558688a41719a43424eef9dde427a3f3c83b0fcd3bbe2e390969b733bbc6dc81751ff1482601b803500763b947f781751b5d35e66b18d7902de3db26b1c16902ea358a903cc3d17fe05d4646520582de0b7a901c5b50381208e411883b0f35480601a8039054e08ac13351ff8c4a1a228fece1505aa373a88dd11b0d4147ee1028cc0a3f309cc13c8352a3ef19ac2558682a3eb0cb41bf8310a3e719a42f551f18dde14ec383519b8cda466a8f7c32d0de21c228f6c5bd0da217528f5c83b104547a633185e08e9b21243a680668fdb12743f68066a3a720844258856a3a3474c8e8870a8ebb21343ae51e78a8a02128e8c15723a120fe42a883f0d41479627a89328867104c21951e386b627b28f0c29f064a1eb43c851df8a8a477625d8084a3b7011c025828ea3b3454c14651d785ea21943d2c84b0f4947563658841909621043504757909a1d5a3aac84f0ea9474e0ac91d181d202128e7c0eb010947360d883a2a3971fcc27251c98a6e1d3e033874f10211fb63f6874ca38f127c407c80f0fdb21243f6477790921dda8e2c0e10109470e0ad8084a3830ab41d042b985720adc04251bf84520d7c19d51b5854e46ce3368290a3630c6418880ff029a04aa8d2c6eb237d200e4258802a30f461c28f8a48a327155c1a95187a3262a2c3238a870e62461a3dfc7c30f7d464e8c991b2905720ec4155193a3262184428835f0c5e1ca4543864515021b0c38a51938f6a43fa8b9c37922e545ee1f185e88fc3130c42847a1a31e18b23a3c8610fc117962dd917a8abf037c061451f8a3e155c2f2451fa34a2a2c2af8729150e191454086c30c3208d41c082ad051a07ac3958a790bca147c8db83531476)) (q (ReplayFast.packedGroup 6 0x7240f044778e562afc2c08ab508ee1ae43688aaf14722b1c265863924d3158c54f83bb24a3043c1b384e90e2a1fec42d44778e562afc08e86ed0e22160455a86e30e262a94333856d0b7e4944392837506f62a5411a867108ee158c2ab85552202196431644778ce21bb438485e90bd60cbc1f2847703fa0e9c8c081e10bb149462c08ab5155e132c362811d0dda1b8c2b685bf10ca200c2f68ac70b72210415d91938aa61ada167c6c509ca1c541678a388bdb1bb438387090a460cbc27d83d10bd217b430c915d038a175a874d26921d144f61d383e4a1d31cd45684f4d830a13f2388c5430e0d12c6080855c823b04747a6919309621c4489e83dd8102134487483dd0a72145c28c910f81fe453a388c711232612c4557811d094e3d3404085430b6e15949368ad2900b107c277c673090112c6552857f23264944552910f156a0474040812f2326485c8c9811d0a862b341e986e70cca3d342dd9273091a101c2588f5b21aa1c3c54f84ef082628e423086c724e21f944028a95108242ec11a82bb031e0d2c1ca9002a4e7150c04085b7155e49b63878395147204641b3810f1dc1443e8c992512326047429c84d11e9a1bbc936910f155e187420c8407080a2a7c2db870f0baa15945638ad314720eec1ca8367214549be1b38714a4db0204377853f09a2146c8b685608f830ef43e08066a4d31b3c9344f4d9e9a4436568872f0e4e485c55f4f4d9e9a160c88643c58c9e0f14875510d959a1b84331856d221a2afa7a6c11d24da485c566926f156a047433186e124da150c2b685bb155e132c362870f147249c454a92750e0e1abc93983871e9949d656685bb0ada198c370926f156a132c362811d24da28e49388a950d521b44563927306d6278c8928563153d49ce56685bb0ada198c3709271152a2014877527186f60afc392883f10c549be08e858124db2afc2c4872b0a7e1bbc56986cf0e0d496e326925aa4d31cac569411d823a1c469289192823b0474388913ca11f03fc2aec14d025104768c9811d211e2b343888ab524d2485c46a88d10662448485c8a39095a157436385b710ca148c3fb8aaf24d7132c87d5269959a1c4455a811d211e2a941f583d3066228e45578119021e3bd2388d193023a423c46a88d10a761c448a3d121217212b42db47118dde1c440a68129228e00941f35193a4ca2afc2bb8acd0cc61b84886c72b15a61b3c51c910d0ace193432a9183953e2b1c4f19125155d42e60df9120a0671dfc0f6411da066047492848d385220a4c1198200823b40cc2c1811c8abb198c37388d511a21c941ba837b152a19cc92980bf23050476819908f0b020cc40978aa507d6485c5668581156a0f4c2ae88d111aa0cc49298a390d8e2b341e9866322420314373856d0b76233c4698aaf0996201485c87070d52047285cc8cf11a61abc08ec11d06f62a547a6c235232504767a690bd20ca42e408e8215053e100c90dc7950e9520161ba83810e4a2a5490d88648abb28e436388d111aa198c19886e70ada16ec29187030e0a2abc265925309f620144008803105620fc43291a305760afc39281eb152a0dd411a828d06a618842ae86b6a443054c08a5033a11e40cc1989264a06b0afc19c5033957e49748198abf0ada423c5668587156a1b9c3958ad30d9e15243318567065e443451c864d0caa2b1c4f181e903aa2a7c55783cf0a4a488481a526783aa358a819cabf20664972932d25d157d40ce5668abf211e1cac56986cf154a199455f856d155e159c25e8a9f0dc2123c910832f221a28e43268655158e0f3c4f181e903aa40ca931d151022949863a58795053d44f62be8ab4a1bf18ec89e50958dfe1bec84a5093a1be424a8e8c0f9022d423e8e8908f24a1497e3208714a11f474484785450e1d474655f91d124bb1cbc568522187660eec563864d21d547465669221156a1b9c55f85770e562b4c367866323a2159c3928a9f221a219432687f7158e1c3c2918aaf09960eec36484e0a4b71b4c8755221a4422afa92cc5410e1d4956049855ea497024c061508fa496423c928cad10e4e485a848c0ff02cd423e847924b212215f492a8ab4a42f15945695091a496423c92a8ab5025e2b3437086630df223544689253212219cc20f8aaf0996495c392925107a2485c240525791a223549298375074216c43875091956a2b3455283eb07a641dc8488f5b0426047419287af0f260a7c06280bb01a2395c6e0808b01854956377853b2462451c09480ff108d493625084150901423e9258acd0b762354468856d249a2b4436d872715a616042c18ab5154a0fac33183d324a6495439288671056212437d86fd0a9a423a92ac37506f60e6c1b68a94a49b492c2c18acd249a2ad492588d511a22a9433283d324a61b9c2b68aaf0996494439283750b4e0e82928c6e724a22192929c2ab05520212928c80309f6493e291870ea49b160492551d18d9e2354468837506f62a5411a836d07360e741a582a90d5e4742925cabf24421cbc568922b8a921c3a910c72f0e562b4456986ef23d1486e15f8840a433194c38e50df8dfa437a90bc5af0e1d484e1099156a3eb087c0f451e98d9e1c228efc2b1055e02128d8c4d10ac21adc290810522e145b607f812885431d2c3ca82a0a28f146428b84d5025144f61dd85c8a26703a40e044838c46) (q (ReplayFast.packedGroup 6 0x11141e35325811a02c2991d151022d4c8617481c303e14c7e1d383c6a63b069c70c531b810e02f298cc08b01b6030a98bc6b30d560c5298ac08f2627039c0585311843e0792987c6f106214c361ff859b01ae1fb2985c4d10a354c261ff8d0ca60f340c65f85df1a214c1617e812e8c07205c301530389a6146a928c6c724a144c62029130a603070c0eb52ff84b2078a232c55725f611925f0c2c317c14bf60aa8118a5f70db48c452f582b2152494ac07d0381152e1b692c9045e1aa41a844658aae152c2d185630b06160494a8ba516ae2dfc5de84cb0826199c371918906aa0dac5448a2f021e1b3405392f5030606040c481870e4a219c43287e70fee119427283d107a6149c5f1927317cd4bd636684cb0ed21d9c3fb90e509ca4a44293811d25762f9a94ad18906aa0dac94a92850e2a21448728381046a4bcc1a9811d05761b94948911f16da2d8430684cb0ea14ba60c48180a5cb029c0c1528785960d422a5d2e525d22f445de86e315124a1c08e811f0a954a1e37182c306fe4a1c19686f10626046c2a552e9a5ca16242ab872b175646241b58a77143e4a0c42b88510f4a43941c082350ce60d4c8db82bb0d5e04741be911f234a198c0f58bc9052a11f42f752e58aae161c97d836b25d206dc97252e997a229dc50f928310a2439497492f4a5cb0dac1aa872b16fe2e945448a2f021e1b341c0823506a646dc15d82cb023a045c1be929125ca3a74432876d072e1e640c18ec104860b7a97dc557231149ae292926aa5f3038c05b52f7829604ba97ac11d25e708d48db52f18cde18b2977c0db016d4bb60cc8e18a5d71e6416d529d821e0b6a2a5cba50a4a132c2a586cd021e4a72974d29116e54b9e161837f06994b9643492e525222dfa972c86910b646241aa92950e2a181488f52e386d2497a947c4cb251d497e362925ea5c318ec95452df846a0d4a96eca771786075450f52db8a5214945d152d981fe04aa96bc2bd05e94b56576848f15c54b4e0e782e0a5a3195438e52cf85861ada966c1cf0766176a965c0a7021e0602964c655258f0dc438e52c38d9a4b0c5315175858645d28bdc66f0de645ea877c2c306fe43ba962c1d50d96172a961c6c914fd4b063958b8ea57f49fc9438bd08d331a6439252bd8e562c3295dc32d0e1d11de1b58476a5731b442ed52b7865a1b3c38546db8db6210295ac60b06794ace3058714a56308ac13452af84560a42956c22b0c594aae0ea82d8a50b18fc94252a98776173a953c3430d6d4a9620e862ca5471e443d683268feb1fd443152a18e5629da94fc6f30d6d4a0e363864125054a76272929b8fea200294cc63f16894a5e0458028a503198c9408865223d17b636885eca52b1b1c3628a62a5270e04152839ea4df1b1c93752918cce447a947c11f251b149c27e5269858249a2945c52709c11ba637486eb176d4a260a48128a50f1cbc5f352858c8227f2941c3650e294a062dd86e9108149fe393872b179d49f611d834ea4f706140c48f50a4f31aec3628ba2a4ef1d4442851cd852e0c6c8e6454b8996152a934c2bd148d495e3158268a42f0b0419c5147829e04ba874d0e915120d6459050e986ce0d8452346a18f3e1a8285cc07b00fe07023d0c7a106ce0d8c51747a195120da44ea434982ca058c1a487a0992f01e42634c6582c20ce2552cf61031a397a46ac25f0c5923460a581288e8f19442ed44b18ce618b223bc22f06950b3e047912e823b047416784770afe15f4552910d156911de3a3921708ee1d1c167872715a212c43688ac7155e158c54f83bb0c7228e435c88d1156a132c92848d18da22b1c55786a70ac62a7c1dd8a390d46146c28b90e72232043c77844b18da22b1c31c8a39155e1ae43a3853b156a132c93442cf823a11dc167857f0afa2a948748ab4859f1d1c90b8747023a11dc46a88d10e4e2b44376871124ae451c08e88d111aa11dc3a386ed155e16fc2588ab50a46151409790b90ac62a7c31f84cb0d8a1b8c93c886524e60f44167860d18ca325c0c78724a1731bb438890b90e11495e568811d0dda1c1c55786c5023a11dc55286670b7e1d1c56886ed09622ad4371871111aa2344291854524ee2a7c31f927910ae219438a872506aa0dd4929925721720e7a93cc4cb0fee200c27085ed07762b1a93bc5630e8d49ce37692748963134429d86b70a3612c43855147a28e1c2a167c6c509f620043fa8741059d497642d91b18eda05fa886c66f0d4645ea874c6f322191d1e55f8577023a11dc2df872b0e5e2b4c56886ed0d9e1d1c3378567153e2abc8868ab50dc6149493b90e8a21b107c2df84d107c646c428b4747957e1cac569872f15a22a943338567153e1b3c37685770b7e2abc3a390e9958e193493990eb0baa1adc1d583c688ef11dc88690e90b062afa8c9c38121dd43a68748ad30d9e4972893d12709f9443623b8583157e047423b910d15a619bc2b68aaf0e5e2b443768567153e161c55a86e30a4a464c563927787761b2426584e10fe61fbc27d83d10bd1464e37685bf24e6464a886c58322190b3e167883ea21b1cac55f4477a21a11dc569856508ee2b4c3678567153e04743768aa50cce15b42df8abf0b12134435b9273158e2abc3a3c63b091e104c1dd842f0fae1d1c23083d124eb19c42f452738d9e1bb4326912323d2175c1b8832f24db) (ReplayFast.packedGroup 6 0x137c19986f901fe3e1c0328061003a0e94a3a8533101a1f1c0b783bd1b1e51ee213947981c602c2a3bc21720c551d6276812ea8e705a47e6547181ee3afca37c0ff02d23e1aa36c3330e0651ae3829358a8d3038c8975467818638b2a32c19f1c59518e213842d0162363aa30c2012075517e0c681871e6603fc7c3545d89be0f1c82c545b874e10141e354598c8a1a12a2bd35902550c2e182830b0d6d515620483e4a8a733140c69451a6ae38b2a27c08b01b602c2223c4470161513607b812aa8970234425444d808a1132a24c011002e0212a23c00f002a0212a22c07900fa1542a21c6ef0dda0fa2a20c045074a1f02a1fc66f0bd5469e207814f0a0e152229bc537234e0c9a427c219109d50f61d285df07ad0ad632582b4a877053c96c543981b644baa1bc03501c60212234c46908ea18b28fbc3f1074a0f541de87c70f990eae1d583cc88f319148fb427d88f211fc316427384e609f4316533f87de01f43e2933f084e02c2a1ac5a7038150ce3bf81f0a8631434081812aa85f03fc8b8542d82aa0452a15c47d07c9445603e9114a85308140e181daa84f11f492554258f9e46b400183d4a84700cc1fd91ac9087210c695816d1a6d508636981e4a58f195435292c6a83f099413580e50161507627a8c68a807505c0b69402a83734442c88d12a833024c8c7541798fa166c63d541599d605b464053ff8c524ffaa09c277261d30e661c8ca119a60b5c61b5411819230929ffc26b280e09a25cfcc2f028232525cac5f717292d462df8b51173e0eec5aa8b538be22d4a5a8c5fd0be62d441dd8b9c94fb16f42df8a7d150217dc53f53fba7f633fc1fc8d0ca3f74ffc8fd8cb0a6030b5c980540f828a04f4624540d85fe0802a05ccd302f22fe2a04c039006a09aaa03c5bd0b864c42a02c1550aa14f6606c80cb18492a169ec8a84946b0ba451a4c39a80a30e41688c30a80b0b4c16a8ca2a80733942cd8ce6a803112c05853ff8422082c64e53fd806600c465353fb88020ff467c4c7598ea05dc0b68c2c98eb30e40b48c74a7f3033c06b8c04a7ef11441e653f3805e00cc61f53cda79a2ff40ba8c38a79b05dc9f941b983724f329fad3d704c94fce0bc8beaa7e34fc4668820719814fc610a820b19654f0620493c0a7df4fbc64a8c990b1a324a9f7d3ef1a12164468553ef8b36165468753ed9892166c62253eb82b610242a853e9991e05a463b53e7992605a463d53e58c2e1eec19e53e389be313261ecc3d09be33b29f0c15102314f7e19c93dd82fa4f6e3b687bc973f16f42df8ba317332e642f88b9ea7b317c454353d78b7a170c9d64bc1a7ae2f042fe8bc8a7af17cc2fb8bc2a7ab130c3cb53d399b633642168bf8a7a3007405853cf8b8e323a9e6c0d505414f2e022804118bd2e162de85bf170a17cc5c153c98d561ac42df85c10a3a146c23583e6a7874f0c37d86fd19b94f0e66f86ff1a214efe9df93c2a78f11cc98c42b5856a1a229e2c5bd0b820f2a9e1cc930b3232529e0c5bf0b8214141f453bf8b3a167c68453bd888a102c1e453bb85d2314a9d4c03727514ee66588c4f05aa337a9dbc15302314ed643187b706714ece65085c719b1285e0738a16a437486c14d53b19a1a19f466853af81ce12fa5b3c57f16cd4eb611081e4a757341468784f518cd4ea607c808d231d1d3e3a7852ea74f0c948d38532a74b186430f8290a747454c42793a18ca243aa096c14f0a1204b29cfc3a70795145620f84868a1f143c28a86b6a73b08741004307a29e0c1c094539b81ca44ba9ccc2c904720d2a9cbcf7d1b0a05bc75653958cae09aa93ec16524f94e4e0aa9134a72336ac815824320c14e3e7108f29034a3fda8ccc6b523314e3631582390476135a9c5c5b70d160e6438753858a764e2c25d9384a717188c30e8682a71308840f453878de20c4a346c2b90d171a3430c868aa70b12e49c1d1210e1d21262dd8848a7031b3c8dd537f829604aa9bec11f1e514dee0a6812ea33315842129198a6f3134428b537787c61bcc28b53758de24b3a9b9c65104d14dc6046834ea6df0db48ba536d8eaa1e3a9b5c2c306954da629d870aa56f1bc495b53678b9210bc3ef8824a1f343e41e75365a4421c2a9b1c31b0a461c2a9b0c229066d4d7e2f885c8a6bb046c18949ab93562f229adc4bd098e0384245520381d6480a998d331078d048e011801d02464c0a978d1512695075e16a81d6875b0fa41f283ad25e14d6608181010d6d4d5e04580db225e02c498c933b882a19cc99d53558ce20a329a9c023029607ec094532b829e4caa9a8c6190c4611529a7c453088618b29a6c2c904720d429a5c151022907be2ef81eea693053410e82ff06651e062ef81ef07b61f543c053478ef607b29a2c02d01a61cfa9a1c5af0d114d063ea8764a67f137c1d283bc89130b5426f8a608907120c244533d808a01047ad5327a64e1dca50bc44b098d281650b852b0a52281250bca0d0a4a285a99dc65725594ce62f883be889b0fdc3a6443d8dea19c40ff85ea862f10f4226862c861f0c5c357830ea66f050407984f502414cd602d805d0e020c8a999c2c706654c9e3bd81eea2870fbc7fc914308020ff47f98fef074e4c9a998c54909420f92997c1050d6d4cb60e481e4a63b4c7478f532b8a1204aa994c4ed0a910c0e18182f90d6d0c1e18386b6a64f)))) (q (q (ReplayFast.packedGroup 6 0x404c2e383c10f8e2034a424411a0c6116482f840307ae3afc030802508224174a36840b02ae414c38085b3088a517426383c90a6619d42e2860310251046831845920be0f5c75f801d082210fc3e7d47d1b1d10fe831845920be055c82987010102010420183d71d7e00bc03080f10046009466280d3268a46b43ae8811024214cc171945305ce51748ae9057087e113c13f862c88230104201802f00c20074a3e8d8f01a646b440881c10b161bec29a426da0c6417c201801d02ea1f3c1368d8f082201f4a3e474f9e6600743a7807d080e101482e905928c64cd422c905f1d7e137c020906308060f5c017806100460f0e3a487c7078617142e381e520254cd666287c581a651da3a7cf330082418c22c905f08060f5c75f802f00c2007400b801100465004276826d1f9a1f1483093030de61bdc10094870ec61d843b287b1235a2054062808502ae514c82993350e02043c299426d805e018400e802502d205d43e78f871b1e417413693eb0b361d3a3e2cf331d7e33142ab8f8702de06643e254019e660094a00948720c250ac71681990aae3e1aa43c45920be0f5c0788017002213cc0c881a7035204847e68e2d20ae037414294530109500601283e50082418c22c905f08060f5c75f802f00c2007400b80110ec21d948d68815018a0214a41906109e6521c82e846f1c5a031ca008d8ea90f100c06b858d1f9a14d40ab870120a5520e1f2846b285651c682e80cd1c594a5633a84bc8f9f05d46c785f981ce50022e9c01d0322517c8308e2d0a0b11cc07080c288b33afc22c8fcd0f9e174c75f445987ae418c0308017002205642fc905d080251c479980410a0a416c22c90610b564a54a1b80851b1e031406e93451c5a1d5ca3ac45b26354a560ac929488b3141482d94711e66010483185f920ba10040ac83d71d7e00bc0308cc509f21164a3a840d20b20e941ea87cb28f71cfc9a29477819a1f12a3ac0170022021406e81a71c591416a388f3302b2005c0088409010a03747168505034e4182282c40902b214142d58548a8e33afca37c0ff1f0e1faca32c15901c650362d881c087af3afc09a8f3301fe3e1c1eb87eb82de363a2fcc40f0bf1142e66284090a12126ca35854c89371c0c28543d79d7e04d4799813f20a6050482f813d1f9a016c031813320c6007400b802301c650dc204840d081e416c82c905d268251ec1eb87cb0fd619dc24d43d7874a50f41eb903b0bba5032a29c14b02ae1fa2a28c46f0185142e285854ca88316c40ac85509097039c225931510954fae26f945d08a24162136c0c501ae4c94225905c84c7098c30f826ca69f005c07f8f8702d205bc7e68d8f029650da9a0c45708b6519a999c02f00c2007466280ff1f0e05bc6c79357016238b421380cd28811f3ea378f328f8b51446c745fb9c5a522c83045f982b203aca2445e781a6417205dc4f5026a01040178061003a008c1d284df03ca17141e087c50f8e1f2c3a483d5018a115c05d9466888304849a083d880c30184a3b9052877b0664716433182b250da180c253269e02c2032c01d225d018603280610406008c0128cc50602418c108820b202640ec0f081e5274208048ae865124e608ac19982690c5a020422083c68603019403080230d46080c831820b207608048ae85e880cb080c011806520c6084480983010da20792180c2030046418c1089013060207840f293a10ca208ac202945b04d202b4a2443018662019603285f91d7e018410183011f9a055c896933328ca0ef479982030046331410085e728e917e6030820302a60cca180c3bd0ba63cca032c30100c20ef410186a70d520ccc040807902a6055c0848fcd0bf20ef47998065004a50aca2f8e2c8bf31a9c35183bd0a36517ca138e2c8ba705d4a298d8e86030ef47998203002e00440ad840927d602142a681bf0a0a3f34032c19120c1018603090130422418a030c06106025192030c2c705c60ef47998061040603c40118cc520c6082c81d82fb20ae51c435b81e50da21744a1085c50ba64164a4184ed02421d843e7948700ca06a4830406589da418c032850520b60e941ec85fb0bf20e7c2d5919b24fe2f9aa43d48720bd521637d8532a907331416394710d6e008c10181e50ba641642e286d120c6082c81d82fb20ae0b8c1de8f3300ca0184078801d2906417ca42905b29120484279818f034a41847e68e2d01ba522e23e80c2a913008c10181e50ba641642e29421290f1d9440a875f0f8e0ef4799806500c24edc75f810909be0f0c213856b0aae162c83084f30a5d52161d284f502421d7c3e383c109be4edc75f54838a8e16c41cf5471a0c6082c81d82fb20ae0ef4a388f32a74307849d081e4a90319dc24f547f82de363c071947d88a202c2a3ac6b728e3041c0cd8f86877b0ef4a3b905305fe519681d820b20c50ef607b8ebf01fe3e1c101947720a6053419983bd20b251cc896947101ba5192a38c203004651242029063041640ec9398200a8db005c008840b239d0ef6662820328ee414c0a6946d20be0ccc37c80f71d7e019403084df077a51d429943bd877a416ca3b9053029a080ca388fcd01ee3afc662946d20be03fc7c3806500ba007400b88110fa205bc6c780e3286e02c4203842720c6417433b8599093d0ef6a3b9053029a080ca388fcd01ee3afc662946d20be) (ReplayFast.packedGroup 6 0xfdc831400d83ba02ec79980f71d7e03fc7c3800300f60074006903b043205a40b78fcd1b1e51fc425905920ba4ccc26f946f20bd003600683c39c5a0c0605d8f3301ee3afc07f8f87198a05bc9ab8d8e811302ec79980f71d7e03fc7c3816f0602363a006c00300f60074006934108be4174830860328be3f32006c0bb1e6601140ee80f71d7e00bc030800d00160f543e5873f019203347e6905d000601fc03d83d6801b1d3c05d8f3301fe3e1c044804503ba03dc75f802f000601ec03080f1003a1f343e5800d0e7e0e9406680c720b241742238d8e83bb02ec79980f71d7e03fc7c3800300fe01ec0418061003a33140318141027e417c829821d0a16126c110903b20b64d64809906303861c142a684ed0a0e41840ee826d834238b20eec0c308ae1e0205dc00300fe020c66280bb09da077409a813902763afc829905f078615320eec0bb09da000c03f8083004a09b482f854d0ba60774a21905b09f241841d185ab2171077605d84ed0006020c01290630ec614dc10c90130f8a02ec276826d20be174c831876300060094041853704321fa402f87b31f0e404c1f485dd20a601fc2a686f900f6018400e8cc50c0220b43ba876122a23afc16a81dd02de08f48978d8e8f67404c0018083004a0fa42ee905300fe153437c8061198a03e40838ebf21ce0b5482c85c70c0220bc3d983268fd300940018083017613b43b1906304da417c03f87e908020ff482e933120b11fa60018025010602ec27687630a6e0864809803107d21774831807f04da417c2a686f9008201843a588170c021f162e285c7079641623b1c5d3017613b4136905f20b613e43b190608ec3000c03f811b0ec11d8e001808300fe15242d583a28ec31a9c35481190211174e05d84ed0006020c03f826d20be153403d80170022448229bc3e5287e0fa2083c107265d09b605d84ed0006020c01284f509e6416c830942b1c5a000c03f807b28be50d47e640bb8ba63f3405d826d20a50f6e0638d8e81771d8482f813b0176174c7e6811b00060184078831b0f8a04841ed87e921723e1c10c858b01f2404c8318ebf08061c043b182d50a6d1f163e28765102a1d8482f813b0176174c7e690610dfe163c298876327c23afa3e2c0bb0ba63f34301c00300fe01ec30143db833206741ed8e2d08e641823b1c0030106009426f945d088a41623b0c5d31f9a02ec2da90b9000509b68968003043a40ec110901303860184178826d20661d8a136c0f1024204d40cd8ebf01f23e1a05dc5d31f9a417405d813502723afc82980f91f0e066c89640bb81763afc07c8f8704da0f6e001807b003a0664a33426da66a02ec75f83bd08ae03e47c385d31f9a010408d800300f60184078801d033209b40cd8e2d20b6415ca1282850ec20f6c09044118016076205dc0bb0ba63f34001807f00f600740618410817700bc020806101764cd41de91ac8603000c03d801d198a0c0489740bb998a1d843e280f1024200bc2e98fcd0082000c03f807b00c20ef439f87cb0176104671681a7286a418205dc4570ba63f3408d80030176416c23e90610352415c14283dba25a1fa205dc3db0bba104405d903a88230b8c03f807b010644a414284108ba70104001807b00c2007409b81851f0e03e475f802f0ba6417406b83bd0e7e1f2c0c8818f28be418482b8e2d050a030ca13903b08ae416c3a7c0bb07b517ee18b80b08177177c8314003817603e407b8f871e66000c0c28fcc8a67102404243bd8802418a001c0bb02a2000ca2480f91f0e03dc79980dd07790f0e381870522a1000e001905f00fa02ec0a880f71e6603e47c381c10b560674830400380fa02ec07b8f3301f23e1c00e800320b609b60ce81990bf5000e05d80f71e6604ec1f7807d0a66417407c8f8701e2007401184f520c60f0c001874f0f961d74090819905c638b413680c308ae0f6a3a7c0f71e6604ec1f7874e878702ec299905d101a416483180f71e6613d409d83ef00fa0104030801d07864d143e7480d81ee3ccc27a83ef00fa00741d2880d0f964d041ea480d806603dc799813b0e9f01040308cc528f514ce05d815108b303ac1ebc5b303810f0e05d80f71e6603c401187cb0eba0f6409082e304d902ee00e8ebf017603fc7c3874f08b2417c1e184df28fe41621e1c74f0a6602ec07f8f8720c6116482f840307ae3afc0178061003a008c662934f02de01f46c7947926ae51f42138e2d20b200fc1e1474f817603fc2f3cf8728e63afa299c0bb08b2417c75f80250a66137c82c85e71f9a035c067905d1b1e102c9f545e7818a00740a5946d28fa179a299c0bb1d7e4d3c66285330f8a4172299c0810a66416c05d80ff1f0e418c22c905f08060f5c75f8061003a008c2059059074a05bc6c7933f0f961d3c1ec85df04da40ec17182ff20a61c049d3474f9d7e116482f80bb01fe3e1c299905b02de363c06284f120c24f1c71680c91f9a180e2d681c08bcf179c6c74533817603fc7c38ebf198a05bc9a78d8f26ae101ca38444d880e11bc1f2443f8a22520c203905d01a603346c78e2d08fa4c62208d05705ce414a136c5dd0bbe518205dcf330082418c22c905f07ae3afc01780610e9e416c27a826d1f9a02ec82c8411018a038c06e80eb089a363c716905d0eb251d205dc45920be13d4831840307ae3afc26f83a50176)) (q (ReplayFast.packedGroup 6 0x3562956c655258e4ab241bc837085d533601d80390bb51b7626586dca99751340fd9194838b071413346db8b761b6aa64c0910169531e31386b6a9770b0436294ba8d3b184c34e8336a977132ca5d54c58a76530e377930aa74f007c16293a703f6071c311841f289953062e383be99e319cc2434c3d987a33c2a5fc3fb00c117a637685e8a97b1aa4357870ca9771bac88e54b98c56099aa5bc1cf03994f4603c93d0a96b124421754b3820e059a250c4190941138627094b18ff620f2a57c4d10d6d52b62c09378a9570b1c01454a982be0cf2945c4cb2515529e339841f0c591286250858309dd529675f946b1a6d528e1d984e8a8a708aca2e945322b60992a50c5271779103620683c6a93f403c71181a71e55527601c803504c5526e010802502cd4a360ca8e2e8dbb1b7494651398c9244e2a4cc76d0301093605386430499525e2098436a92b3b047c4816f1b21524e7eb8f69033a3c62a48c6430c2d523e6e781a71cc9523679381a71c3d522e70b8f1d034e3faa044c0ff01111ecea4587b31e95522e0c8818d1c8938f671e8fe11e36069c70a4e3d9c7a3d0c0ca8de8a913399475281a71b9d521e0b88f6aa90b061479f5483832a379aa3fc235069d51ee9c6919906a151de5f3947597ba17cc5f154738bfa2f92a38c6ef0a3551be0bb81791a8551b604880b0a83f507c046826aa8d7039405b43a987520f32a33c6ed0bd5510e8759443078d518e03387f10931175e36892730bae176420283a70c9e0f1a819c28d20660a2aa30c14f0255517e0ff935483fb19c40fe85eaa8bb09a4a27828aa8a709a4a2792aea89b0a342af8294a297452c8b8d1710a41510e04181e10bad50fe31b824ca87b4e348cc835298e72fec6399439811a02d2a12c2b32803192c34453ff8e4e1ca45d153eb829a04aa9d3c23303f607329cfcb33014e28329cac2970d154dc63358583090d4dae323865514154d86117936aa6bf08ac325862ca27f192c20f913ea623195c9ca931104d14d3e05383631b094d1605a808f26e146f632a822f23794d0638785b50d15477625c91dca67f0afc1ac8c64a66b0afc1ab93608b971b2c3dd87b923d61e642e586fd05b12e562fe8b94a61b0114a12528f828a4c321d7c04d075d048e0398122a12b1bac9475093a12a424a8e1c2c1238503d609d80f48bbb01242ee533387fa50f2980c205260107be10581ee83af083c0eb44658ada1192388c6ed0e214a4e1b5929287bb160c1ee53318e5249fa20dc40d0a9903c620d80f0a65f0524a2651a78b52469a98dc61b27fd21263328848a60b031c98d52ff843e4bfa958c14d26094a163199284a52315fc948483b8dc220ea414c6f1105149de0459438a4c7054489a5203880a4e7a8e7c40d278944f6202913ca2ab10148aa5145807245128e1c22906f20cda71ec18d032238f28bec2a7256145462618336a253516c2f450aba156281c32086431726159c59650aba1562e4c3198b8f0c5e466a855d0ab22fa2e2a855c63b165a18e42b38b92a0bf1b448f745318446470a296c21f03c1018e29680630a61416e07380b681eb13d407a8120a07719cc98c50338ce6492a0ecc20b0b8e070c0ec4f338da2175a72fc237050e42aa535c0e108e6492a425c61d090d20be07281dc905b03ac0e0480d81ce112c99247eb82b207023f4c15924051f3e0b78d4e8f8b186431282648f6706546f547818dde148204dc09b013218b23b1c0eb098d1d860aa92628eb71924316474fa7aa0b6a301c163005117760a591ce885f104c21745d3a4de0af493b45378d4e1ab4385449b8a321bbc42285168527101c1f3428b8526189414541118de2044223bc3830625111e72f84f51cad10fe3968bd087af0b0c1bf847687870b0c1bf8110877b18c49af430181ba492a17ec2ad236509b635483128433038c0eec08d225d0446196831281e302ac118809c8177397c86c845b21a902260a682fd025101868d688110a6900361e3945b07521202001c06120be000c2d880888007018482f800d09da000c041807f0a9102261d1800d09da000c041807f00c2417c2a680bb1e66331424d946a80c302ec79980f71d7e03fc7c3800301060094044806127d61faa044c3f5077a416a030c00d00c2416c278906101763ccc07b8ebf01fe3e1c00181691f9a169c85c4061801a13b40ee80bb1e6603dc75f802f01fe3e1c001808300c203c401283e507d219bc10c83011c5a00fc8d6816901121d6c7e6901302220b540cf912d20a5086610c905d019a0f0a10cc0250006020c00684ed07ca11bc716802501763ccc21f906101fe06847c3400da0c6003482c80bb1e6603dc75f80ff1f0e000c03d801d02de1f3a006c00d20b602ec79980ff1f0e08642889061060209b210cc3d720be02ec79980f71d7e137c1d9800d20b6000c0418025088e086429b86a317121c048298221202617642e38b8284330f5c82f80bb1e6603dc75f8003043a086482990130a171c0416a8a6e888f00940018083001a416c1f283e90cde02ec79980f71d7e510c2f58089043a404c52e82d520a50f5e006905b01763ccc07b8ebf000601fc0418025198a142c28490530a9a0f941f494430cde4d642f590e70da2086482c90130b8e0b5453543bd81763ccc001807f010600941de905d20c6100c1fe905f20b21424998400d801a) (q (ReplayFast.packedGroup 6 0x2194a8a883e8fc31f8438a54598cd2516216cc79905b154160538d36a37b01ac08a514984464522399c61f0e390cfe19f873306da4e64a88872d237a448c0f395050e2f191c38b553180f640caa82ca77143e43f45e14831863e0af41b3929c8e6720c419f9505087f1ccc21f55258596058c1a65505846a16f432282ad0cda45dc14892430d114bae975926e90630cfc0ef87270e5a2f4453d8bc7046a0ab43369505051a0a445a49153289e44944188a22aa47055c0e05505855a5412975d2eb10ad54163248419046a19b48ed828d22ee170c2df86b304020d4c03a94d4a9bb43aca2d92748d4316ec350433faa46077c19f872d157d4a7e268929e867f548ca92833f0d7e0b0439694dd0da6448c9648355143e29dca97831f0e9f043c3a754dd8e5a54941bc9523067e2f0ca98837129ba541453b5531aa4654941bc872d14ee0c7c1ac810f20fe4edc76c552f86ba470aa29c2a528a50b1e2f9863d058d54b6156920aaa57008c0b3550f821e1d44a8755298ace12faa93c37d15215496a919508a12b15f484a5523867e5486323919aaa3f029ca8cc10f1a710cfe19f951924fd546e322919aaa33077c39383771585542e9ac8130a9fb1344a72d5190ac10cfe0ef833f179b1c9c561433fa4fe077c36f82c10e4e1cb45e881612a162f34331833f06721efc4358725055a53f4a72433f979a198c0b0835506ba288c15994fd067e1efc43594e50e490cfe32582c1067e089ca8d550ba4fe1c9c0b0872d17a20b0435f951f06721ee43cc950b14f5547e334835d1446465e3259196aa3b1edc3a092b3066d546e336828d22560992a8cc4190ad5545e1b094baa4ff1c9c58847338df21ccc93f4cd587263352a8ac60d0e49544e3358688aa23474408b82cb0699543e3cb82daaa1b08a4a48c4132921542e18f929c87c71bcc1f19377285e1482a84c72d161953e60a881c083bf1cb40ef54f3811a51e2a6fc2bf05bd472e1b691929047079c87e42c783aa4b1441182de83bf53e416391cb29be0f5c1b881df1619537e8e594f929be53cc50f8b45224a29daa79d4f306da540c52154f3a3761aa4a7991932a0727b48928adca9e746ec35491931485537e2b394f8a39753e48e5837129be29dc0878359070610f4152839f17924f842f98ee2a9bf53e41b881dfa3761a8c35381dea39753e48e58a1f14ee44942b38b44a7b7199c0b0837b0afe4ed43925395855a48728e5d1cb06b20d744e851cba9f2159c35f91cb021e0afc9ca89f907760dec99f87bb0f7247ac3fb879921be13ac38082daa72b043c15f86bf03aa0b7c3cb9345898643fa8e5d4f90ace2744527822910721eec87f4839814e0eec31e8838a253130c623c37b266920e63ee87870872093424693948ffb07541b18eac858f53e441c835506da0dc41638b0d143e29dc0878567168a0fce05384fa858f1b64a7c837106da0d5435f864707e62c244f68a43021e159c56e80a7058e2c04265852709ca1fcc3fe87ef0ede060462381829e9b0ab441a4c478afa3d32163c9ed29f21b4c2b38add014e190c521810f0b7a1afc37b84d10d6e0aec16382c521d6510c1d9802102ce43dc5748413086e1f6c3fb879909d61bfc16d43f3a9f20dc41b683550ace1c641f98a1b14e62d0405388a5821e13ee0b090ff27b606021f9d4f90c8e1b6435f86f909f6151c894852707e6043c15f91cb188e045c012802328850fce45289d107e6293a894c6bf14d2284408782ad07060afc0b094f321fd13eea7c8647299a16f436c86f709a244a435b82c7058a045ca21801b0042108c0b384d70ada13ec087816106f60e0c74244fb93a229d4331911687e7190c05382290996058487f857d0f761ee43de91170fba1e1c3fb88030eda183c333843521e6093427284fb02fe0364106813d07e520e6a7c88390ace4d148778b08a68b53e437c85bd0da646ec5868b4506fe0f5c5f09345143e29dc5d58547014e0d8ca6f4be189a22f8241cd4f90d7e159ca818bc3168229cc08782bf06b205841bd83390f721ef43cc876d05be06040e7809f014e20e450d55078136059a8e5c6bf0996149c3a891caaa0b18f4a8252a98c764aa40e787c50d09541615f8357266a07542e55503a24653e2a80c33d29ff130c40f54f9870653e2a7ed21d0ad553ee246868aa9f31c9c3968bd129f22c444c9898f046a4bcc336816502c6463c89c856aa9f31c9c3968bd10d7e0cd41bd816114f60afc0878359267e1ee43cc82db063653cc1598373073a4f8476c54f7832a38faa7ac64b233553ce3dc87bd0f321db416d817d063606c41d054f18c4a09a2a77c6b50756108c2b054ed83f65132a75c64b04d153a62f992c4a347198c8d1545f84560a94a2f54e781ba030aa55d4e7149d0eae16294aa83bf4b1c32a822b294e19b415392ad23b6099413481df22a64c6414741dfa58e195436981df0d6e0b1ca7443a987520eac2b054e98c56108c21294090051539e53b849114a946fe3f091bea9cb15fc5bb54e388161202a70c5210812442aa6fc5271b5144a63349128a9bb1cb450f5129a25243aaa6dc72d14ed1a763db869ca3e71bd48f94b678afa2d9aa6cc66d227545de3369176a9af021c06380a8a6bf19b49af54d582ca058c8c753d5a7aa4cfaa69c3450c591a7634e883ea9a3128c20a8454a99f18fc5a04d5982f6) (ReplayFast.packedGroup 6 0x533458e86390e562c2c42c87dd085e5346156868a95d7533458e92e315f12b863e490de885f2be424684ab096a2bac57094d1085d54fe25a953d85661a2aa66c56715c254f4589953f16361b3c57c92c9299a2912a9fc5650e5e2c2aa9ec565161654f43978b1aaa7b1594585953d0e622c62a9ed12306aa1b4c5708af929a246140e792c920be29144f88a930d9a043c3c282bd0f320b7aa86c093212153ee24094eb88120fa2a74c09302cd536e15994eaa9a30ecc1dd92471625533689289f0a6b70dc48dd440b8762102c9ad54c58466529a41fc2bd0d9a20faa60c257109d524609781290dde4d62281c7050a061adaa2fc25b105d1e1605386430f090b66941836503aa0b6442b44b1846a12c2a20d4fb08690a9e336822b054e54fc13453d5a30a213c2f541db840a076a9b8c63d29d14db61fe94c0824701ac091514d8dc645329b5c38328bd4b8636492e0a3471b848d153278b02531298ac64929a1437e36490dea58b18f496245d38d8e174a966c2a526294a963f0921697f718ec5fd4f61823e3d8250cc0811431483632694cc97f70eec5fd47b58f6a43ca855c079097d31968d09440906f104c41b4bfb891e10ba50cc0790981283e160837718c90f269ac812885ef07ac17b43a7874e0f2238fd36d05351a6e2498b568b9719ac952443f883e160c2b04429a59a43ca19fd15328b244aa006c5cb0e4e1cbc006843f1725003639685cb0e4e10a4397833f001a2e92214c42906b2172c393872f067e003453344298d821c9c2e5872f067e003436f82c1141e2cd411e822923861a6c3218a19014e1eec5b282970f0e107c2c1866b095643cc9b88481039e49dca2d939117f6369c6d2871f0852185a5cdc64b1735172e2e5872f0aca10fc1ac8a5e99ab0d741ac89d497370acc13187c519a9172e19f91230e5a1cbc1bc82c1241a159421f8b9b2156297c5c78a0726d64cfc2e582b3039e4c561158264a41b470c19f91230e5e0b0490693d50aca2e6a906c72f0aca10fc36d4cd584ca4c54a124ba1a3762e3a5cdc43f17150cfe397833e971b19cc9574b5b845619b4153828c8d8312d4639469ba3861eec3338563166a543450c85b90b760a5c5cd945917410cfe34d833f0e4e2e4c360872d174a0cfc34d83550dbe0b04507ca0f0566192c90693db16c91b0634d8335047a0dca0edc1c3264e076a34dc72f067e1a6c36086db8aca297a34dc3710e5a1cbc19f86db0d362e34397833f06aa0b04323856514be281c11491c327aa1eec5c586d30ace2cb4a6d865b0cd652445ad46db8e5a1cbc19f86db171b15945c746db8e5e0cfc1aa83790dbe0b042b28a5f140e0c7c8e193d50f722e2c42086db19aa51645c64cd587123352a9dc09110994f560ea863d0b950cfe19f872f087d46463338a56867f1c9c2b2833ea29b199c2bc8724a12b0cd41b9433f867e0d5419a8373056620041bc86df058245349ea9094a29b4f6c52d50958d7e0b04a9d4a1984524644a97480189561a2a19fc3790e5a1afc160953d15110036393800c85eb4dcc1d1400d83be003440082ad2a821a2c2b1848d095648ec19f866d07460c6c1bc82c10dbe0bd459f8b712522104c231886510c602e43d287b705e64cd40f58a1904560a3a19fc2f514e100360ef833f055a0a940069094867f077c19f914d2a8316cc34555118c3a188c3425509a3621ef28a6d3e1037a158c17186f92a120c6c1c78333229a088410e828b0e5a513c1318a2eaa1354243968a88867f0cfc0ef514d85821afca9787b90f321cb4544835725390cfe16086df2a224534a7a833f0d164f6c2558a02a29b1be417183a30ac645341998221043a1cb4517822b04c61f14a9fd44f051d453637c82e326e6158c2c084d1010201fc29e814d0a3216dc28d945b229a130435190f708de4c943968a2f0456098c9d1828eaa230b8c37c83a326e60c6c2c084d106f20b0436f800d0cda54bc3dc87a505e607ac8cd868b0c3a187c255856124960a3a006c6df0d7e1cb4006537380f601e419952a98e5a2ef28c8c7b5049942563968a2e90031cb44004c738c923d32400c37905821b7c35f8bbd0afa132c84a8801100654425e6c6451e99003611e85630b020b045ab8643014e54bc1ae816118e613ec3dd87b927b6210426e87dd16fe10e487b83dd0ce61234a1c800d1b49202625a868a85eb0de416086df023e42545e6880906360bd25e6c2ad074513862dc83bb09c10cfe1ac89d885b708bc9b941df83be0cfc1ba843f05b60d545e6836d06e22a444ef8a37266a043c3de876d0ace2a6c053816103010b6e5e681df087e1afc891856715762a6c1dd872d157e191c51b9125021e277c15992a9104a209c3fd879f09d613a437f869f05ba0b6c0e7835923222a425e6c43f03be2f3296bc31f25ad542618f810f06b23b2aa6dd52f0452029c32187bb0fba1e1c12690f3052e073c34485db091a0ecc21c48318d7e20c217ac7a905e94a7e33992ac887f0cfc1c0843e8e9f16fc94f443faa1210fc16086bf29b654fc18f83590e9d54fe19f8375267e536aa84d509087f548421f553d863e0d6408793d505b554d6261933eaa07540c584443f887e15ac19f83812a6954ee18f9539821e0d6416d553789962102a9ac6df055a1c9c90e8b1116ee0b049ed953386b229ea8dec017237954563f08336aa23))))) (q (q (q (ReplayFast.packedGroup 6 0x132c4c492db0dc622942704bcb8d9213825d6cb7513112e4610991e096eb1cac5f349899312018a5a3d2b524dd29e632083690e2926262b28be70ac62d5431f927913122c7c1b0871510a2130c1bd8a789313158c2328b470aca2f9c5d18b55131228b4117836b150e4a1c1b3810f07023b624c4c36925c6029c42d876d131226dc4da818102be0e04a1e4b4788ca2e8c2b18b550aca2f9c4db89b506ea50f40af837d15a243bc1eb8a8706aa28b4aa88b0f821e029ca4c885a94f34cfc5434a2186f252ea4c4c10f150d229615f8a868c1305d46d145c9830e393221cc72b00c7018c587837b087218242b38bd2887318245e988a506e222942e48bcf0cda18245e992c70c8e2d1c8be8b91087254ec24682b4914b2d1c51080a700c62c3c1ae8b91114a29e22e4cb470b92288453c80a700c62c3c1ae82290c122f4c4c487df266a1eec3c3943f21e619f40e781d5178a1b4c32685db076610c22e4c6350cbe18245e989890ff61f7c0318b0f06e249749649205224629e435386b917222f1415f810f07760cdca5a84e909d61eec3df8b750d2e132c29191eb10d61c945d685c90ada17c49bb8bcaa4bb18245e983710caa2e449638227054a529c1348b75092210e292dc40707d148160318b0f06b229e2304c609144253d4998460980c62c3c3048b1d1721465637385e4a29f531c2b04af98dc21c92304c06306f62c3a21cc9890fbe027c213843107660eec5e2925b0ad510c621c860908612b068f592c4931712f469e498980c62c3c1bd87bd00c62c3c99f8a78930f1b8c2be872480c7018c8c4806315f2507c510835506da2f4c53c86c7130e215c3cc823507020d4c15d93310cda0ab4148828d24ee213c4c49459178a07547bf92051b0d26261b68bd300c64cc41568381046a0d4c15d92f315822be44c388570f4a1b94336828d03d60bcc18d83a1130a42e4100498786da2f4ca0f955714412616164823906a5208e04880ae8ccb36740b58fdc80c70e0457c941f144229e41b180630226199476c810f172119961b688230ad5018ea0f8a2100c629e41b1815f15f219941b68bd3130a2d1ca1c80a72aa236746c3885b05aa52624c2c66510470d14a0f8a2100c629e44c3898b02c605948c78af9172247440878eaf0aae07547768bc50afe193ca538b748ccb507c510806314f20d8c0b18af9204641fc16a81171db1018e0e78063283e288453c866506360ca40f081c726de2f4c5c886c706c64b8c08788570f320b82332d41f109e29e403182c302c62be45108311061e1b5c37b86f5229e2eb45e5807f0afa198c0f08725038e218c9b7874125062f4a18ed25d2505018e560816315f2507c5108989130a1994276882317a6554caac8641168e50e48ca80a7223204a4a178a791a7204cc0a5814d1b6a155caa8810f1af636740318db70e5221640da831d102215fc3ee928f284610e2411d41f14420db49cc955b24321b4c5c891d1104629e2aadcaf9283e28845a39439014e368c1b18a78aab3057c57c941f14422f4c1b49553168e50e405385571b6e29e40c8925d2aa1554e5e98419130e262c0b18165231e1ca45858bcea32b2be4a0f8a21168e50e40538d508ccb2b0457c8bad22c215f408f85571ea5179633285e495f329e4a0f83752aa62f4c1be8ac1046a5564998866d25e6262c4c3816502c6463ca2681fb232a45dc2ab8af8aab30df456092f3046a554c5e9941f1316261c3399559083e05940b1918f0c5a4cc457cc15f14420d941ba82ad227219141468b4728722f148a99551014e075442d8af91b1155662ab92f2aaaf4b8c5c8555386da43bc1be8ac09047208c5e2541fa83e2f14aa98bd306de448aaaac6cd021e0b7a943c11723a24a1aaa9c3d72aa61ca45e75553a83e2f142de913f16ea2b0453c929110c61d04aa894d9168d554631f926ea83f0daca0f95510a962f4aa0fd55117a619545c883d71582554c5a3822f283e073c970881f21ca4a445ba855b253d55461eb8ac12aa62d1c31d8a791316261c8c4816302ca463c93787292aa1554e2e2822f2aa61aa4164931124322f4c998844b2a79554e53c86cb045e262c4c3835107ae2b040b281630ace463c5e9863906ce1ca438a9551979e214489f90e525222dd2aa7c08d005155361c1828d24a60494195830eaa8320ac8d151bf86f65502583c5b9237d2ae65838ab8aa972b4c0068b20960f003458348498be621228bec64b22f9552657a800d1555092612780d104912bc6578800d1551551e29581deaa8b0f8424055438e5a2e9241cd2e310722162aa0c57f0e494ace2d38560a54b0394992483986d220e291cc4df1db146fe1dd863b237d474e37287249ddf3bbc81146998cce104c30b87bb10ce1a6419b51bf891e20da8b8c6a70d4645c428b51b186c20de4952511b8582446c8b94b9981da130219ec16106792e5686f91d30e290cee3db874125660cea58ed2e302c246fa58dc66d22712c662d3947a962700bc01984ea961719248bb4af9832e46c2575c72d17b92a4e5ca8b98948b17dc2f88bde885f533458e842f0e522c62217c42f2a362c4a4f8c6ef247110bea668b1d085e1c9c58d442fa99a2c7431c8af90d8a10bc38a8aeb06aa27c415994cd163a1cac585938b15f21b141d1831b065a2a4c52294f5057a0b644f8538b8b4e16cc2d8938a885f) (ReplayFast.packedGroup 6 0x334c6444cb3a29632ca902cc530332304a8f0c0370b86170404980f9005147161a08372a347158ca275185858245c61149514a2970ba462c511382ea2fca886cc5718d2177c62f4cd3a776321261bccd3191205dca0593a9186d4416040808306652fee310862907262fea74ace9519214326864840308023422864d3091a213d5e2de85c127793a5664285df193539461fe840319f532a62df85c32739327667b85c7195131466008c0709be2faa5fec4df189d2d565aa8c9a963f2c7c6664bfb870e0a325f3d2c529fe4cd25d6cbad17b705d40b58c2c928316f42e1894097ab2ff4671842d19c92f4e5f88c870486320a5e7cc51182206346354bbb990632241688c8a975b48446174ba3870647025cac5bf0b8214241f44b6d993a171c65c4b618d561acc1898275262d2d569e78c82964b03fc40e4b1f986a137c6634b0f8b7a170c12b8941843e078a482d3c307e5240607f941891fb142424048fb81ba0a4247ac6ab0d4a1c22477c383074123b620784c491d323a41f98737148a2f92474c7350e7251d2471c61f0c4a1a1246fc7270e520fca452d543174d21e6336923c90971cc41f948318e5e077c3938b929037103c8e24573880e0212266c1df00c50f9630c884a87c71cbc0ef894c80db01b41f1856511dd01b61f188ef0ac62414036872911f901b646f83e311de01b4026804b0036011c0378e9511c61c9c480853b241e23a41e388ed085e491c2bc83d311ea0eec86443e380da0f8c266804724520f92266c04700da01341f184830b1601a403784c70cd6107c24543e38b1601b4034801500de238c2b9872b0e621cbc48288fd12021b3c9ad8879225e159c46f84bf091e444a036c06d11c6168c035806f0b0e1522036c3e30b4623bc39589050da60064036873111fa4d6c0f0918487c71334482845700de01a42d1952907c62414266c5a30e5623ba1f2c73111f90f8e47a85a311de15b400d8047009201bc291856711d20f2c46f848f17f60eec72887dd1eae06341a1c81b0b4104b6204812d0a1200941f241d1899a07441a183e30afa2ef21f1c565161d0d0e268834307c643dc0b181650aee15b44c0898317a22e3c8c781df114a1b3c377937511f61ada1f1c3430aee15fc5b943438ada1c8c2bf83430aca2dfc1c090f702ca058c4df84d1128220c4117936107c60d2a4a0d0f706d620c62b18b57145e50e40538ba523a2546454443438aca26ea0e8c4cd106207441a1431d814e0c7249fc049009a148247bc941127e00a20e8c1d10e4e2294415c53b25751ae6414885903d655020e8c56d0d7220ac47b81d091f723ec02683e291ef13442b081630dde4c9c916812890571ae408e857f0ac6107c5b08b2514ae1b1447b46b9823a15fc35c8a5721ee058c393882b11491ae62bf86b916c243dc0b1882b27fd1ae62bf85630d722c9487b816303a220ae9938129029a49621f1c2c9220a23ea1a1c56d0aee15fc4c0898316e643dc0b18165231e29dc1b38b8f022e077c08788a50dde0f8c4d58b1f023a0df441594af068e0d0c76c482b823a0af41b386c71306260435491710da20f441f08bc3005218e411c926f10b2215c415879923460b7c0f594b6963f15dc2bf8b7321ee29dc1b3898302ca26040b1918f02be2f843688bc30c7249bc42d876d07ae0dfc414817d25ba213c0cb8eae87c743dc26883e3221a2f82418c831161f15f42bb8baa906315f4266883102c6057c2b18b3b0c7e2c3c08e916106fa2e1c0af811714da49bc087836710b61db40be81911cda0d047374b0f8c7e2e1c362871307ae1e8450a8a6d161e1c52576c57d0afe2db2418c56d0ac615f44b78b3b170e25c4536947b2aa20d9c087836b10b628543b680a70306062c0c046b9aaa2215c3cc83670d720af4418929d114a0c6c516c53b0e1d23ee357914a91ef0d9caa882bd10ae1e64418929d114a0c6c37793688e7b1344377914e899f0eec92844cd945a2c8495e8a2d1642158c2be857f16062bb41ee90f702be43a42bf8aed0afa2c0c57d86c515c618fc47e88fb11f223dc2b6871510b61db4523810f014205f458a81b10e4e229429d86ef0da216dc38584ad2241074639383f28143043caa8885b0eda060405080a502fa215c3fb885923d61b1431f83bb172a4b8492884eb0422100c0e884cd099e051439e4a87854a099a516c56514590b1637b82c50d6d28b62bb8b0c936f1cbc1f949b581ee4a22299c04d0a650fce5d183f3163e26d45aa8235175a0db490c86a9069526d65d18ad1145a109c1f98b1f131226dc4da8bbb287a057ca1c80a7036e2f3c5f38369063a2a1a5e7c3f3163e22941b68dab06c62a1a5ddc3f308ca2c7a568c42707e62c7c4c488a517462eec568836b24fa54940db837d08ca3fdc84e9479269636dc0bd8eec97770fcc1eb8b1e97470fcc1c08b1e914b15dc4c443f3931215dc1f944e186ba029ca848bd487e72eb41f9856716a90fce5d183f3084e13842c390f7114a28b4a1c80a7150e2df68e88b75821e3502452c3f309c243dc2c38bad17460dc454391d1021e0d6477044e1975a2e8c21389890b162df425e848f09c228b41b88a87021e0d6476e93e125fa3fa2270cb7d131244249a287d687e726245ba8ba307e61b3454343f38ace2d545d184e117b6448c543835506e2043c1f98a2c89c3159c5aa8bbb1746)) (q (ReplayFast.packedGroup 6 0x4fda07ac0f51a16116c6824c01a756300427884f318bd300668184f918c52f060a592d88b53012407f85a8947746849e248fb9936325464986ab0c42186c35293bf11f5262607c93c50e9b020408a40f588ba117c680400b801630fc88c898918ee03d43a68c8f0b4e33f40ce8c5c93131d34647800b24c630fa47dc7070d061bec33b8988903b1aac3588049009a14723bec047252d0816207854881eb002c61f874d191e054407a855718ee070407180dd040a30840cc8c5c8ebf038c0e0474d801630fc88c874c8ebb112c2b5474d98ba002c61f8185031a31dc1918c208e7f054441645f58b7a16fc5e040f781ee463a2b9c44b20b511de071912f003a4d2a191c04723c10c862df85c124b50bee50880a7166d03d60058c3f01ea323c17d926318ed0bee35586b10d661a940af914e840b054401b804901ee438c0f9c0dd038103d667e80f5031631da085c52f2a8e14d207ac00b187e00dc0c8819518ba308402489008017042c00580f50742042c647817719c64fa41918c01103a155c07f820482170c841918c0101c603d40058cd902161aac2de85c30d4a42e40e082fb0296056465c8c5d262e33ec38581e505d21bfc0f9432382ea05ec6478ce30716002c07a8175191e0c8c2b990b905f7188431485bf0b86080417d838311f50c8e0ba8c8f064303d4663800b19b21aac310861b0d4a16cc2d88cf919f61c2c344867d0dfe0fca17dc6ab0d6607040a5847681eb03d4600817502f64ad464740f5801633642df85c301ca17d407a8cb904ea086c100832119da2d84191814b19f20bec0e045f5991e4fa40bb945f19c50c86190800b19b2501c65382d50bea04fc01785bf0b86086c10082e316c239448d687af26110c86021803f064117d60058cd90426083c6639407194d16a62e185c1006a553a191c00b19b20364066832286430c846104323998e308407a832184ee32e2102ccfd03223172005c00b040a323a005c00b01d60e3c676952305f716b43918cfc840b08140058175101a3002102cc77040a05bc600420598ee08140b88322840b323c63b8205030e3082102cc8f18ee002c9e3818b19f9002e0058775005e081465c804305f60c8466382070b52323c09e8cf90cfa4fec93045a9864208141c785738c4218a41464323872a338a190c321064630840c992da86470e64647857324f20c8a2b9c2051972002c3ba93d7194e30042b9839319c515ce123930085f733e42de85c301b203340698cc71842300493c92ff251e338c653823d260108169fd8cf9040a03640668cc704ee3082102c20519520bfc62e81350ae600bc3a687910e7e4a24663420599520bec67682ff18ba081466382770be9081610693d7194d002e01786210c52002c65482ff05f61cfc2b98c5d268a33b46638291026a06a40cd8cfd18ee29ac67c80d90e92085467f400b997228ec62e8135040a00bc02193450e9216a40058cf88b53036406b8321198d002e51d934518ba32e43be87cd0b52103c2038cfb19ee33fc27a81ef0bbe002c1ec45a9997228ec62e8135040a00bc021875f268a1d2435586b30b7e1a942d48cfb27920ebc67b9331266d16a665c8a3b18ba04d4102802f00861d7c9a2874902b64d6c276875d19fa16a42a4535b81e604d4090933185e233b41c69331198d4d1662e85bf0b820fbc9fd8cff07ee33dc1f3846b08de33f40d38c20947728ec6769345071a331a9a2ca3b19da4d14998c0d526614d1665c8207147633b4021802f1ca21d2409e9331871e323a96dc38d19d94a2606c867d053d28ee51d86210c520dd41464a3b87320e4c647832382ee338a102c5bd0b8608141038ca7198e2c3c97f832318011d7627685bf0b8213cc27c8cfb29d633da39fc2230b7e170c100827505fe09dc6768c5d0beb069461045738086010465c82ff18b90c8e0bd8ce286430e6464741f3994e30fc16a8a3a81eb082402185bd0b860c8401b85f526624a249a28573191e03a40a892db03e61cfc1918c5d0f561ebc3ae877b03da00040e191ad194e087c97f8c01018e308402391e11036021463b8cfb080e03d467b457386424cc49a292890bea082402185bd0b860c943d587af0ef607b400081c3235a329c06792ff180107ce190814900924cc49a29289006e082407492db0e7e0c8c3d58cff0ef607b40f981c30bbe329c67b821f0ae54d160a18139191e317407b934aa6630c8417182e9136a31722fac31b03d61aac2de85bf0d4a4a247288c5d262e0ba467f8709159217d45674321a80e0c841748c5d266239467288cfea663501c19082e519da4cc46479345187e329c16a813f27e6082402191ad0f5e4a241935345819209e46104e5187de39441fb8b9519ed4cc6a03832105ca0e446764321987e04fc1048ca703860b540f6877b0f560c8239fc209280e329c0e181ed0ef61eac39f8c8f25b64cc461f813f06414cc6a038ca70e7e323c96d8209038607b43bd87ab2232317409c9309a5120c8a39fccf901ae050c65381c327fa082402181ed0ef64fec39f52dba80e329c16892b5872e338a947c08b27354a2637e8cfea4f3022c057525d8192035460c4bc5978a0fcc3978bc2978b1cb43988bc495d7237c5758bdea4a30cb4654523d8be617c41f95205a40a06140c38c0ea453011c0258294a4230bc462d514b8b7e170c10d820099a7) (q (ReplayFast.packedGroup 6 0x2dac2e385f317122dbc18d88f482a7035c5f88bed06462fbc0ce80f78e7e302206bc0cf0192035c9fc8be901ee2fb40a9818517dd054e5358191181103de06780d711f64fe460580c917d209dc5fa8c311806177c0a98047120203da0a9c00b0b7a16fc01c89970b8e2fca07bc0cf01ae23ec0648be917de062413c8bfe81af23ec06b815319fe49e4023827719ca32f407b81c318f609e40c48cee8387170c2de92ff19564ea46229301047a20ba07bc0d702a6170c47d85bd25fe32ac67f8277197a070c045927900ba1dcc07b8c61268e07bc1748cef071a336a07bc0350b5203dc63a41ef80ba0bc49a3415391f603240f7815304ea307c0f885a9031230420f8cc1f031e303a0a9c0c903de054c61385911846002c47d8c2b0b8616f497f8c150b8e1aac2df86a5182e177c0f8870717ad07c637d8c2a83771c045eb4153819207bc2c88c23001623ec61585c30b7a4bfc60a85c7006a03142df840f02a6303c5498c170bbe26642988b6118360ba45624153881e054c00580c903de164461183a511f630ac2e185bd25fe30542e3803500be03142df8049029e14c40428c1b0436305c2ef8b790376469c3e98c290af20f620ddc1c300be01743bf8779102e07c4a14831f0c01054e06481ef0b2223ec2e185bd25fe305401a86210c4e122c0a991a7006a07bc2e188fb0b7a4bfc0648c150b22054c02484571846002c61585c700be031461381bb0782305c10d8ca7010a306c0a4848918190f0600583a50b8e4ccc3e687c718920f020ddc03503de170c47d85bd25fe032460a859102a616a422b8c23001630ac2e386290d6616fc25384a90376329c1c98c17183a0d4499985df0f9a10bc3ba942906ae07620ddc0c903de30ac35586a50e1a06ec2fa415388ae0324611800b1856171c35586b10b7a303c0a9840f094e309c28e84f503762ea20a9c0c9181e002c1d288fb1856171c02f80c50b7a16fc5ca8c27279213d41ea8bb112ce1f342ef87c7182e0f048a5821b09be2d84042815318192e560648c0f0016171c47d805d018a16f42df8a93182e4ccc2ef87d313321dfc298932118352a4e025914b0a622d822c8c0c903de2c3c2358c41019223ec0f7800b1856170c2de92ff182a171c2038b0f08d630a45ca8c270b22309c615800b1526312626f911918192a4e2de85bf171612ac5cb9241152531066148191181d30c62378b0e83df07bc47d8c2d854a20ba2afc00b076632742ef8b6c83df022c47d81ef0abd2c3e2df85c1052507be47d8473161e07bc13c8c218e4633d20f7c5c311f616f497f845708e611bc587818b04ee002c6378c6d18f24ccc0e187d30efe07ba587c8fb18fe062413c8cf293130e941ea48fb81aa497487180d7199623ec0c8931908e6333a47dcc590b524f1c638818b199d002e00591cf001616f42e093f711f525ce2de85c327e24bfc8fd48fb91f630b46108989042225cc10a8c41279a2c3c8898c3098834f5c64f4c2d984225cc47d93d702a647ec89a8ca905fe33ec9eb91fb19520bfc1088c55030a31b2610c973001623ec2de85c1184230b49fb8153180e44d40b58c7c985b308400585bd0b8231241e6845123c2301a610c00b1eae23ec0d893bf001616f42e08cf900163d5c47d8c4f00163d5c8648973131231dc6618c8111f6051418d91ad1842328468280670fe205ac6168c41022631e2616cf57185a054ca409210985b115c6228c2d093e116c33d8c0d24aa30d2682cc8111f6051418d8ca100ce1fc468251ad80163d5c8648973131231dc64088fb028a16f42e0802f00ce1fc48f093f71a0b002c7ab94811809330e64088fb028a0c6c0058f570b7a17049e283cd010211449fc8ca100ce1fc424c8c0502d605d49084ca1806200b45c44c819a0e329c9e54c4f818a33fc9fc808b28f926266108989181525ce00585bd0b823204627897327ee302a4b9c00b1902313c35586a50e1a23ec6828f57219216f42e083cd2406109c2288c03180e30145fc80450e02166c06b897322322fac017925a92e7300c0228c070d561ac428e8bed09ea25cc0304c819902085410b82111986501c6504c8199be084c1078cd1280e32c2627d1ad131323ec005817502d6313c4c48c80a35b46b447d8d0500163d5c86491e111f6033c016800b0b7a05ac9018f570b7a17049e283cd0102109c908925b008a4f2c88c8c40a4b7019c3f89480a423311489a8c7aa3c305d447d51ad91f6002c7ab91ad02ea4fb263bcc77001546b647d800b1eae4f14040913502d6505a05ec45701792e265f993d717f12e1635586a5170a1c1c5c440f7809203da871c0d5019e2fda728c145026e318a683c045008632ea682c1451a03050c66e4cff81ae504267ec1df14bd33ee640818518d1335e688941d1a0d2a1665a921119ad29f62df8a7d150a48f42fe8a8299f3109c1e64a3b991a320c13b8c85038630bc35586b10c521acc629810906320bc4a2f934719160d2c3b982d726020d7451948fb801628ec7ab88fa9477002c51d800b0b7a17042b183cc99ef19dc9d84ced8e522b0a542c5bf150a29f2671c59900c517d62fa806299b3052c0e04cc787e61ca45df4cb98df60fca39fc5ad0e7d329e17f8ca8991f132c27448fba39e23ea425c84b00c531de2de920298bf05640914c5d871e0a4261fc14128c5308600585bd0b82) (ReplayFast.packedGroup 6 0x1924322914525de3cb46ab8243110e171c7ac8121880a0e9a055c0431e623d8c01f8df7050a3d4c13b8f390cf20332052c03f1bee010c798933d18ce02ac03e80df01c23d741408285050e02fc7a9862d22163d8c343843d014a03361be811c814b029433d8f38815700fc6fb80431e624cf463382811cbe09f406140a5807e37dc02182771e61017e33d840124c1017616a8ee28013017402f85b30012017c2b992c700be1d74004405f80ba0024062805f014a513c2b1952280bf017400480c50c4e1ac402f92f9264a4b1c959856a80bf033402e80090d5616f42e186a500be4bfc05585690b62169c3858397187203dc1c880f281ef29943938a6681e7002c1d98c3d0e464f8c68740ab80ba03140e0805f16c2452c00480cd00ba188431480ab251e0e4414a40ab82b201ac04086b30d4a00d435586b10b7e4b1c055918f0212155c62f83af0566300447a93c3198d017e066805d0012031435586210c4e1ac435985bf0d4a017c02d81092632158c0e091a10aae056409183af090103369f0805c814b0e6402fd3d918320334665405d8012035c35886290d6616f42e1805f00ba029464980cd01b2304c643827700b64bfc93c810906a24edc6458b611776334c1b08a32814b017405280d718d6002402d920480bb035c004805d101a324a02ec00901ae01742de85c301ed017e00480d700ba16f42e1805f01e6324c07bc0cd01b2304c643805b06464bfc13c8a3a81e70024406805f8012035c02f805b240a31aa02fc05f014b002400e85f880bf035c00486b10d6616f42e18c93019a03646098c8704ee016c93b92ff24f2042496393b716c2334c5dd8a3c80b700d42e185c10ef9002607980d101ee04840f78153064200246648c5901a2333427a80d7190e0314a7c80d1018e3064062800b076630d458f816f014a31c48fb84572495002607980c701ae06ec00482e322960e646298c13190a0bc413c8c8c801306ec07980c701ae002413b8399182500260dd81ef0242054c19080d700b6017c02e800b03860e6464a8c851d2a32441d284f507b211043e980092865070e0dd80d70732314a0ddc1ef024203dc06b81bb16c2452c35586a50e1a054c1909407278616f42df8ac9159e2adc2af8cd683772d848a586ab0d4a1c340a9832119a609d40dd89412786018c0e182e905ce0e4465b41c3a58e16f42df8c69056623a20ddc6ab0d4a1c342de85bf03e2318c634910d038606ea0f8c6ab0d4a1c3410281f084eb2d848a583911509081600583b30b7a0ba465d8cc116da13d43808bb482a71aac35881530a3907c666e82e9197d07be09080f701e6034406380d301ae324c6308c25199609dc65e839919b62d841748cdb1a121aac30d86a5072e1c2c38e86ff08722b52090c0f301a2034c06b81211926332c1cc86ab0d4a03cc069812101a2332c0638c2504ee32f463086210b7a186c66d8b6105d234340f787090d061bf491e8ac883df03cc06980d11996031c6128277197a318400583b30c4e186c22a85bf19b62d8417480a51539048607b80c50fd604820e1c00b0766171c5b693b305d23152090c40f01e6034406380d7018a002c1d985bd0b7e304c6438047186209dc6428e95024214c401c8b55132d048664d8c530d5616fc3528c8916c21c2417486fd159d03de07980f70b5e034406980d71926332c2d58d0b0e460e4467740f781e6034c06b86ab0d6203dc28e851b0b0a2c3c2d38c9281ef03cc06b80f70242158c0f781c30b66314a0f7c5b31929070e2c580d1018e035c02d805f001616f42df85b31826321c6488277074a13d474a83d916722ec43e583bb101614ba090c0f701e6031c06980d70c42189c6498c61184a169c6858481018a06749258c7a81ef03cc06380d3001616fc2e0832107da31846128d091a1a11f468584f3033a31ec1918c4509be2e12079c0d717e203cc60180f703863014066812117d1070e2da81c282432fb40798c0301ee048406b8bf10b62002c1d98c0917da1aac3588c070a3613cc605819d17de0c8c6288b848243035c5f880c50b5a30140668be9284e04845f741c38642054e20393c881ef03cc60185bf0b8203dc60481c30642054c1f641c381e6300c07b8c092782035c5f885bf0b8246841f393c902a711f460280cd17d104860cd819917fe2fa46188c0501b209e45fb40f781e6300c06b8bf1018a1aac358856d01ee1fac28d40f78d561acc2df86a523420eba079cbed01ee2fac0798153038604840d38be8824313e400583a501ae2fc402d805f018a492c22b83d503521f545ff8765050a04845fa82e9071e2fe20e1c19d17dd054e07b80d717e230240a98be90386301406c8bf704ee2fd40f885a703dd07c65f58bed00160ecc0ab8159280e2fe45b08c5117e60b5451a41ef81ae2fc406281c08387302406b8bf102a62fa406285ad08e61fac1e886ab0d6214742c44153981203dc5f680d717e203340658c0517ee054c0e18c0b17d61aac352808102ae05649e4940717f21c34603850b17e5070e06b8bf1018a50d20a9c0cd180a302406b8bf10b5a13b427a8c0702b2081207bcbed01ee13e40a98c0881ef2fb407b8c05019a2fa41918bef02a60674604415381ae2fc40628151286903de06b8bf102a603dc6058be907a2002c35586210c4e1ac42de85bf0ada117c290848b16d2)))) (q (q (ReplayFast.packedGroup 6 0x70c92389610e52256239fc5f1087a26ca35ec8bd06aa43bc481835703e2225235cc03b134e491c4dd43e382fe00e401d831d248e176c328888e874f05fc01d88ad248e22ca163c6471e9905fe0bf8727058d0c7635c8884858f05fc16388932402237a163c8b7063a23fc4ae817f058e497c8948850863b0c744ae817f11be1c4c39f86c1124e0b1c92f885b0eda4bcc45b815f25950c760bf895d11be1c4c39f86c1124e0b1c92f8851098621648f582ad0cda004c03a88d7238623fc11a8381051a22dc1009459074e268a163c17f06ca22da0bfc17f058e0c740dd856710f505fe1638895240205fa163c31d058e270c49583e30d821d1a208c6e522350b1e0e1831d058e159c48c42c78ee61af4163877300e601c401b8035007201d403b81d50ffa0d8c0878d850eee05d44628fc100a250d481542c7858e1dcc0ea889b07c61b0420842c78ee60b1c35ec77911350b1e1b68773058e239c08780370072548475a85fd11f10b1e1aa86bd001a0afc3bc890d1182043c163843d12391de62b483e28ee7159c493431d8ee60c72059c8f90166223a3bbc00d11ce0db48c9872d0d5246ec4ac47738ee625742b283e28ee7070c2b284cd07c6268c45b9125112648043988ad088231cb4459431d863a270c3a39201014e225218ec9c3106201d4039807100ee0c7402889c312c200dc01a803b0822149c4bc85811a82137c6df441180ea01cc0388077063a014401a803b082236f43b98dbe882301d4039807100ee0c7402889c312c20eec20889a68ee716042a64411806a10446e385a50ee510462d78772863b270c41889611386104418e807500e60ccc45e87790e8e1ddc15685b307020e823bcc0370076043c76747778776269c3b9cbcd0e8d1d968ae828a8e8f1cb439389ba8deb4bcc16190e103fe1bd442a473f8e7e1c9c397898e8e7f018c39589c28e1b16e48ea4701848a405a35cd201133518067518d7f02de3dda2efc36b03e116d60d081991e511646710819d1bc916167df82d71fb5157e7b792ed1e3d14be2b8937c8a171b443a344899a6e3a6c0b58e8288fb050c769444187a645ba208c8db001a240a1e0c8f30386240a1b7c8cb0386236a059c36f01650c7646d88bd063e270a18bc64122e1097e9d28f4c83df029c1b1810f2949075e3918d3882ff26ec39689c280a3014404294472892075c0f7817f0186158c12f857f1211097e2bf8317128a097c470837b02c209d444e425f8afe0c5c4a2863f0d8a00dc97990ef06aa1c5442d876d04be043c44e43178aca07ba13ac2bf0d9a18fc13a425f82be059c0be8385032a065c6eb417f84be0c5ca248051010a075c095817e862f014404281d703de158c2be825f121d05fe2be841f0ce607bc18b817f11024804956896f0e5225e20bfc1ef014e05fc2b2897882ff00d49718369163a216c475876d25e60e140af8d51032205fa18bc57d0346065c1bd88eb07ae43bc2b2888111460d5418e897884bf107c3399449288e014404281d703de158c87b856502be059c877838504be0c5c3918037006a0f041dd89a7230222f4a8f8894878300dc01a803b1dca36bc08780a706d6276218bc051010a075ca24944703de43dc18b8166874f0eec8764317a1de0d5436286f70ac6159487b815f04be18fc38a885b0eda0e1401b856d062e05f40c081b1032a065c9048dd7085a3ba42d7846f26f10c5e2b1856521ee057c12f838521de043c1aa86c50c7e1c5442d876d066a43dc0af841f0ce600d42b68317014e05fc0d88191032e48243948d5109be07446da84ab11f90c5e1b5887284bf43bc1aa8385066a24ac18b825f021e226a18bc6c514f21ca443d920103a1097e42d876d02fa06c4394872703a2249c1568205865a0e820f7c035007607bc2bb88a704be263c1028913262a1ca44c0427586b61f8419c425f883e159c0e1929f122625f48928882840b109c2b541f1854a52720ebc051010a075c2bb894c83df15fc2bb893483af014404281d70afe24ba0ebc56d00a202140eb9447289215f44a490e10aca25540b3896103de158c48686f70a7622849bc955107a21ae20f7c72712b9075e2be857f129243dc49741c38da648320ddc371016708ac32a9408814b012c023862b0c460a52028c0a500a202ae2be857f1265014602680490ada0142052c04d008e15b420f911080a31bdc8b2404f874a019c3ea932907a900f62e3841126d9001e2168922800b00fc6fb80051aae036c0034005800a08f401f8df700863cc413b8f390486213c7964007800a08f401f8df7011644ba002c1bb014a00fc6fb80051aae036c0458261038602ca002c1bb007e37dc0218f3104ee3ce40528007000a013c028829b0f221e3c3bb8755015200f473b81751e520e547a181d71e5a097c427403da67a07bc21380431e6202ac0fa81ff03f600fc6fb803d006e07c47ae80e108de021425f83e707d614f401086f7260507c60f78427085a4c7c7ac41ef880e10147ae842d1eb106ee055803f1bee3d2c87781bb1aae05ec0b98e771e2603e4a7441bb80863cc401f8df704ee3ce40dd944f0387010c798803f1bee09dc79c80a50c3e186463383170cae19247ae867d112106ee052803f1bee010c798823d048209147968d57228a193c97740ab80863cc401f8df704ee3ce4052861d267a319c7b180ab26be) (ReplayFast.packedGroup 6 0x8e430146538a0e451a0a6c14d28620c0c094812f0a264d6230bc00f2241177e92180c3098a12fc04a866d0eb5142e35d86c710a513ae7768dd7034e39ba271c02f005a34b226ec00f29aa52ba267c4130cc21182215c2a5255e0a2c8ad87c487c7158c992409d846e030404e43c1892e124457443a79b7651ac838436f8d9e17c438386ed29990c76275869109c50b661c2866d047f08d414642058caa098c13481c703c907c600785310e11070e3389467109e175a0ddc6451e6505fe019842d07f21f02059cd45031a3462050c62b08a901de0ba81691abd01d636592aa807300e484382d71dad01ce323868880bb0d740ea87b5266901467608d9102ea3f3a01dc2d705aa366a01cc2d100b900ae36792c880270d9431f85b903aa00ac876928310b21e1c009861680571f2442b9282802710ac1274011857a1c32007c0130e52003c16c8011233619240154037855a00d61c1820480570ab401d817f248e480416c8013006a043c43988ad11360da41dd87431072029c11f8d928023043c459400f8056004c00780510e52004c1af8335047a004c3898037006a0dcc0dd8d370166090c0ea8ebf055a22ca007c01305b200d401c807504564804543862f0cae003c039896f00ee248445984cb099d003e01c802b066a00d41158a870c3a004400784d10142059c2b040a18072004c389803504562a1c32b85810ad501d6015833500260d8439482d900261c4c01b803b00ee223c8cd864910f60eec1b98eda80570b6400986c50e2600dc01a802b007601d40e1886f10e60d9c0398077111e18e48cd926f0c3a192442b887b0fee0eec05084e91a7615ac0af816b09924acc74f41c3a40207c41b5807311f101de0bf83e30da20c7203ac05100260b64039807503aa02cc1b4925f10b61db40dd807703624b920ddc037006a5412059c17f0166266c49086d10efd02ce0bf803b248e466c324891880ef004c1aa82d924be216c3b68713047a0dcc1c08037006a029c69c92e91a5901d616c8037006a00ec45983a72336192444d83bb014e34ea039c7290025014601b8011001e00e4028807302ce39ea039c0370072004c01a8d2f0e2605cc0b58ead1d260e2c75787231d66169c2b580710e8d014601b8039002600d4697871302fe08d41c0805123120d4c73d86a90d5e05ac74983950e161ca439585b1130215ac038c6492335014601b803907023abc0398071002201d403b85571d66014409481a91ccd004e16c807300e200dc01c807500ee004c1c085df016622f444a81bb134e07540878eaf03860df446d80510aae3aca0e1c0b30376269c00985df112a0b6445e81d5006e0e0401c810f1d5e00d469787fd00e600449798e7b11b604a40b58e671d260b9c1ca8eaa837705fc368803900761762059c01303860db405986b90aca1cc44be40b3802605fc367836d2376177c19a81bb0f0602ca0ddc2d90bbe0db40bf86cf0e3a194c0dd83bb070208d49b7803500760dbc44b80a706fa36ba1b7d12505b106ee01b8039113643f443d401385b2004c1e08903037621dc44c91250ace2372009c2d902fe00dc01a80390076004c1b788db0d7a22f408784dd112a08ac900850b150e26ec4d386570e7e24ac1dd8ef289bb22f401b8035007208f41b987fd1a6e269c05386d10efe24aa1b7c01303760dbc26e887486df004c16c84dd06de225c8928567118113763bc817e802705fc3c780130e7a137444a9381111d137616c86b90d9216e43728037007208a440588bd06ae075488d87cb09ba3ab2405c2d902fe00e401d86cf0e3a46ec32988b312420d5c0ea83bb20491ae60bf86b903861b3c8dd899a8e7b004c3c7817f0e7a202c35c81c32a42266a405c35505b2202c4dd919b0c9224ac1dd87ca90170b642b3952111664494490473d80261e3c44a9521111d004e009878f0e7a22543c1c565102d1cf61bc817f007200ec39e82d902fe070c367871d0ca61cc42b288a7122644944be473d917a0d5c99a87bb0f0e1f844d386d10bb1004e3c782e30022004c166873d0e620dcc0e1856512f91cf61aa873d0f06202c44a8569102f1cc4441480b86f2470c3dd87870fc2159c45e47e184522f9c33c92368f070de444d887b0452470c5f386790f761e1c91b473d86aa197c1bc82d902fe0eec3e586cf0e7a207c3c190df0fc221cc114867904991cf616c86c90b720b041bc86e502fe439426187510e4a470c90b84cb0ada057c39e88808fc305fc16c83bb006e00ec87690df0be2043c4468ee50dda1f4e1c391e88f97225445e91c329fe43b23c7c2d902fe00dc01a8011001e00e401d822b03760a9428589a704ce22f4087865712560eec0b381611d0d1dfe01c803b0c9e176a285c0390076142a3bec37906be46123bbc64323711d1e3a387290e5626023a3c98f0e6226ea16cc777118a1d1c4a8877d12b2480443f877f12c2466c324890d1142075415e86c300e600d40088039014e4d3c1b982d9070204a46c382e71a911dfe3be952112b11df63a389510eee23143728073006a004401c865f0e521cc44b0894d037615a443f890d014e22840ea877d269e0e041c588e7025235c488b81911a911df60538035007207549a78d8706da0de4473477782fe1ddc4b087798d9e47ba3bbc17f0e521cac4ac894d0ee70ab41c1832d26820e823a3c17f0076)) (q (ReplayFast.packedGroup 6 0xb7401888c9006600bc36282ef223e21943fb81ed07a20154647896485df00cc01785230a76259426584e70fe643943f787510e4a0bbc27e4031806600bc19686f1129e1b1401885230a76259426584e70fe643943f787510e4a13f415d837526b900c64a786c50b061bc4196870b0d5222ac4a78031005e0f8c4b284cb24e223c4414837f07ae213c189932f1d650f8e019802f093648c490191191de10b7616e88c9065a0f8c38742dd85ba0f8e29d857d12c90b76171802d006600bc2be896500aa158c99390f728b626d407f8d3b025201e41f1405980a6000412780590afe10dc16e88c9252221944a781ed8dc21b140f68031005e1e64387831b111622aa16ec57f05ba10de1e883d312ca0bb629d805485bb0cb44a786c50dc21c3c0f6c033005e148c29d8965099645bc94d84e680b31ca4127805300b20f4c36886e123de546c46788b10d8e0af42bc8031005e0df48a68865023e1e6440184ff05ba148c18d870e80b3015c394951b12d9015e29d89f080a700042b289c11342237c2b289c10ac6249423c894300a61f7442c95511169014e31f88a68003093c2b281ed0c7600044e086c3114620943fd80530866256a029c63b0aca270445188250ff61f7c40f87ff0d86162c016803312b610dc21888a70c1e014a02ac6ef295900060f6824f00020bb42e7863b114620943ef87c910ae1fec40f87ff0d86162c0168033086e10c4453860f00a6554444f405380a6015402c8057006600bc58984e90a6a1a5c40887d1261a12742f885e08b9f1b0c31d88a3104a1fec21988c3049e18ec451881f21ca173633184f78afa447a219c033005e323a176c0010d8618ec45188250ff61b84413879f103e1ffc019802f05da323c3618871257615142a1843303d6178c2f28957125a12ac3464433905223943c2889e85db0cb41768a2d128d0bb69278b1280031b842b2800111b20bb4364895e85db18ec01880330b9e20943fd843305da257a219c63b006600c42e788270f3e1c3c018802f0636222c45d40018aca00c44af92e1103e209c3ff879f00010bb6019802f0a4614ec27384cb12ed00061968565070600042f189b9055a4d0401b41ed849e15942e6881b12521b044dc86e10c6210cc40f88270ffe1e7c2f181ed05da23641c1800085db1b044dc85f10c6210cc40f87ff10761b842f188270f3e43948f586630b760bb439288bb07a200c401786cb057a1d4c16e84f7063625dc29d849a85db00c401782ed05ca22ec36582dc83db159436089b90dc218c4219881f0ffe178c413879f21ca198c2b6872506ea00041be88d8800307ac000805500ae00c401782e3065a07b498788bb0ef60aec36587ab064a0b72445c2bd05b9206e31c88a30f92215c127856310360d5490a481b8cc61b8431c88a3103e4394394891f055a206c2bf8801120d206e88f8725117e0dd43c4c32d073517362e689248f0b00c4017835b29bd17362b289c10d82237a219c031006617c42e6424f849e26c4219856512fd10ce12789b108661e1439789ae8f0b093c4d887890ed61e141aa93810e6226a23c4c24f136200b401987dd0862123424b848f1352467449d4785849e26c40168031006600bc0c1818102be00ac44587850fee206c87987890fbe10c42cd831d12a5206e12789b104524bec21744338ace246a127c24f0e5625fa127c24f0e5226a2127c8a51142206c127893b08660da4a9e888a914f00b4019949690372294127893b0fb61f5c3e490e511462654393881b135d228645288a0886700b4019848d096a10cc48d48a58c8218fc445953f12352286450885910a247ac87288a3132a229439389ae914b093c49d881ba0be206a450c7150d8a254a127c953049e246c31f88a1006200cc01786c50e2a215c3fb879909d21a7c16f88ae849f1ca44d4866b0066002c12786412276222a127c9530d8a1ca44d4866b0066002c89c8227114200b4018802f0e2a216442b88510f0e1fdc261824f09d2323c445869f12d244fc87b94a9085d228e01880330d86173a450c367115d206e94888cc801f003c40d4533801e14ca44ec00f2879226e007954c8d1b003c3464899801e2c622e5c00f0b95225e007947a8757003c1d54895801e53ba449c00f23b9177600785dc8a63003c2984891801e4e32447c00f270522360079384910f003c8cc4885801e4c0a269c00f09a5220e00792528693003c1a44881801e477a43fc00f23cd218600788608573003c15c441d801e107243dc00f231d135e00784d68053003c0144085801e0212027c3f1009d21de35886ad0d4e542a43ad4210e39140e377850290e7032c14d403d842200f23bec6410ef90176114805c90df237c452485b83be5522153c64b054d180e04c8602899f12442674853891a33da162c5c3058920e633391be8d7f1afc94547cb8d9a1f2a418c0e128a110861f88988813b108404e46f5870a1bd2002c0410009205e1c182a903ea0a2a405c22b28b913ee1ae84fa8f970afca9c47c18d9a4a723dacb5100151e3e31a94b48f070bfc2ae4781a59e52ca3bfc361141d0c6618c831102064faa3adc6cd24d51d1e00781650c46107ca6547438e52264a39fc72d00c51cf6026804909a21bbc28e470d809a012426887808d7b3d6c22d8f5c8d73064c0c78df68d23013402390091c42116c8014603801e) (q (ReplayFast.packedGroup 6 0x187c30c83812312476c1cf93a5060202fc8d0861691570cd44558b9703a2043c2328ee0919f0a5c0c183810735060e367834b22464864a90802b119e29fc58a88ab169a2e5c1149335014e043c3dd87b90f7a1e1c3cc876d049a1f2c8e68182919f1b3c2b2834b2246486446b84dd0e62233a46bc73114e5233e5848b8b0ffb043c31842cba69a0d440f386af05961ff497e9364919b132ca588c8e919743e49918edb1d0e05b474f48c98e62277a462c731140d230e39889d08ffb0d8c0ea87fd1efa4e5c0b492f91f81230626e88bf949e22f63988a5091771cc457d48b786961b3c90c802b09ba272a459c17b02f23a92451c4ad094e0212380d3910e0209041238d968e031c046c44609a33e3bb22f1c5e31af63f940bd8e9c8bc718240bb85e29117167c2ce90d88ee7540c57a434b8d9e15941ba888b0e3a22cc3b995250c3e0d2c35a86af0c3a1eac15588a30c2d22d66d58ee102ea3faa3b9c5650ef254841bd877291670dd41ce80e911630704457c1590e1d1dce1be8772915b428c77084df215d22ae1ad836314fd229e12388a58b8e0d6a451d3990e0e48bc93e802885df0bbc4f948a187824b5458643c187822b742498ad691171594445489f83523c1a446c88d0cfa19e47db488d9f1a19dc7c8488b86ea0e6c1cf86cf0e3a4e9406e9522911319e483d47e18e622bd23d5c61f0c3248a23b9c11d0e622a422f8c1d51ac617ec376842e8bd7213c0f482a90519137626e88630ee6137443287f70bd61a7c34982bb057a472c54692b70a4643ec56c45ebaa4200ac2f587ab13f117ae26e85eb0be21f843988b428fc313742f8886723d617ec444836d22461f82444c4dd0be21cc456e45f1aa422b8c1b685f110e31abc8c945f1a2462d3487286cf06c6499a2f5c4dd10ca1e94a9086cf0dda206c2f88ae306da173c38e8a9f0c3247a42f5831b03d60bca40dc6ed0d9e1934a6e45f18be21f863988b408be31bb426e88650f4a4394367926706aa1c748f791e90c320c6c2f581eb05e61cc454d42f38dca0bca2bcc5f117cd07260e485da89bb1f44a9084dd06ae4cd43dd87b90f0e1fdc3cc8579168a197c3f08b4110361bbc4c38b369037193415f86cf10362cb2408c6ed27a915e6a908731266a1ee43cc87f716620d5c15f86cf021e1f2caaa875b0636073c0ea8b3b169a1bbc326881089bb1f44a90802b0d9e137441d836d0e3a448c30f92870e622d340e88b3106c6043c2bc87fd0592079a41dc73115c5173e367836d0b9d13763e895210d9e2d1456e865f06da1c7430f936f15361b94392856d122e1b3c44b91d1165a0d8c087857d1db22cdc1a386ef09b9206e08787cb2aaa0c6c0e788118e16176c29183b306391f4601589f9005654843d5c73113f91e161c3870e8ef705840be47738f6e4cfa3a9c57716cd18ee7ee8fc305aa3a7219bc6cb057e18ec86f83bb103e4d9c2618615066d0b36012802705991d1e0ba8da08e6704fc0a38efa8deb3c4c0c68e0c8d83199c392914d03f21b9455946979fee3d4c0c28faa8c63029c27d4611951a0af451f44c994820af454742838506490c316435b86b627bc1c0861086b70d6c50d84c90e622892264c35b14361caca908a2886b71a5c264835b13a513263188727144e1844264838313c113263088375099118c651285650e5228a2308c6310c221de437a46318d8227bc1bd816114521cac50d8a0913a609d43184717a04641fc16a8ed88deb289c37a8a270e5e159450d46c18c221b04513871714521cac3948a1b0ee6289238bc6c1144e1de430846098c123b62360c6c106da1bd63938a288d8343bc308c9e10c22289c006872d0e4e27bc5128a2906da1c5a308c611144a1cc43948a1b0d2f15945144611aa4228a43958a1b271647044f0952114522824362831b13a60af4308810f25d618fc318c56313f518464e9952106ce28a2307c4bb0972223a264ca090582548451486e511121b14307856d1442447450984c90ac622344e989fb0ac2057c13a460f8d8a0b04372860f10c61c9430886052a29183e36282c12a3917ee2f892c48bcb3b8416a902a8bc73a740bc8d388bc30f5c1c094528b9f1ccc9b74579a50e0d442ab8ee089ff46841e744fd8ce208d41c281ff25e61bd4a268093052913a60408c9689cf088c1108262893b02442fd44798c3a188c221809128f110de11a92f3070a02943a344338b7a1b4435b405f842a017a214c23507020a4220bc83f10c50f8e37686d10e110bbe1b18a4685bb1cac5d3424f86da291a0fcc66315f107b63f987970d9a043c3e5936309c902360fc91f280b3029c3ee8787085210c202bc4170761015607384c080a702340b340318d920ef2000c053049e15940008031134a1b84331805712ee01544af84cb0a461b448f788d90afa047c89384f680ab093c2b2803100a600044d2805712ee198c37086d123de1c3c46c831b11760af41be811f23ae13da018c053049e000402c803100aa07b402b84790e5215f44b641ed83da15f44f8893083db14ec2be893080ab093c000805300b200c402a87292a3624f202ac053049e000402c80310da211e40f685630e521b14019800b005e247c2c182dd0fee10cc18e896d0a461bbc02a932328b63bc216ec8572aa222c20f6c053049e000402c803108f21ca44ab40319272253c2dd86e10cc6) (ReplayFast.packedGroup 6 0x3a721d3c19b1e510d0e32f9190867b0cf45038a5f155604845c5433d8e62282c5318aaf172e04861bc805c80db01b4018836d02425484162cafb049715943f041218496048416282cb86f60a5a162c24b04520484036803106aa5484367837b21fe1eec3c3824d0aca297c5c7805d1716193402cc67d00b1092e03695210056092c2b28a06852f05840db84e083071cc452f41218aca04842b3806d00620db426e837b15b10606024804b061d0486090806d2a420b2a090c06d024215a452f4121949a01b60c095210ace01b445e806d0302159c09086ef0062548401586cf030643e419e83bb058a0d0c12780a7052e10c487b85872872164c6df42978fae130c14b43438e620602162c58b097a0b1424b80a7077610c41d387db0cf22b82162c58b097a0eec005824f14ae029c114848f160e36ec32d80b50e3602420c1c18100da162c2b381210dde00c41b6952100561b3c2de864d0baa4c8c26894af03064adc1628523288647b4010842307661e0405a90f70ac212f42b683bd14ae123c1a143bd892e0d0e05384311ad234f43ee816906850cf60c0806d2a422362036c03106aa060403682bf024208a408781c880db043c0c0806d024200c41b69521067a06042b3803106da548441d433da24a1cc458a406d8302162c2b386ef00620db4a90802b0d9e16f432685d526461344a578183256e0b14291806d288647b4010949b0766225487b831d0ada141c45084bd0fee39cc7458819030a16820c0c56702421bbc018836d2a4200ac36781810aca2b745218b0d2a06029c08785bd0c9a175499184d1295e060c16294430042526c05a90f70782262a0c0c56503010aee3cb84c30679060601881810ace293c09085cf0c6e08a437783552a421b3c3178a730b721b241dd800b295e0aec32e917b21ee29d40af9501077919765278a552956198441b462f89a200c40c088a90b9e159c09086ef06da00ac367864d0baa206c2198a750306197416294430dc20084211949b09ae15b488b4181821e0afc09082290ace00c41aa8161067a1ef43b68181014e0dec26e45cf8ace0484a908a770ffa2d121a5c2bd15210cde9db870a839306dc0b093dd067904862b385cf069604840878779005607241ad86ef00620d54a9086cf21f21f441dd800b264618bc50f89df06f23b941c48ec30cf219f419b462f86961bbc0e486cf21f204843e8810f00560d6c2e787792a421cc44f1837900621b3c1dd800b26461f4c77245cf869600c41b6802b13da548439889f286971b3c8f842cd8ace27a20e4c03106da548401581c913e6159439889ec8393159c0e485650fa1072640d864d0dde17542de812100620db4a90802b0d9e159426894af03064adc162852323da510c1d9801b00421e0487b88950ada043c18e87f90fe61f7487281c90e6228ac1bd81f88393287c3c78a0083070b34a2183c70391048601581210aca2742090c02b2a421cc44ea40318aca00c401581212a42230c4ea41218306048401895210056092e3988a0a8307048401580310d9e54840c182bd23de1cc44f141838306043c2b28031116e00ac891835b0776048436585b92a421cc450a86e31199060e08786cf0aca00c445b802b22460d6c1dd81210e3a186c90c95210dde43e49918edb06b21cc44f981d108ca3bc2090c02b224600c41ad86cb0b721b3c2b288b706961c7430f861b243254845038a1f0776043c0c187730b9e4a1c4ef82bd0dca048487c8ee51db6233450894af068e43dc4658e87097a280497c8173092234f20c1ca07021e0d6c36585b9057e0d6409090f926463b6a090c6d70dde233450840318d9e15941a59123243200ac0c1803102421374125805d0ee5092e0c1812106961b3c2b2921909ba00c4a90805d224a22ea090c6cf0aca4864a9088bf049600c40c186cf06961c7490c95210056159409083a98e62290a090c0a70b72159430e861922460d741d4812107761cc436d43a986ba08a432f862f0ada1a641d485870e6229a4371911687531cc452a4121824212f41d48da70e6252aa1d4d43928d60ea482c867d214104860908da50eef4bbc82d851482430484a7183ce849700c40c186cf0aca0d2c38e862f2a4200ac523824b14c633542bb87770d9208a42dc869914ae07e44d5843d22f628e453684cb08211dde43187b7052f54bc0f7d1ef147100c636785650e3a00c414b81ee849729dc8928b8e83df0e0446b839a80631b3c2b2834b2432548446081830d9e0d2c38e862f0c3e448c90c9521005600c40f7928704960b2e3988a628497029c19a824b039e1cc40e88465220e02d46a087010c1236ac0bb83911b0100c62e781830b721b3c2b2834b0e3a187c30e861922464864a90802b03de28dc36d88a914ee1b9436483bb014e197c16587db0fae1f2487280310e4a29d42b686ed112e43e48f494391b5e0e346c942cb8cbe029c454918d0862295424682cb0ada155c2c3872506a229a443282bb2a6d0b2e44b84810a2a50e40908d9304f236ba125c0a725c2209441387df0f161ddc30a824a83df07541b180a7059650e46c791f5269d060e367856506961c7430f9123243254840158183250e233c46d84dd115607bc5c548ab830600aca9086cf22461c7430f92870aca236c39888aa91b729cc46cc73114fd233e0c186cf0aca1c7414b88cf11af)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x168609e85a08c5f373473c818d1cc5184e951829a8c2319f485645fb809a101404245f19c12176e0c68f0e8bab090c1ad45cf807e37c22e6c0cb01a2346a2e2c195031a3d8a2dcc195031a39da2dac18d1aad16860a081351e4d164609b81451ce915e60c681931cdd15be6f080871a8513ee0c78dd689c319f46e244dd8e621cfa266c67d1df1132632891ec892f466c15693a489271cc44db44898c36189c22a4485890a122410a820720851226242903904164152242c209042e084c81f443185a60b5c80e4411899a2e3a1f1c2cd02f2210a1d4c3f3092e124c593436f8cf23c5219ec6791c1d0bee70b8f6d03323c72179c17102e634b2166cd7909110b167848f6f031a380a15dc2bb033e06240cd8de48577157c0c381851bd9016615b8059030a062c6fb42b7856e01642c842b79bf63bfc0d38f7884a734746e8816f1bf9093e30784b90976218430b82b70741093611585bd0ca218b2125d4e11109003e023800e83df094c0f6c1c703c1076e0a08145028e3a620c1c6270c421212036d35926fd0176338946680b3061c2da40319bfa3da40c68f02805715940ed803106da01740158567030601640f786cd021e01b4398877307c610bc2dd864d0dc61de41a588cd076647b2036c03106da076c03685a10305076e2b281ef057e0164366818300ba00ac367865f0496132c371873103b6093c3a8884110ca09340f6424f8b7216ec1ad83e31439093637884f713bd076e0c1865f03b6092e0f78059021e01b4015824b049a159c17d84fa849b1cc40c1424b830601b401584e083df15940c1802b00620db4036865f07521cc44e881db14d101660c1806d00620db40158059148229740f789ce80b3060c02c836e82434cfc878898680b301640c186cf024247bc018836d00da2bcc32f83550d9e2a3c26484f710ce43948f585f08243159c02e818300b200c48f486ed0de208a40ea8355024217ec2bc882709ba1e2c8794121955a04845974059830600c41b6824b0056060c3bc833d00620d5436785670e6215945558b2d17160de4326805883df197c0edc6e30afa445a0c1d5210d9e060c0ed91ef155d076e0c195210d9e07bca90824d0d9a076c15f818300ba01b43bc8ab5158e1b8c26583e3159a15942dd8abf0c2220f2126c1832a4200ac36791ef0b8a159c8c141db830600c41b695210d9e47bc54a418380ba01b4018836d06aa548401586cf24d2060c57d824f160627cc372810f0d9a132c0ed842f0b761d443cb87f32aaa073c0ea8b150c9a528c2ed41838062548402e806d06aa00ac0c18a6313aa29b41bc82292386132c3df886b049a2a0c1f192c314fe16e4208424d83f215bc2b28a76830700c41b6952124d20174036835500561b3c0c1824d142a0aec08783790f721efc3fb879910d655540e781d5176619341f185db176e0ecc0fc831d0b1e15945d5424d8dd600aca90803106aa01b402e836d24d2060c26586cd06f21a7443181db0b9a15944d541db8dda47a20c1c6cf1416470c3df84c310d6060c5ce86ed07c6499c5cb41838b9a2e1a02ec06d00620d54a90802b06360cb4162805d03060b04166824d13aa29b41bc86e50452470c26587bb0f721efc3c387a510d615942b382f314ee2944292856f21e62f2c0fc81da859b0b14015952100620d54036831b065a01740c18b871416470c1bc87bf10d615941668b8f135615bc0fc424d8f961e5c261824d0577470c50a424d8d9a0b0426586eb0575060e5578ab514721f2c3ce87fb0eb6159455f405d858a00c4196831b00da0d54015805d030609342188565119110c6218856509c31cc45084431857e1b3426586eb05761e5c3e542bb89861d443099172849b060c01585651185060e162822900ba00c4196831b06aa060c12687cb057e0aea126c5650e6228da0c1c2c500ba0c6c036865f0e6254bc3dc87bf0f3221ac3e5856509ee29a202ec2c5065a01741bc85650e622aaa02ec36f058a00c438d83550d9e15942b3843103060166114933500ba1eec3c3824d0e6201645c5436f80560cf62b288c485c33a147b781751ac90b36018802b00da0cb438d82cd058a54842b28567067a10c2166c6cf05c10b16018836d2a420b3416242e1902249cc875866f22790b36018836d2a4213841708427059a0cb418d806d00620db41aa95210d9a0dbc58a8a95160649a440d86e509961f04350842e86df01b4018836d06de16862b285d486df0b3401893b707260e1c196831b06da0d541b785650b410b86a90803106da01b419682e1059a0c6c1aa85cf152a2c0c9348ae30f8215a43ce8b0d0c231fec3ad45cf80da00c41b685cf15b615a42eac7311601173e01893b707260e1c196831b06da0d541b786110ad21686398834a86df1b8c265810f0d9a1f043cb87ef0ea21cc42dd8c3b186610bc391867d0bda312c62185a516110b36196806d00620db4a90802b06de0b34170ca3f148e15a41d442cd80565484018835506da01b418d832d06de0cbc2e281e90d9216e49db8393059a2a5458192690dca132ca8742cd8d92043c16681d51d520b8433c8ac10f350dbe2d089eb13e6276c4e484cb0dc60af41b745a1a24a138652387310aca290a1b7c6c90b722f2c3a88523103e0dbc86f44dd80620db456c8379153110c626e8a4c878319f4930434b857e0d2a1dec16f02d6) (ReplayFast.packedGroup 6 0x11a441883450a421a9c442433d85ae1b5c0c8855711110b5e33a833d0cba0b5c33c8031125620da16bc2d71256235a1b7c6791b050cf629f867512520f8c1b78185031a0cf43c080e1125611d4263879d08920a0a1b7c67507c60dbc0c3867911b50f8e018892b07c5236e16b892b1bf11b5e36b88da925b038c3f5492b88e61e02494c65d111a1dcc0c5850711110eae1d583128d6b3ed40c490c086331ad418c49278f66522a23ec13d08f901660af805890e7081c43941838306121a492c1510ebd164609e8590924708ac543417f81a605fa02fc0d900bd248636392ea923f3acc1218d40923b38bc6f3819b1bf9246e3988729172524661a083a08a071cc467642f98e0a150428182f92921245e9ba94909227244c835425581220952489d28d1f9d243e20788ed81d6131242dc85b00c51e0607088ec890f189c310848685e71e0417948ff9af6090c7e1425584aa44ba444d169111243722fbc5f711fd24362e085bf0c4e1884a7d49098c32187c1464907909e49b418848d99a5623646b04903805e459a480d101059e0d3a47fcb53169d23f67f182d51d4d23eea998b1091f319f48b486c9034e3cea47ac1a711c91fbe8078e2308be40122e2c0cf0cf21714a4f42d78fde0b5a1b7c36f1e051a7672e8f5f03323eda2e6d0a5085a36b2059c1750165033e34e80ce818f1734063469d8d3a520c79c48c1918205ac0b48d34907b1f5c33e80768faf20f474587d71ee920f641e87d702d634f241ec83d1d411e6e2fe86790f3520de1f1949285a70b4c41b48f391e2197246dc8db1e6d23c606481750999239e33b867d20c52356164802884ab195c12a862c80ef01dc7b348cb8cba2234465816911a90b4e1698ebd05a23aa246ed205179d236616a8d5a8b9b03542e647c9808e4d5c04587c884d3195c13445db91b223740c385da91bb38240c28df2919b23347878e09034a3e9a466c8dd119a37ca46ec19f03323d3a46bce231ef6066479547738cba22340c287730daf19f436b47738cba1dcc33c88d689c305b40b48ee28193032433c84e091b719e47af454f80de01ac2a7457987120aea23dc47b04e513362bc867909990986058826101211f4679087d1030e06146f745f18062239c46d88dd0be12206440837291d7096ca3548d791ae2232474c02b0ad5239e33e803091cb38d433c8e5c91c319f471748dd830e061433e8df291b719f446c40318062236c0c381851bcd236e70981991e3107c606f81f091b33c9470e81991ee9235e0c28f5e91ab15e433d84cc919f4f9c62248cb911a197446581690cf23be2466c19b1c91214e9d888530cf2332a465cf8d1d8a05a47ea465da016197245bc8b71f5a06147aa48c99fe63c940cd8f748f371e6c4648d3302f23afa3cdcfcd1aea05ec74b45c58b8a1e6c6fc48c982ea05dc6c740a18c3e0282461c291274a028245fd23f0ac117f645f85fc917b22f44648e9080ef230c03b816b1a6523260ba8d6e918b3e8c771816f1b591f5e0b481751ad108ee11d80288f931acc35887d685af3cac807819d1ef50b4e41b82d705a640422e7c0410b9d1e6e0c88e608ef301140208f228a9b01f403c854c87c71f240c881851f1d0bce3bc879b2022084482a42cd87c60b341798d591cf1230e03b8e7e918335840ba8e80917f51bc6d681751dc522f60b4816b1a8522ee5d68bf117b62fac0b48bee916f06240c78f1483074f040c148aba0f638d40d38f369153007c0f2426b8c3618a413548a19dba05a47ce48958c3a495a445c61929e117f67f68ea702f6360a2fbc5fd0bee2d2a442c1072a0d21ee7538d8302de3dea421c40907d5094612888d4907b05bc6be483b84524f920e3c1c703cd20de809905305aa3afa413cf3d20fe0bc482048258c3a52e240dcfa72182068472443a98752018a2c2c5851d263a641688e9a9023206c4088edd05aa409a40dc81105a60b447584039807240b231dc63b244e06ac8fe8e1090332914a398bd89023407c76882d721011ff60228043007e38aa3fdc02f006600b469d478ba7424cb43c545cf808a173a3fcc7f90312061479a47f99f12063c78147798f361de23f9c18f1dd91fbe3f7818503163d8a3f7cf1503223eea3f0cb5517a60d6a3efc00b04c62fdc6628cd1114e327a3edce231e5606947fc42c585ce0bc47e342bb858a0aea350c6a11c391f5e084887a8fa7066c7b647d19c0a0634785455f832a378a15dc55f057637ec0d28efe8f970b9478b47c99e06062c79c479d830a063c0c88faa8f37085410682130f0240821fbc3f720ea0fc483c43f787fa0fdc83747798f021de23c5c5c30d6d1e0610193a309091de610782172031086e025821b010916162c282d305aa3f023b9cfd51f1a061479b47518ea23e240d28f028ea3067c0cc8f348db7165c445462f8db618ba23ec1db08f91d0e788818f1f511cfe39887428e3735a46d9819f1a4504d609f813d026a3c6a36dc6db030e06146e546db9cca06646e742c585760b140c9818f1bc51b5e33b8f3a8d9338d433b8e388193366433b8d94818f032470980c71ae91a8679281a720111a760c681911c6d198602380db010919767ea86771fb115e676486771d8913ee2bc84fb1b95033e7098f19034e3f5a064c0cf0192347232dc65b0e5a271a32dc67511bd03be05f80ee8c6f3a8474581871bb5)) (q (ReplayFast.packedGroup 6 0x1aa418a48d7827605040a38e6a889b20c4010844c918f231c08f894a8b93235c0c485c891af3eac0c98e0c8f9b1f343ce8f13032e3c22455c633253122162cc858f201120de0ce81a31e3d1fce294852516651fbe7b5819f1fb91f563ea8189030a3d3a3eacfa7031e3c3a3e6c189030a3d4a3e1c187030a37aa3a1d27b0e851f063e08fa9030e392a3e0c1890326382a3cbc5b91bbd1e0611794da8b6b36042da8d248ef739347a9818d1fed1046031872d08211d663ac836706d227423b7c8fb06c20d9c521476d8c72533a3b3c37b2a4d1d66511836314f50f0e37883c28387480c0e1913086cb29ec3948a7686bf0d7c3ac836523c50d7e53d8a4306be27423acca2306ae2c423aac91b171d1d4609d81471e351bd60a181371e810e9e1d38f788d931cac3978bbe8d3f389c796818d1f890bbe66a82ee8d3b106420f84bc8d330dec4fb469582723c9a320c6c50d861b1c53044af89ba4afa17ec23507020bf218ec641063912a625484af111d190e1bd837d152d0cae1958329010917fe1b489c8896f1c9c03144b3896e12cc04245df810242aa116c22d005115e6776908b05aa40c22b7ce21034a3ca22afcfab1dda05bc6db44a5894a3a946c0816f1ef113966e18ef702de3ed2252c4a51d1e05ac6a044a582ea05a46b6423b8212261411d835285bb1cbc16e44858c42186c341447581c2177a234c66d0d09117e7828dff031a3daa22bc7f31ced1056207868a867b1f2446e407180e20ab419e43d9808e0134241433d809e0f644c1833d00e10f6629f854100e20f6415c80470e1a0e5c2ab80490af10f6601580710a8214fc02783d911050fde47f8fce87731874311868880e300ac038856a815b4b8c90a835a80e301c40564317862e545418ec63906b506e600f952a815b23a402783550a4602b41b592fd03721cac53b8b8f143e1b1c941810f10ae1fdc3cc831d09ca0ecc34f9555039e117c96e4379857a1f020dcc36b00561bbc0278bd115122e94517810f03720e2c1ca90b9125a15dc0e9837d15a60f0c4838507123e3b1a0e9c4651dd906e60158ba5021e2f440db857708ca3a92056c04f06aa02b40dc92c103624af4950810f02c205f20dcc0ad009e4b0402780ad2542013c05692bd06aa0afc0dc83a106360cb43958abf021e1f041bc89210f2e182c8a841b9870e0dd402780ad257a1bbc1aa872b0e121b445e18457242902b6015804f06aa2f445448ba5015a06c4087802b164206e43de876d0ef506e60158b2107ee4cfa056c02b174a2a240878b21057e26fc1b9823d25fa1bbc29f83550a4606e41d0831b065a185c3e08415015a1e5c74e8d39098605ac19c41b9821e1b3415f802b137226f41aa838708d21c243dc86d10fee1e645ee831d05be0ee40e985c711fa06e4764446986ea4cfa22fc64f257105f615f817d0ece1dbc261885d168d115ea9a88508843199c3218229266a1a643df869524911056590837915a50fde1bd8b2087c7260c1ecc72b137d0f5667d8c9a877f087c93643a5a47e09ca027c04f06df00ac26e41f1808e07c219ec53f0679013e027853f09b9013e1b7804e84f71cc43948b7684e309c413d862c86df137439f833d8a82220a0f9c1a11c31013e027867510a6103c0f9802b0aa2159c27441f3809e214c19e836f09ba103c35586b10d4a1504384856b0aae0cbc29081f3161d0dbe35284dd23de50ba19ec33d0cea013c42994fd125643dc48788dc867b013c35586b10d661a94283914e85f33e9c6d9816f1dd10b5e3a8891c856f0adc703818d1e190ade0c381851be1016602c82b70dea06442af42998ace0dca108c415247d02ce0b480b283e7129439f8084809f013c26e40a982de2232027c541009e20b402780a903e6141c44482110d920e2c0d5906d0cee419a108c6790cfa23940d5838b218507ce36b804f015203540f986c90aae066444641f3809e02a406a86790cfa155c34e40d58dae222406a88ab0cee23e206ac67d11e902a62a081f2809f150429f84ed05ae141c28480a911d24bf433a865d142e138c2138449087611148f68ffb01aa031c1088fd91d2e3f5c7e98fd11c260e9422f83d523ee1f343e383bf021a17fc027421186de19e48028fff1c461fbc21087c30eb24c1206ac65d0cea1e04007847508ae03547ec8fd31fa211a41d284210f9a1f1c9b68fbd04a2071a06ac20309c60dbc06886791d4e40147ff91f7021a013a054c8e90cea14fc19e8a1705ae142428392fd09da109c224844523da1fec05483f701aa0a6406382f907c61214108907d032a38e2108c21107b1121609e81431d790f66022874900ce1f1c3ea83d887c741cc0ca8e308423084410b848522a6404214cc6750f0211d417c82830741035683b8195032e38cc1f1906481531fec28485070a8214fc33a84ed01aa19e441b88d7110a236c2b780a90ade05d42bf8efc81530354210804f0f9a0a643aa80a88adf37240ca8d26815302a40ba856e91b7434c0ca8e52910b1e04007847508ae080c027888491af04f40a182f91dad22168698283032e42da41bd0d7032a065c72c83e32179013e022804e87c71e0423a828287b30e9499c83d8867b0b5c28392fd111224a40ca819711e24d5c59288e111c90b5e377867505ae0cf41f1865c867b0b5c3778675067a0f8e47485570b8a11243c084750126) (q (ReplayFast.packedGroup 6 0x15ca3a8c3a32a7a1d3e1b9856712f919be325866d16b6241c49145e78bce19bc0b681771cfd1bd626f91f6847347449f0874f144a1bd408c875109d208e42d0c3f30e5e16823a8c0790102191c25f46f58e9e15aa34ac7510dea1a547ef4a218426083480d49e19b4e05ac7ce474f8e9e159c257474fa43a16244f0911927c2045c08c92fd0ace0e8c01280fb01020dcc51094590daa1d3a513c1b705f5289651284af29ea0192512c567022e4f4408c4a2187ce162428e86ab29b1287647085991199286e07494f8942b0e441c482cc94271cc43b34a1185ae19f44664a0b81520332504cc9518fa05ac6034a0181c6548a4fec493082127ee1b884ae93ef007408b4907849a213a24ec49d120d239e47390ad0cf241724f8d2c70caa1f1404849ef91be2d5a4cdceed02ea3fda24cc3ff238e266a22dc45b0931105620a855093db1bec43d4205a24608124d1cda11f3205bc76a44318862268a4d2c5692871209e88c91d125fa046404086f28e7f0ea440841cb8396209c7a282e920890f8e39f83e292731bf437d89a4908f211c2524401a74a100245ecd671d1205d47b946019272180243dc8bd10f527ae1f988df2a95278635386ad0d624c8a25fc68b0d0a19ac25f49dd8dde14dc28e49db82ea371a4ead4450db5167e3eb85990b3e18024e9c61f23fd273e6da9069048640ba4e5ce7102d23c32423c5970b1e180224ec49d02e605ec740449d9a6a05c46b041cb904e0b9c1728f2e838b072c0e240658232045c03c806481cf039c24e46f389a2146428d86f3108d0bc67358eb705e23b32218c43102ee521a3a3c7471da92296859902b21461c044524595828e04fc76f42078426081a2c6c5950b1a18024dcc03f24c126c628c851b0de60f9a2c8cdbf02ea3bc2201c5910805260e0ba8e6e91f7189c47d48a1914235ca478c6a30d4e146a200c22b0802099a2d0c1df171d100e2d088f1027639921fcc3f90806436c1fe90ca927324e469f816b1d1924e60ba81691ad522864508d3102d639f2450c17502d23572103c2071f0119be4d88f6888fb24e445043f987fe0fe2200d2af22b60a2a0edc47d03b610022ffc66f130617fa3a8c1450ea1230e4dc8f1c901f4d4446144019fbe04fc0a18ea287f30fe420090d088070fec20190ce89330ffc24c880f13352726020803f1bd5271e7f28f9b02d23b624e1cf9f1b5205bc76f49bb808600fc71448a191423f9a3e5c7cb1e351f3e73687cf1e0d26e673681751a9d10c6740816d1d310b462188eaf05a23b324dbcf9d1dba05bc6d349b38076090c9cb49b182e23a5a4d7c16d02f235a24ccc999210524e649c816d02ee3a2a49ccf7502e23a82270c93909c126a60878afc934f33f403147478e8e3f824d2cfdf1da605d46cf49a39f263b2c0b48fda934337540b48e008247046408b92fd0245266e1ff853493333b7c16a9028932f42bc27a8f4a932b3e84770816f1b55264e75f8d8f02de3e1a4c7c10f273d1b9e0ea8d8888831b9c220469b891e1a6a4c5c72b0e5e2a2a4c4ca8b06d2275a2ffc3610bfd26160bd90ae8cdf260c3378a4a93070d8c1ac836713ed2606398872b177925fe3958a88878b1b441e244f989e213e47a4497da0b623ac3454979814e2dd24aec95d05c125de16487230bc50046375801092df2d5c3968b5892db027c0ba92d304cd25a652d8363140525963388290801b27fc00689dc92c34ed48a6495f95722efa40cc81928ed257639184a48cdf0d641ae89d887bf19bc1ef85e883ef07dca33495b90fe1c1a35dc6c50d762bf219fc66d06e6192c1158b5b255e513c19f826692b328f40068a8a92af2e9c0068ab092ab2bc45c049538e4e2b924a8c7271679253e3938b6e929b0ae49054949a152429c2798f46928f2dfc3968b80928b0e7444083a092871b143618af68ba71bac2e940a5884a108c0528028927b19ac8cb493b80561042496c6fb0dfa4222460c8c1125924e649c816d02e23a9a49cce9102ee3dea270cfa309c23fb249acc75191524c63948b0c8c27084c309463386c218cc3628714925f1c0c1d045e5993231340ba8c08877b179484242e185c20ef46bd81691a7124b674c8d7702de3daa495c10f099922d66e18ef702ea4022164c8b5116636040bb8d408473223432e816b0191073611c82c9039924a67c78d9702de3b1a490d0c10cfa41aa2e6c5cd2159247e3578708923b175482b490f9f363b640b78da2920f366c765816f1f2509864838261016d241e22982548153133405480c891fb0d4c1b948fb8c3a188c20c946c8d2f3db40ce8f1c874f0e9c34b48f989e613c479143ab906e3dbc0d48efe830306041d548f5843a0cca478c5910b423a8a474c8e91d39122600583b309112326017802d1a6d1fce11081e08a531fcc29447d5810201e4262403b9a6e00ec6c2452b8faa2322294cb2b0a562cf2292c5290a561494537452994ba14a453248e99b9e067c73c47438e863ddc7fa819b1e4d238647088e91ea2066472548e98336067c6fa46db8db623a23e6c7cd11b6066c6fb424d849a08ac8ec46db8db62212474c6db201a164c80348e58e5e1cac51845d59dde408c2ea8da28fdf1fbc70a47c18f823fd43e08f77033e387a470ce0b1f5206947884273a4861a0413947cd833e236a1d3c7cd074d236e7268fab03323d4a18ac6f10e16) (ReplayFast.packedGroup 6 0x8e4021899d16da330211cc8530472002c01980670fe2127c46747c98b6e036c31086290c3623aca2786890aae214c1f993c311ba329c14747c780d601a40e0420d980208323c5c5b10fd5085e0058ca30b8e33aa105c78b042e082c65a478b99be08246604775a9b62502038c53b00e11c2600583b30d561ac42de86a50f1519861b9838906a504f609e82771a0d0cde135800b0b7a0cda2d5c59d19cd035e06b8c8701a22fc2207cbfd1a210a8e2e187f28473035c64980d9190d0766005803323f61d240308775195a32fc0ec8d10841b002c2de891112960eec4b341838472002a09dce51027505160a28d01192904f6022803f184504dea078b9e81b7490406d8159027a44cc31080db248204f435585bf0d4a42e43f580dd0e1247bc1c788d281b7490497e81370ea2036c4068934826f04dc0c185e501b618842df85c1248204f403894eb081e189c3a9848b008e038435586a50c2e1c220c1c9a9026f04f415a80db8f8e002c1d993fb248204f437c80330d561ac4314861b0b7e17042d5820d00e224fc29f85410ea224d42d480090a420f9c0c180db24ee1984151823d04064504a2589cb044204dc61b921b1966455a106c5ab248204f4486820d0ea61792106c5ab248204f410645aba48204f42d589a90d561a943849241027a155c49a83930f92060c2c447c98c4218a43e48ca725620a32106c90d26321d4c6148c99189a05a463f85a904191f1e97e92408b5701c42ab8934866f320c6458bf1114e326a15ac75d258e15ca09ec6ab0d621acc35285ab027a0ad49c9914e856b0cdc09e4145828e0514644413d8b5604f492085b10bca1aac310853b0b5e243430d87510d4a1a0c3848aed0726214a09ec9cd25fa04f201ec7750f8e00f2150ccaf0e46329209ec563027908360c68c66827b16fc2e089cd0a7653ac4d985a92796002435586210b5616bc48685b1001600cc1d986a5264a4a94a1c82b5047a214c576870927f632646678c4d041a04f415040f581ea15fc61449cd936627344fdc56329e527364d9880d0b5616da09dcc950276314a4e5c0430082315a106c215041a4f5c65849b38d4a1aac35986b10b56453a4d4c557117516ae35286ab0b461c2c9db85570b5626a449ac93518ea31ac0b88c2e93531a9435585a30e1649445fd43378d4a1aac19b45ab8b561a94355870b1352160c18083990c4218a462e49a98c4e1ac495949a180de01a4263405381fe014a09bc137191204e46294137826e050c62d4957a74a11a225ec473097912ce25989d28aab1cac3978ad487e3255c57f42f5888a15aa15bc7d107f60fc415b9000853f1e4c14f41dd905e0bd40ee40738aaa1acc2ab80730c5246a24bec97d05ce0b946a58f0102d63c5a4bec7d305d2362c7e4816b1f0515562ab8073231201cc1b68555095d25a632290ea90eb0ffc15045558aaa155c8c48072831f21d40cd818f1ed521d678d81891e091f4e78f8d5102d63c22332c6651f291de6022804113961de22aac07306da1554585856a88bf117c3e98e1503323c6a3e9c187030a37a23a8d3cd17e2322c0bd8c2e8e9f25a41b38369139919be07591368bbf177c33787d31e391bf67ee82e91f91172e00f8015003a08c42e546558cf232e2292c3c90dfe421a1e4c6fd0df6420a14cc557059901ce4fe82ad0a4a01cc50093b70a4a01cc2ab83c926e6195493b80b7225e00742ae82990ace17fc513885a8cab01cc1e493730a4a1d3c2aa822b0ea2159c32a80b104ca007c11088748ea312bc115864b27ea4d7a3a7c371095e14941b8875d0d150f2629285570ea215cc1e485250ea20e0c3a749239342385a3a7c74f073d1d463a8838313f60e7a483cbfb26ae0a2a3a8c52507061a2c2fc808f011646ca38ccf07031a3802337c18f03123c1a2efcfe51e8a06147cd452593fa01cc2929523071e03ac06e825e8a4b01cc9db8557059a1494a9083728a4b01cc9db8557117615549af44bf8df61bfc84643a988964eba11cc3f107f6340a039c9fd00e608e41d484bf18e64be225fc23900e60ea4a9e44159c7e3d140cc8f9a8753038c0e0806b234242e448385730bf2112c325801f003a023c9d785cb04ca16f40f242398472191c7a682390c8e01cc8d080eb0ace12fa14bc1991a4108e62ab807304720a5c24e83a90bfe10544db852501ba1fac4e185298dfe338a292c5ff132626dc06c849d0426232433a852518ca00fc2ca89c307fe4982292cdd51a3e05bc700441587520a5c2ab8073047215542ff882d02b2270c85c85ff1326127437f806311ca262c4d981e903da16f48d743a9a2fa0a5e039838b06e61554337427f8bbe20b2039c55713fa08e403988c1059a09fc2c383a906e6159c1d0854706ea180437f8063140a14a4292859d014e0a5c4d48d2c87530b341b883a9094615aa1d4c64b2a2501ce0398415075215ca20ac41500e709fc03984a3127a416a039c27f0cd601cc1d1940106e509fe2ab827e875327ec1d1427f847209fc38c84af0ace104425e87d70e5e0ea238cc27f0e32112c25e471984fe105611c83c99196168213fc3a1074608e43a885550d16248c32385670e32177c20a85df118215542c481db0c021bfc031859d070601dc45d86750cda0a0c31680c704fe2e4445082e91a8e144c1e4492391764d7c1b9475187461d44483c75d06e2)))) (q (q (ReplayFast.packedGroup 6 0x530a07ac6ad063103ce1b5878081db19c40fb40e584ae0efa06dc93f0495035e06c83c08117071c2f540839212202a032c37b024100f61b585e080171c9c59a4009801201a4035803d281a01940058009103a00f402680490b4e15a4106400b8016019601e87c70011002e01e800901b616cc242865b001500f6004803d00ca036c026804b00921aac35885bd0b7e24fc2a78c0112ea258c4b3896b0be6506c74a4065811600f62b280db0012013402486ab0d6200f449f80650b5e30044ba872712f50196004803d0d621aac49f806b00de036c922403d8012168c2d284850016036c32d400b903a036c02680490b7a16fc4b8899f135a48f466b40098016020c0048a1b01e603d4005808301ca002406d86290c361a9438e814301ae01949e1806302121dd401e40658c361a9438e814301da4f5c8a48109080e0192079c0db00160e4c07a80092786018c39882ad07e5019635586b10a2e036c031932f18021c9c5d7400b8c361a9409b871d0016019407a808301ca002406d86ab0c42186c342911902460c84600849300c61cb45d5406581ea020c072800901b6188430d868727de17d464d80f319d601940bc93a9181503ce00480db0c36188434380e501ea4fbc2fa8239070e03ca07ac08301ca002406d86ab0d62151ca02840922321482041c0f50c361a9438e813b072e020a07ac0830276002406d8399280e0e5c61c898b01e904ee30d86a502761c7409b413b8106002e072800901b6002c31085bd0c36170c09b92c70d0a0e2c0f382a101e6171c5e24137801204ea041c13d0ea204dc072813d0105050e310861b028504f609b813d028a20bc49a41458012188430d92c701ae050e341803c827b039409b86b30d4a1ac4355945f229d04de30d86210d0a002409b800b076616f42e182b502764b1c0f387e101ca002406d85e50b2e104209dc61b0c421a1401e41378c42186c34488530b8600f496385bd03ce16fc4d580db07e62f14397923d25ba32c2084c00b0b7a09ac19b85ab0b3a344460388a7195903d606d94071872269a072c0090115035e00482b48117036c039400f82b6003a032c0db282a500c2fa403d81b612ba004c58b007a16cc2d785a5011603b403280d709720acc8a482b9128205149e181490011035e01e80f500c9002606d800b006616fc004815316c20c848a5813d180247ec5dc94bf260d0196045803d055a0192045c03d01ca16cc2d785a50116035c355858b001600cc1d986a5276e44640a293c323a2048c179832103064f2c6008061141103d62b185af0b4a188431386b12232054c2b08321064644d42458a18811717e4045880d22320162072c03d0c42186c34280658b5e159406d88df0b7e16f4005886f1032103a01ec03d25fa0194310803d01b616f430d85bf0d4a039434180f50e3a042446f88188213188430d86830912036c0058d0d181610b407bc8df12dd03d62d185b101070e2404140f39842344a072c0650c4200f42d185b10c364d0c3a880e50b7a214c1d085c301e61c2410180f5258e079a07ac0db11be16fc2de848900160ecc57589ef103226f49e983bb076a326c6868c0b028605fa079c6290c36099c45d83410aca0dca072c38701071794391920680cb00f497e803d00ca020c2d88c2d1269020e032803d0b62188430d93430746036c42986a50e3a18a4359808305460764874835122ea0772041c03d00ca16c430d83a30c524fd2032c03d25fa18a4359806511d6517c12d83890ad223f2032c03d0c4216c430d934310a6020c1d080e500ca26948e240e581b616f42df92c704ba237c40c93b91511020e1c386210c52468c14840658d661a94358803d0b461aac8a7405b91be2bac43783bb12dd00f62b2803d0106498c01e85a700b6039431486b306a203cc03283910bfe04ea032c62101b616f430d868904724f5c1c787df10a6019415088df048228ba079c0e52635020e02d803d0b4e036c072931b010625041c8839901e630e407b40838c42036c30d868904720e3c09b405b80b6446431480f50d66016c2d483510d6200f40a586210d56169c30d85bf0b861704084946924ee0074243812b0a2e0f9c041868303c217fc0ecc0db0b7a085c575413b99d21c8c67041098c42036c0849425072204de079886e80b700f44fd803d0b4e03d402d8477054a0426314861b27ea08e207ac03d01cb0e541cb823880b71ac4355851b0d6616fc2e0810900b6121c1f68c0101ea036c4a78b70807b16dc2ab803c80cb122406d800b076616f42df8bd5042e33ac2fb8b4c807b0a5419e9119067a4ea409b90c90b16036c00580330d56188435985bd0c3616fc2e186a5001204ec13292ff01ca0f545b0914b13961a0c9e1820b0e92046408b80650102007411e80b103b2109c27683af19ae206453e803d06ce328a24fc08102310f5609b833d27520994310861b0d0616f42e192ff01b6002c1d985bf071a237c5758819116e2d52132c6290c3608e49eb826524ee237219ed225126a04de2db8557026e0a56242829501b616f4244911907aa1ed45754295935216da09bc6210c5204dc9db9119047249e45b0914b07120a5211cc0db0c42186c3448853120904de2db87c90aae18a4359813704b6198209bc427026e43242c580db00160ecc31085bd0c361a2442983f327864f5c19e8ca712e6) (ReplayFast.packedGroup 6 0x2b9420786c50efa0032056c4ab091a18fc05686670826103c09e831b0d1e1a4c36286bb1076283218dc63f027a1c5442c88510fba43948c5929113c902b65538b6315de1b148d8405f800212ac10684b5101a183c25c84bb0b4a086c1a480f306364edc847833f0a3223c4a2d89690e4e142c02f837914f202b4506437990ae1e642bf8aa716c60de452c408d89a212ac25c86f726f2146c1f381250119054e0a98001006a077625c84bb06562e8a0aec891236d054e2e38001006a12d425585a502ba4edc0a9880d041a1c9c0ee833f85920e1c1c982fd067d0d262ce867f0d020d220aec5c7000200d4255872702ba07762be81dc82bb000401a84b50b4a172400084b90b4a20342ad916123a2057416482b90b3a176e20783728b970c8437f8e3c8b930c8c13543498ab647442a38349101a25da141c2890505171e01a860f00011706191857f094900d62b180348b7b4c9c26885c321e900d601a88de84cf04944518225824a086c195888106e60e841288309044900d62de84d1000216941769327080e44642e08a19098201545cc807b006a45b409484870ac20b3425280230da21874315872903ca099c84a81d08b834c9c00082ed080e13442d285c08b8703fc8b6855d24b10c2e32886d50615170625690f508de185c92c916d102e228a2dec56311be00042de85a525761ca45768a19025e04741be832304d616fe0fb880d0f0a0b222dec8df0b5316a400045b78ac2490c02c40d78bc6035c16445ab803a4c4a106c0e12495054e1068153070e0b322c8c5911ff916a625684a7111d167648c83a28a9f0df40a440098012172a073c00901cd151e00494d284c30024130430b80120c2a139c00904e514fe00494c48a4b002458d45218012541a138c00904e1095600482548a2f0024953450f8012245a270c00928ad11ee004847a89b70024a64425180120942141c009050501b6004806c88f3002423c44bf80121d820a6c009029912c600484b0892700245854475801211d2181c0090605122e004882289130024a57448780125242242c009264511f6004917688ef00245f044578012536204dc0090135108e004933a88230024a53440f80124d7a048c0090121041e004810684fb002413e44098012143a201c00926b10c1e004830687f300249ab43f180124bc21d6c00907590fb6004884c87ab002431643cf80121ada189c65f0e5a447c56a408d811a224a10dc2c306fe0cac37b83a106220c4c092821a879305d469243c1a6d62f921dfcdd909b637721dac1751b6100062b180008767197c3318be286ef0ddca8b43af865a0a941d0420d82a6060c1068131025e007403c80c285472f941e98bbe8287513c0a1413d86c20da44fa40278042009c21184d681af06a44614001a9a2000202fc367131100062db80d700be160c2c0813d0ada0ecc00082a307e62e945908bbd16fe1b641bd86bf0cce1fd439242a38b0616041d9865f0e5a03dc4a38b23177e1e3c1bd916b130d056e333815a83cf2e9c5ac8bbf1516079c51842a1974e2efc56a8a8b0afa047c0878e76852b08d4a5e835280bf017c2db417f81fe443c9bc812a80bf237c000c0d702fe1604a2d855725760a8c066870f00024dec36882a1079a0f3c1c3802100fa51f4166400180121c3c37c8707029a1bb4201877905420a54000838d070e11f402f85e6827b16dc2ab858308ca04f412e43ab859a513c49140b7a872513c05a80b700b2007403c812a874b257c29383f0867b2c8c5ac863114610cde25f892d218d0c661e485252161050e0a182ba81af534406b42f385e6214487281f90d822d7a179c715242a1a4c4a193db16b9085e3cb948881bf002406f83a481af035c1798319042e16da191d1190232045c8e88079003a136487a80c300b1085e2ab85810b06119488c8119022e01e400e80c3042d0c6617980d7063216da190c321291a06540c88df486432a9480643198aae160c88c872901ee251c3b984910bb609e429542f381ae05fe9db870e81af035c15183f30b6e155c232817f070627aa0bfc2f3289e1f0437d84e111d605fc1d042f393da180215ac21524350ace20f8cf0854716dc2ab825c84eb426422e8e3e83ef00240fb426b82a61292132c57d03a229b45de8b8716760dec13a40d78b6e160406b425d9196097427088eb10f5035e2ab870f07f20cb49bd840304d6099487480cd052a0a841c3838d059a11f42f3944f042a27243e8803301ad0a86170944f05750a56270887b070e513c45b87da84d7155c2328265919609741c984e084bb19dc465847d11d61f5a127c69703160644783424b84ee0e8211cd4a107e5085e46f80f7128e176c333849102b504861d3812107561e74784420d874e0eac3ce81970fa504f62ab91190232045c03c801d01f6030c09e918907124b7a105caa914b60c7c5c042038012060c9ab84a505c215fc1be8aa883ef1dec9ab814883e7115c75241e7821e15f40538d4083bb15fc5b741d9832e0eaa0e3c2132435060e0c181c70346065c0d58dfa838f060c2e48f79033e38820c1c183038e07cc7b741c78316065470141838b923fda0bfd44f120e4d2415d415b977a2c840328a8882a7513c0a180588293266c6db4145801215649534143825e4f44098413d8be2119209dc15f0f9904de9c5824e8243062c41b41098a7e)) (q (ReplayFast.packedGroup 6 0x17e4004801d0e990bce239847485db1bbc38590e709350936131888b112a0932004c5f90ae6285c1d4864b00110a8635e8df684d706fc0de808484cf099c29d938b0069099e29d873c84cb0cb4024804b062908e6339867122a9023608f808c84631b6c0efc06303be080a116d22d09c1089e2d385a3000108962018130840708942b5822504062bd411a85250ea908961018af506da080c57a802b2326018c354872d1741080e1018a5e8417198c03242038416080c5c7420b86f653d450393350f7e217494195211725080e33a893b123500460088b3f0aca080a008c20b040600449c58950802300443938037167900463948b3b040624443938b3d2716004210dc2fd1e9a490c23e420b8e522cea101c203166e00ac3978b3c84072cfc3958b3683ef1cbc59141e7846208b20c5c18b1d4a373c0d08e788317062c6ef81871d1d062e0ca818b1b9907962d1803483bb19cc926417f849e3e847a581851fd50516077814511bd056e10e9032828b00d42d794d081df00d42a1854500220cb444188ee816f45e42204011806a168c00885450a860e04441889d073e24bc1d08705028900463948713027a00d42d18011019a14ec8a380b70242057c9c981f70ac6099205bc0350a76451c2d186ed0b5e03b4338887f016e0164a4d851528aa49d205bc671050a02fc2f7805f28a9004601a85450a86220c2b18713027a00d429d85af0b46451c02f840d29d602dc00890e90cba1b5c0c88888802314ec2d785a301de201400840ef819a19740cb888880234bf426480ef111203bc08e826b02be004431f86391699004637486410e2a46c417988571606132c00840ef8e522bb205bc15b016e1b4401a85a30e26017c20692fd06e60e8c19791ed0bb2186430f912b03c20a3c0dc80b9075502de09e80350a8614ec2d785a30e26017c206914706e60e8c1cf861727120dd40ad80b70ce61ddc077415b8e2617fa05bc71306e6056c05b88a482b705fc349894302c2056a0bfd2850e2a2144261817f0cba064436b41d9a72623ca0bfc11d141e07420adc6c50d86250c5c1896116b9054e354831082430e9c0ec8120827b00d42a285430b5e1a32092c41d2a8a00a2056d53d081e490c8da409f86ae1082008ca471606004458a408d8dbe4b5a02dc14d0e15015615f810f27bd00d62b28000801b252427c89968003158c00681e502a6049402a80010b4a016c25d84b9011a00042d2800d03ca054c092805500b612ec268809f0afe2d944aa83230416296c08780ad0ac2080c09e8034815b0c8c2bf880d041a0d24079908f0e9e523c3d9834109f5027e00085a5001a07940a9812500aa016c25d84d10646027c2b088fb0949027e406855b041a0b2417e85da80b7123450c805b0dee4de408c83d1080e1304070809f0db2251c39680f710de199c209846115121f9c08788671d4a377c0c9872480b7016c04fc57f128d016e50c80ad064645b409485ab0949015600085a5091a2d645c08055097612e404684130afe2b54372837d2522118c43180b90f6e0bf4591933f12b101565ac8b81082615fc33389c5174e27042468a1907e618d404f82e30dee4de408c8a8b07a2101ca2d86cd021e133c2608b9900aa164402d8d411d4a312c76387e50fc603141db80a7116606cc41987991462484c113865112d9027e31a84130afe199c18988670fba1f9c21a8461013e0f4428c817f0b81049600081530b4a00340f290f7101a107c26884ad094e056c0ee81e70dee0cac9bc81230a3611b409288a3044a24e42fe41e78956079c19a872d03a10776000815321ee203425581e5001a16940ee832305921cb44f58ad30682153a0f3c72d2a95056e00090f7101a134425684a70b4a2e9c0ad81e70dee0cac10d93790a362a2c23680ff024a043c290894506160cf20f3c4a715aa0df48bd8be50dc216ec5ac8ba721ee057c1918a8b0d9a043c15e81e7047203fc02f8b2302ce0f1c1ac933f01264f7c3dc8195077e210211cd2931462029c1c081d683cf14642379489032206546e5415b800243dc40685a502b6077600090f7101a107c26884ad094e169437b93790246146c23682670591056e25583f321ee2b54189837d10c61edc1918a8b0592052499f83411645054e2b1815303ca003400085a50542077450c832303ce08e40ae89470e5a056a11cc20d25b221bc396823906410a860a981e5001a00042d284a7095612b418d832b0646424c0f3c3f3177e2a2c32f8065164605741eb880d03cd054e2b180010b4a00340f282ed24760c8c1359161041a0c84150815307490bb600084ab03ca0034176831b8afa4aa45df42ed800212ac0f2800d0b4a0c8c1359161054221bc3968ad3177a08e47b041e5801a00042d2831b0ac64aec17684070c1e4c9c26885bd143213045cc8055090e45b4094807b0da2158401181e5104a17045b28b2914b62dec8928a0286374aec000860f000200342b185a50b52286409781192476054c13586430b7d054e91d826b101a0b241a081f703e60df4558810f14790236046821b00bd04f647d8387118102b626885190b6e101c10684c126e6172a02fd49b004d00d62b088fb059900360a98001006a12e425d85a509a200343798561223223ec4ae8a152a210036000803502a6183c2d2815f0ab6017ca4d808d0e4e12d40568b331542) (q (ReplayFast.packedGroup 6 0xfd47d8819f1ca9121e2438f9702de3b42243c8130f62084c1be832488d30be4201c67d09310b5e0ef802b060e0e5437780710a6e0e5c37c84ed11c214742b588d7084e0b5c22484690cdd0b5e16b88cd1422036424c430783be00ac8d090b904060c1c2b5840301c6280416284511202238424384ad09521d9a256d239212d100e20195230fd6121c48784a90ece52f41a644a9a97a4e1a243c02b090d100e01580e90806121e3b791010eb1100e487878923121d9a183c1df0056468485c8cd90bba038c074856b101e336407480e3018a468485c85dd0296077c01583070da20f2c012878911a10c1e283850d0dde1be40a684030a1e121c183849d0ede0b8c4dd88c9136e264c2ca89c307fe484a006c165001901260248034894f16cc01a4311861e443c188449b9dc2263c6d5448d9b8e261477d4421a71605121f1c53b00690b1e1ac903484db05c47f541378d4609b201bcf6f02e23a72005c00b0e521cb459a802b1665002e00595211661002e59a84a716620b1c0058ad9070204dca68400b858e2cc49c5800b006e2a62005c00b165e0b1c5988267165615f41bd81f910c61edc3bf8b34858f10d459a400b9662126c599800b0936191c24683e3037a108416343e387c619a425c8682891b123459944a78e4e2cca24dd521166a1cac101813da71604f2246c72f04050c5626885810ac216bc1dc41f5865a0dfc24681f5037e03a41cd8315257507d61e1848d10520cb40fa8cd900921c3a246c37f065a0e7495d8071078650ec979444787020a9421583f9049910862d78034801b003421041e5801a0792135c00d04d5089e006822683cf00340f34125801a049202fc00d00bd04f6006813c8003003400040ef801a03ba01ac00d00690576006815c828b00340a24027801a009a220c00d096510a6006895a87c700344a643d9801a12a2195c00d065508ee006823a878f00344404331801a228a09bc00d026d0c860068602858b003419842b9801a2272150c00d11350996006868c83bb003444c40bb801a225a055c00d11250216006853080df0034a1b406b801a2242034c00d110d013600684d2809700344414049801a21fa023c00d10c100f600682b88053003426b401b801a00a200cc00d0109005e0068616802b005416286fc802b1f2c78f400d802a012c006802b07c5003600a80730019005600a800d002e168c2b284bb04ca0f1a00bc557001900562d3800d802a005c00683d900d601a40238049038201648de880d0919005600b800d07b20134034801503ba02c48de80190b66123200cc00d07b2011c02485b300b1005e02680170092126c28c804b003225c42b284408033003400b83d90b66126c026804700920c8447c84f109e606546f84017809a012424d85190afa15dc4b1400d809a012424d8519009601ac034806f001a0704262801700321b6c4b140198af615c449b401780d201bc025800d098a01ac0e0804d0092126c28c84ad036e258c05d8936801b01ac0348017002a011c0248563016202ac00684a700b100362b1806f009601a426080ab099202ec48580150162126c00b80470092003409d842900323c4c6ab8167014e21f43d5803c8033126c0268047034a111a006c069099202ac00a85630162126c026804700920e2c006801902e6355c0cc8d248033132405580690722006c00c8015002e012c0378563098202ec47b838102ce3ed433e8f8e8177126c0268017002a011c02480bb054213d472b8199034a3ecc2638428899302ac037804b00d2158c260804d0092126c28c8017002a011c488893312e20a842488e5b033206947da9223098f0e040b340ab809a012424d8519015512d61a8838f2979126e24d806b00de154438685488937158c25a849a8977012c46f865b137d126e0358017022a126c00b80150092011c02c8167066a12ec03480b1009612342b2865b03a1126e023804b00d2013403784c70906126a25dc04b09760f642d789a0897712d400a8069016212ea24dc0690092011c02c80150162005ca16849b091912ee024804700b21c348de80ab091912d6034806b281912b6026804920063ca4806869123c9129e08a848c893715dc2bf8936891b005c00a8167008e01242da8217059205d41a0938e88db40344ed8efa88c7064470c44618aae249a1e3c049008e01642c08069002a006c03785a30ac646f41e380b10c5e1f4430080b309be231c6a3433f8e5e0cfa025c047055a012c33688e3051d1106394897a886b1cac1014429809a012485d8f5309ea4312210c10511aa059a20ec57f0827237c4a3440d95120d5c51743bf832a3752102c51f149205842068a81077e2a2c45c85650ace2994031807314a606dc02f83bb079a104c1aa835d13ae0dec2bb8faf1ffa42d485c94f307220812209c40d077e2a2c2b3851f11721594039805f079a2a045328a530776018c0db8a4906f615dc7fe90a3071642d2206c3bf151610342b38a52881b0efc54586d3081a4b244eb440d8a3e29241df8a8b059715941658062877f237c8c3919a83cb169c0f243b7834606747a243ab8ce610a21d4cfab07163de2048c09101390e9e06e94f8874b151c290418b80b244640c543799ef23e840bb81791d1e35b488c834987f2016219fc02b03bd0cf607f88d086370ffc0a3874a862b511403891148617) (ReplayFast.packedGroup 6 0xc0406e83df0031020e1f981d12125005e041822f04c60b6c1a780e3289653cc1c0939903964eb41e28016869f12d41a742dba312020c071822f28960d4416d4379a12622241f9435187ae055c110833285b70e040e54263a8ca020a0bdc22f297a0d42064c0c902f61332041c26305b608bc8a9826901050d36396820481070e040414217a91216e46e58191042d09b65de872b175503ee089922101f60d320c5c55b074905a61bc818b02d209b21dbc1e500e50ebe0398846873b498c089859c8737034438f94d68733191c41a402d805a3cfa1cbd38b00690e463728417223d00f62a18545007a16bc34541818656060218cc55300510c1e06f8058808f011c34542a983ea0cb4015838305d20aa2178c16100ab06dc02a42e9870602b216bc2d701960f6a16bce2d01a2347a168c2d12182163c85f42d18b32164c86242a986e6072a04dc9af13c1024604d809084e716b433742558b5e129a0fbc5430069072e1cd8039073905f613188a481b7098c48e404d809a036a09bc35902f900e6156803881d31cac0fb4039839600e40748399072204dc01582570382052c9c3821f8a06047209bc1cb0072087c01c8397095e448c0748399072207043f594f9029643bc09b830f0e3a4864968915304ee13a40ef807307ca095439f820484ab1ce41778318843f137493242078aaa12dc56141cb8396054412a41cb872e0e441cc837d040e072c1398185043e0a94936427387220e6401c80e9040a1fac19b42078732095c0e5c397232603a401c81c102961fac152837d072e0e641c8870f066e081c891839707320e4410285ff030a083c0e54207a3ea081a130ca430e56292a12bc6a9123d095601c9132841f0a94427420985e2082475c82e91cdd082617382e51cd1081e102818585a21c5a0a9c6a302a505e687488df0e5a08141ac8b228073159401c417382e63d2c7d0819b213905ce1db889f1f3500e615282ad05520e5c07480390bfe464c35486af08521e843968729040a0d8c518403981d21e2c1cb82a5055a0e641c8870f06320fcc10281730b66498c0bc9399007105e693181b9007314b401c4173837a04641528397072246242ff81730ac64be201cc8110cee00e20b9c90f03ca05b639189948287050c1b0840c828727cc1b48b208273127c179410d8dde01c438540d388e616b48d08474815f0cf4877950c814703fc3c1406f93f61d7a02dc05b00de06440ca8d5107f237b2037c77b07f236da02dcff71e3e35ec0d383f91c3100de8e88024805b422c0d38e3a804b00b49f0802d03be0ebc0128e85005a077c6b2817b1f360e5401b80dd116100de0128d65005a3a140bd8f9b072a077c4578025006e00b47428d6502f63e6c1ca829500b6468491581de806f077c016802b234242e488c92f7029623440e0806f021900b601281df0df23dbc0da81b3005a446474282e1006e00bc1fc89c71c06060c01f805b0ca6050c9bd812f02621f0420c845100fe01e4011801d1f4a098405784df07f645747c48207239100b67b781b3036a1be409082bb1e120fe46b282e1005a05e47cd93b70cca034c05183ef05e64bf429583ff0e85034e109820f04121fe47bf94c11f05028e0209157023e018497e8742804b095418382e1136a05cc01293b71fb90096183825505c20b5c4da82bb02e635ec051914303be1be40b685df030a00b478f804102c204e40128fc3041e034c8b183f72435034e15d91f904ee100a051c0d101a63f3c7f98273097a11cc22480de804b3c7c09c8d7b005a0aec17092fd0e86110401280d101463f3ca60825712fa277a012d1430082018427684f50232045c7f88081004a50aa220c21304123f3ca608fc8830b0b8435486af090905ce0c2816b1aa105b60b9816d1af5100e4be8a90860f09540ef802b05f2446497b814b11a20704086c4d501ba0434a7242f9a3421be420180dd29f20704a9187eb060e04cc2af82f305f2110402084691a7236746da802f02e20ffc48783971b22084c06c845b120511a6020802d02e605bc069890f1dd63b341cb83ff1d82484c109845b823e0182220ce6f02de3542201c29702de100c9f08e6e880706649f08dd6852f0a5c6a8425584aa077c1d7d0b923422804162870e84ab0fe41d78183057600dc02d812f0262271c0a1807f00f2008c00e80af0832114c3b28254875f26d449282ba860f0674737816f07f2354216bc9b5024253e406e829591b6094e12981a1033a37b2129ce03034e3c220bbc10f0405031614a876680b7031415d85070f8204340ef805b005605dc0c481931b9a080c2b584df08a238120bbc02b0576141c3e088e90406137c2b584511ee2067c70d405b818a077c08682bb0a0e1f04289817711d2016c101856b09be11447f7417782ee05a40c38dd682ef03140ef810d0576141c3e085131d0a05dc02dc6cf00b505de101856b09be11447d24037806e05b40bb8e84829b1fbc0c481931bfd043606282cd00e60b8401582bb0a0e04341b983af0ecd043611a83530d520534a5e40c5a17246840ef86f900560c1c0388395072e0b5c2888cd902961774071820309da15ac21380c5021a043c53d872914ee11048d9410d9dd63a340cf8ddc818b080c062810d028e3a046e9819f1d990316062840304a652540cf8f8b08b63e32201c0c508d2100c38d84870a6a))))) (q (q (q (ReplayFast.packedGroup 6 0x2e2b385650056018c005805506e2448c039801715fa2b9402f8b17036e0f341dd80c5127a212a062cae500c62bbc2478575219a09fc7fe40178056015403992c90d520dc4031854b2356212c15680f3002e17e44ea932480ab0154015820506c601cc031800b018a2bf4572805f021e44940db92e5162e1dac3b4864d0da6510c3ee87f7037244243ad8aef21ee2c12062c02b00e60814031836d220e02ec05a91d10aee126a02ac02b13fe283400589f506da448c1ad83bb00c615dc1028073021e441c05d80b523a20b2427f8ef0801700ac2b28063001600ac06283f3040a53d41ac802b141a05841bd8054818b162c1b7400b801600ac165400b8452002c1ae802b040a159415f810f0392018a052c0a50ac102463398090816302c456540ab81622b2c39580aa816300ac564872f01572aec05880ab158d02c6394872d159600ac56440ab8aca2b2c39384211591023e35a9008810329ac04988310a3101fe0ab800280f7032c0e340678cea1f52020c14b02a2010405c819f03320a5c0338d2880c30ffc030857b0fd901060a5804102a234a403d8d570346019c6a8407b82ae052c0208d4d037a345c0ac8d5502a234a40af808105e6354c0338d510a521664a5e93870189019e1c581711a9d01060af815702a206740cd807b00fe00e40208d9d07161272020c19b02b201046da838b011d01060cd814b02a2010468a8297071605c468f40418336057c0a5815702a20564055838b008234dc0698d3d0a521664015875902f61dba020c13300ce01040b88d8f01a603646d3406787fe05c40698da6808305c401780411b1e034c10986ff1b4e019c4818599102a047c08540ab82be034c6d985290b320be2047c15102b234fc0b88da880ff36dc0a88d41071605c46d5407b80fe0204135406f84a606a40d581a31bc50066716867d1c81000e047806f00060e3c01c8957072a01ec0558018814316b44164019876e0e541c78039049a000c03d8019014203ec0479263072a0e3c01c80b1037215943f980c881f70cc424140c9883a237c38086990c1102c603d8333072a43ba050c08f24c60e5401c882d015e168200cc01901d6023c931839500720284057c0c911cd028600c81bf01421682055c32d02290286196839500f6045200cc07b0006023c01c81c1003214cc2fd83ef080e50d42c59263072a028406485650f42005c87440a18ff60e5416b88e7014202ac0d581a91c8e390c7168deb0caa0cb419e40ab8ff60e541c78e3f225a426484f910321363b6413a803f042a30fa050c2d7091a418477090b31c8a08540a089b88007023c9318395071e00e41fc80dd0602024c057824d014207043398329065a0cac877833102ce15942ad85630b061e2c2ff84810006101434580f710de440c2e688ad0caa06a47a4408f82b603ec055807b00721164047839501c628041c78901016207bc0b6884f07f210ac17f822702e505b6145903b0519056e055807b072a448c0ad408f81f628042b1808e81634edc0b6408f81f6038c1c7839500724be4a2780b10f8a023c148416da1d213340b8888c815703ec500839500721a2c40480ab25f208845cd415b81f62804071856902fa22a405840fb807203ec22c868a81f701ec0b68395022901ee194815b00f6088485c80fb02fb0e5401c817d0ad24be44f880b082b70e54110807b0072056c10c822b2895056e1ca8329014103ee197807b072a0e3c07d890102b503ee1999373072a0e3c01c84e703ba070c07d815a83bb51fc2ff417d82da0e5401c802b220a0ccc9b990b909ce0464100817d08b202a40ee82ee840300e40e1817d88b209920b6c32d043a05f4100838f072a0cb403993b702da243a100c1bf040105f6194817d015620b20bec03902fa0e3c12f421d82fa0e54973838f0072093422c93e104be08ba0bec39525ce0ca41c7803901ba070410e824d0bfe04640be80ab073105f601c817d05dd08be05482ee843b08bc196821c845f0e5419480dd03820e3c01c80ab13a6169c3a282ff02e5087606e8201a76e0e5401c81c393261e2c4e186551189056e1ca838f0072088485c821d06520a2c484919b259a49dc0ad803905de4f840bec4590151056e93b803908b2169c131911902e50456050918900720e3c1268333022a00ac22c85ff1e9a4f8413140a1871e00e40508235019a0ccc0be822f0515033603d815a8143526c0dc8039071e0334a9191a1217220b406e9373022a0a2c015820122ba1bb44b28521020e1b441e580a10ad5033601c838f08b2070c12680cd0aca17fa0e1c38f2716274c47a8744819b11642b292630072033419789eb10de036e495834c819b06e401c838f049a1fcc199811502fa09ac145820122ba1c442eb85210bd2439c06d8003019a19e4308417d822a00e41c7824d066600ac06e81c100320a1c16d90330602024c11a81ed0662059c2ff800307ba160c40281c31e661754391817c85b70ccc06e81c1271600e41c7824d005646242ff8459276e098a143c0dd022a0a1c1408411247e0f5208ac38f00720ccc48493a5045e037400c811503720c041ef8200822b0ccc01c838f274a03740e0938b00560934484822f0bfe116416d94e7003a045216dc33303824e2c00c838f00720f7c9ce8023022b0454131ca0b121d08be01c838f2732080411a918912ca) (ReplayFast.packedGroup 6 0xdb613b884f1c7a0b5434f4369926208ca1b2c2ad13fa0d8e1c9870e86bf0ab44fe839300e21c3a1aec34d0b6201c4632435b86f603a21acc43502f50d460fc89aa85f3087c08f82f8869b16c497a406985461cc4143400d801a01a2076c0ed0279099e133834c855710dc23e40bf855602fc1d542fb85f61f0c38c42a78ae245fa133c73106a1093619681ca837f047c2b881ac837b093421c824d04aa534446f40ed814e06fa023c1bd12a60d64571804705522a32023c1bd0e52011c57181bd055a1cac4008adc808f011c0de80ed06aa0da44f4835b05c62e6c89582a681db2b5c33381bd06b22b8c1ae8add0e4e03b4572885104ce439427b801081db06f490a951b15bd011e0de835915c61c9c3958ae515ba03b41568047072d0d7639581bc86b71ca457143598e5206f21abc1a708c50b0610a82c1044d09b63eb858d0949015602a826c86a301544bf434f80aa21ba130c05504c103a602a80e8843f015410f417980aa05e21a6c05506c90d2602a923a867f01541d9433980aa190a17ac05505e9081e02a8206866701543ae433180aa1a6a195c05513150c6602a8818862701542ff430780aa1b2217cc05513010bbe02a88e485bf01541af42dd80aa49fa16dc05505b909ee02a827a85af015428142cb80aa0f1a151c0550edd0a5e02a94e485230154a7e428780aa43a213fc0550f4109d602a915884d701545e3426580aa296a131c05517bd097e02a8a3084a701545ac424d80aa2efa124c05517a1091e02a8990848b01544c6424380aa2a22120c055158508de02a8a7a84670154588422f80aa2eba115c055169108a602a8bbc844f0154569422180aa2f7210ec05516fd085602a8b20840301545f141ef80aa0dca0eec0551479075e02a8a70839301544ec41c780aa15aa0e1c05516ad06fe02a8aa2837b0154573418f80aa288a0c0c055145d05f602a865882f701545d2417180aa1b52052c12709a215849d380a482cf4e640dc415d80aa002c4f5413d80aa279c09e872913c504f602a89e70e4e27940ae813d13bd057602a872b13cd056e02a85770afa2eba0acc15902b636441208d8682b7091c122901482b3408c82b82431b45055e2cc814d9f723bec0b78dc6820f02141ea8521046e08cc01440b7816e465200bc41f002d03ee0f382ce80eb01d45f340f7857e0dec19c407583aa18f4365822906ae0afc3dd87b923d61e1c3cc90ed246e092403a82df07fa084c48140558aca0152062c53f046653b2042c023003a041c014400b8016158c26e400b8e5a002c062808506e61cb40058729018a2c8c0b0867509ba03dc1bd8205058e1efc435831303f20f0207bc00b0afa10745df80a900010316042872d001619d407b872906d6081406280a701f615f420e8bbf21ee0d04a1c91d110de043c0eb40fb8e5a002c33a808501ee0dac06280a7040a1ca426e80fb177e1604000815d10de209ca1c8b7481f71cb40058675010a03dc1b580c5014e197c26e80fb130e219c3ee8381029a4634209414d8ce6160c3bb8db681f71cb40058675010a03dc1b580c5014e081439484dd06fa2b5427e92f3287203ec5c0858316fa21ba07dc72d0e52002c27682a3099e1f8c3ec918c810b13740f2872d00161ca40428bbf0e5a002c33a87290cbe08140328b23017621bc8e8810f0e5a002c394865f00ca2c8c2be84dd1dc20d8c06283d715aa03ec08f8e76810b1cb4005867501ee13742c080010dee0814091886f021e021487780a8810b1cb400584dd0cea104c20e84910109050e1c0836b085502a62c1838321ee1bdc1ee825529360acca868093017e0602042c2551ded020e025839e800315940008083010a02a401a80fb00724c9c12a868b13d5020e00080850152160426885610aca095401a84790c3a188c01c8689010622540a189eb0dde048c0a6838f0e1d053601c82628107160426885610c46021401a8039087e042c315838b0521000604285810aca020c15c80bb07160002041c581010a03ec9938565000200e412a8335015201fc3458082810b0534054808525fa059a042d3930b020534054856304aa16c4042815702b20472042c14d10e2053429c853b0152134497e816702b6145c2448347039616c49b98085073d059e19a85810ac613442b082b9017609542d8861d0c460e241b583b909b607442524159866a07440ac415b8b02053435492fd066a02a42b182550b62055c08e81d1232605661a0836b2872153a0abc53d0a7209920a6c1570a7602a40a641578a7a14e412a8264829b15944f541419fe20ed4773410b81ba0c0445f40db866e0fca06ac191130502a608580a90b02158c12a80d50216036c9c985b10a7a14e412a8115809623ca06dc10b0cea00d493180a904aa1594993886f0072036a06ad44f254a0352085c0a90b02134421f856104aa1874085803525fa0d24183883c8217160405482550072222436b819d111902a6268858101f6158c0858561084a51e44da8255007202a2085c5630cea159426880fb087e09544da83e301ee19d408584910825042e33a87d707f221bc1a6810f0c6d03ee19e942f006903ce3f7814d1f2a061c71d40d3831e3e54a428fdc8193244c06481ab032e384a064ce3703263f5a062c72914610276196908e80bf01fc0e54055867e002a015d3e10645005e29f809d0631)) (q (ReplayFast.packedGroup 6 0x546c056821b01560c7409e8a370c922a6c00986152aa2029c42c87dd2881007e4fe820700c60ab439382dd10f20b641eb821b25e6024c4278cfd031e192432280b500e608ac00f826a80130df41bd87230e561cbc00489fd040e03a415682e904360bf416c825f040a192432292ef109e01cc1298263003f029c373400986f61cac1be87230012005e10f81f502a500261be82a92a3619b40568339027a02c410d82fd03ba022c32492ef03aa06dc0768d711b12155c06e94f900fe070402088d8800b005c8d0803900d60a5c14881c70d4e1ab401384d9003e0fc4002806d0012023c022406d871e0d3401c80f2808b0c4c4ca4005800a0a441a682970d4e01ac1c786ad0e16077c00f83f1002e136401381c7234200e4022844b08a6038c07d83ad09061d4a022c08f0626163c4e14005852e007c0e3829100d60014022406b80d6005e8d0838b072a0d7404281c129f2052c14b81c70a6e007c0ef806d07f2005c2bb815709c902161488079010a04ac0818296810b03741ae8395071602141b582970a6e01b40ef408587160ae40f7406d86b60a52035c291003e0a5c35386ad00da0d340e38419010a009c01c806b012a03ac071808f02e6287416f4095aa46072a047c1e704d101ae00f86ad0d4e01b420c803907f20014035888b062605ca022c0dd04221ab43538044800b0fe406e91a1002e1e2c1d382110c32195c327844f0ff6001200fc0bb07160ae2002d1a1003e00141c082b8803f009c356848101820fa40fe8028800b03740e08133217200e4a9183a729ce1d4c00f89a3000a24a4272814d03c6036410983ff243607bc380406b8d5a1a9c1ea806b020d005e224801708e9003614b83f9038e109c26c8291001a04849979461094a0b8430081a3032e39e4047826d0aea15c4222844d1ee21bd445e408f8d5a1a9c11681de801b071c14b800d07f2106435686a7008a071c3248657052e0a441ba8015070e27f429b92fd0fae129441e859302b6074450f8b1d06b1011614481068087001c191400d88920a0a003c3a724c64d2c00e80fd087e539a002c007000a023c142800d22be030a002c08f012a001c0ff80430a46003413b93190042024c002829301e5001600280451b8203d47d94095800a26d40069319012a234409480792496129204ac005136a003498c801d01fe539c252408f8086148c003800d2632001405182ff0f0600740808281050a030ca73835301c200d404780950ece166c44240959b6e3eac0b58ff6808700340028043012a446404b8509087a210a04bc0451dea011400693191b8205bc0ba8fb30602400a04ac0052232003498c80948087003498c8005008a26d4021812d012b11b4180814c808726d486a8ef51b8250bc0b78fb2800f0114021904b001a4c646c68167021a539c0108095012e00e4484903d051a1d149aa82390526412422a9051209a19ec003410d821a010c0e6410d80863f2c0b39047001a4c646c680452096001411a810d051a08e482481891f0a03fc106932b209a4d4401a904f0b36053a086c04302ce411c00692550219059e1c0804302ce073600693191b1a00140e6950d1f090736021816b1f95059e006800529ce00741c188d0821b06247c240f5a23205bc77a40f38d161c3c1bc400d800a011488c83f9001a0384237825519b23bd46e081752005003620f84ef000a03cc87b800d04ee07cc086809301fe11fc09293530741003608680f501e643dc049800501fe107c0218045209611fc23783e1024a00341908167039a102413e82510ba2022a0f9c10d01ea03cc87b8093000a03fc268841f00860114051855d0606412c23f846f07c204941908167039a09f412885d1271103d607990f72a1a0012079c00501ea03ca0aac015074103d6086800501ea0c3417f911907f205545e0824a82ab43d4353806d094903d6086841f0086001488c8ebb01ea0fe42b08d8d178205d47e5410d800a0434079837f000a04340798309000a4cbc0218ebb07f254346c6816f1f09053e2168914821b001487b83812a1903ce8b0887721e9037e35486af097e52f2069c6a9074252f4086834c802b053c00a8393071200e403991c103ea03cc13b821f07f2037c30f855706a61aa4357810d044a25f406940f3802a0e4c1c48039238207d410f855701e60aec88c8653297a0d4c30f862504de122c45082e505c1054e1b487310e56085206fc47b01bd053e15281ee81cb1c9c21c4015855a0d7c1c983890072039400a89fd029e50ec1b1414f8de2060c116827702a500561af80e5002a00e443b9161228e04bc36d90f50fa9039600a835f07260e2401c89fd0242053c1879387297a03949c9826704ee38f410b863b05aa165c34f414f843e0be40db8f290a5e056c39b8054802b0ab40a7835f07260e2401c8015025604bc96c81010306504c4fe4015829e0e2401c812128be005489a815500b6052406a8f1f04ee0d5a0aac14f00720e2409089fd226a00541c9826702aa095c9c3415587260e2401c820f0ece0dac13b82170c76065c1b6401580720e24090945f029e0e4c89a830f043e00541b8820902921d1c0ba82e71aad053e1c9838900720d940a78155055a080c1cb837106e607ca1cbc365029e05541568039040609dc10b8373821e099a1b8c30f043e082400a819702ea016a1b7c449038d) (q (ReplayFast.packedGroup 6 0x7e409686e5023a025c04c809f1682245403a89f8823b043408e8abc825b1c9430287148203290c08380e5021a28dc3bf87bf10ba040490a8a7281770a8c097812d017615fc52a40bb82c21b1c15f81df0406043c09b8197058e1ee43df879910ba049438a8633039e182c066831701761db2096c729025904be090857f15d204b605c81c6825711e444a412987c6002a092c3672aa9028e051858881fb07b442780fc80070aac0014123a9a2000a034c67500d1048633a8152823b54b4001411ba382000a08bc497000500f601e8002821b0aa400141098cea05e2083c67504cd040e18a80028203546c00140ad815a000a07ec745000503eea9e800281eb19d413940ef855a000a076c67511d9038617e800281bf0ee400140db87b2000a06cc6750ec503360dd8002818b124c00140c191c6000a05fd4f5000502ee22b800281734e5400140b7881e000a05ad425000502c691a80028157483c00140a9a336000a053d1b5000502963368002814719ac001409f8c96000a04cc6490005025e3228002812b128c00140938956000a047c68b000502161568084811707d400040858016000a02ec223019901360d483568097095417a401184aa0cca001c011069e00441ac800301de00de2d8801780fe1c3a008c04d006e000c008833503a2237c00b823503ea0e0408e804b14da0df408781d2802f000c46f801103ea047408f837d002208d437184cb0006237c19a81d1002e0e0403e804b03a6043c13a92e310ae214487281f9130e2a0c1a18411100614041e885ed094205f2025d3b723a2037c1a940118022005c00188df009616c495d404b865a0e0c02583a0802300dc00b80030d8a047402e837702c246c42b1801080bb047401b80030d8a074458184cb00ba000c1438a470e2a174c428860d10bd017601b8b030996074430286070722291a008c63f002100de01b80171056017202ac3a300da072a01bc001002f00dc00186c5002e0d8402a8abf141e1efc42e886b0e2a22ac372883908462dca02ac017000600dc0ef86c5065a0584001836107064dac5e4837b0cc60cec431898700aa0934013804080fb0f5c1b58446806f000c50f92e310a2130c87f8017961a07441c08a77021e005c55f837d006e074a02ec8df00050136395800380ba000c0e88335009a0924000857f01520872026c5770007000c232805d00061604124821506f6090c14382f102f5000e02e84d100fa0874333804d023a0004372837d223e092443388650fce1e9400185610c56188c20c869d03860cc47da9233218202e40cc806d07020a3c16082f6800701f410e8667009a047488f88630f6e0df40af8003042a0a1c90b400382be01f410e8667009a047488f88690ee20174000824906fa06dc0d781ad0172046c0a1838104fe42747fb835d072a000c06d404d80ba090c03e821d09a202142b092f3083208540e1837b013e06042688561084a188c30e86f707064dac05280c500990216121807d043a02140c0808b042a0dec623809f0f7e070c4358563087a0d42045c0850302017412186f7066a048c00b8563038650e44bc817a802f0b8c00b89fc810b0f5c10a837b02be090c9b5820103f2218c3db808480fb017487b917b02be080403e821506f607e443187b70486021614380f680fb01748bd833f21ee057c20f84b100fa0474000837d223e092443481b70ee206bc05c836f056501f611a805d21ee058c0b2867300fa0f7412a82a103f6049203ed0ef070a43dc0b18165083e12c433984d106be24240fd801b024a0f84224840a80bb0174113822900fa0854042843d04010216105824280fb08a42be824300ba089c1c184fd07ae4bcc11a82010302058c0b2808b07e6021403e81eb02f6045c293810f016e087433980bf08220fb432781c3014e11946a0407d80ba089c97990ef070601f400a803907260c3c046d43b006901f602e822707060b0c97988550d4608a427e83d7046a022c0428165040208fc484828b206605b433994e700fa01e410e90eb07d644d41e98141083600d40044085830215f4121808522a647d4a9881e8811701740fa8226810b08840ea820107e60c643979371206e092440f85830ffe212410e405d810a08a4121817b057a0df42be86eb09961b34940820100ba07ac8d287a30f4a20fc432860d23a502161be82290afa047c1f98243011a1e9c40386dd02f5020e04280831c8a064c84e40859fca385c0d58fea8107065ca7b406d80da0ab41c0838302b901b60498095011601b41568389071a00e4133808f22320b342188279124602140418383025d02162c28085030e0b54741408f812a01b41c48039011d02560368389007209e4230808b07064582049c039009700d42a285430095022e03683890072022c047827908c1023e13c82fa81170e2401c911901160f8c16681c708a6110c138408b871a211488c86ef00da0ab41c4803904f2170c1bf830503724244029843301320f8c1338299038e0b24045931123e9022e2c2803b02ea0efa042ce25030e3df2041c38d04b214b41c1802324b204c2036c2a507020c4a035c035046101163948731045d01060aa81ca80071bbc985810900e215040e580030105009e03883950e1d007e03f81cb06ba1c3a009c5571fd50026004872306f60df400f8721002e0ab415482411522) (ReplayFast.packedGroup 6 0x1c02a808900360cbc05f8313011e249c106800f01b5006e002800700aa044c2e283f90f35001e00d8023000e0e1c00e8731003500760158047046e002c32f8065008a013c387400780460054010801b000e0074013c0510cf236e200ec0190046008400d800703de08f40028027005200740c983c91bbd007600a80c9018e138c00e8d811c423a940178747013a002a017c03f010e04fc109807b07360a6c21384950f1a22d43ab80bd252900a60118027000a006c0068015001602741d04027800a543400d802329d2041400581111425008e12a801b006a008c2a2800a8047001c00d802111e6006c16581f7001500868e88004803b0074006856e803b4c740a4401b800a01d40f74011808e1cea003c00500a60fe4a2f80110aae033c40680070d4100460f7800528be0fe40298011032a063400c80cf0ab620347ae867d016d00662ab800480230014a2f83f900a6155c067880d002206440038df28023001c72d400d809a065c0d58de4800b001401181e5001a15b400c81ef000a004488c801b04b60fe42f880fa803700341858011801a00442b6801903de03ec2b6801903de003412d800511950036002800d059a07bc00d80050045006e2b681e50036009a006d119000a012497e80350042003417d8059057607bc00a8387047a031c018845f0d2a02fc10985f1009611ac3e885cf056e00cc90d400d800a4bf401a9119009200742b6800d049d00860028021003a15b40114021800a4bf401a911900920bec0f78015017e17c403381188037006403986f9000a007400a80c703de012403b801b057618bc1c380b3026a23046a3921f0706008405f812105ae041c13d82bf05d64f6a010cd47033208f4233847104a23d9416a86128037071c8d380050c02006400a807700e61be400e80c703de08f432b80f1087611143fd8553004214441d8802905c60cb409388c103b6006c10981c5064a22843fe87af22ae1e4ca1183f510e6393a014c1ef0f0a1002010c01903de108c2c4401d800a007402184a4803b006400e8020804f0054014401d83ca00540f78005004e03ec00e883c804f06dc0238247048a06d40d9801503de08f400282f302720fbc03b82b510f500860f2801503de0014010802b02c23da405f86791ef500860f2801503de00140108077004e490c05b867910f5009e00a8073107a167c05a8071014500860f281ef003b27dc08c807900d2030a00cc005009200647b68feb02c20794015801d059a446497e82fb02723fa200ec005009200647b681611fd60794015807307f20bec02a832d0ca600447f44019800a01240db8019059a0fe40b4892303ca061c023823702ee3a0a00cc1b7000a012488c92fd02fe0bec2ef803500560154036816124423e1c00e83f90a0a026c003c67d011d001601c80490042009c03f8007007e06840d38f931f0e3c1c10980cb2232052c7418459005e04fc7ce845d0b2619f43f683ff000a3e7a003c0490042009c0038e01033a37ac0a584590032023a010c027000e008403f81ef071600e41ae806f2232052c22c8061012201ac71781a31bf9024670481a31c9101ae33e80a680c300fc0d081ab1f2a3e247d482d11d0a206c10980cb0dfe051c017867d00c1009e003802100fe06c402480271f323e8470681ef007e08f401c835d07523e3c7dc81a50426032c789829b2232052c3ca8e8f08b200bc18d8fb4804f001c010807f0092009c72281991e9644640a5899500721164071878b01e5009e003802100fe07bc1c5823d00720d7409d911902961164013819f1c6e396c33e8116804f3934490908b20d64314776881b007e1ccc10980cb005e21d2003c091004e008402483f900d6001c4ca40918072024401380dd0f1601fc02483f900d6001c4e1849d0b1e1bfc03185b3011d024606e878b002d01ae0f7838b0159009e06e878b004201fc005853721ea042a002c0210b620012010c1e500e600840f7802700d3108c0e34027804e1622010c073234242e401c807f009201a403580f50fd2028407580ed0bba11cc0a88091171a105401087cf034a066c70040918706277409082d7008a058408f8f0680d701a401c8049024205847c3867d1f39008666c81c100724e948d09469059e008404889650b120f9c2a9882080d302a404c81c680930d541898049013e03bc05b862b0c46225407380de8093012403481090b6200e403f831306aa14dc09592b2809301a40f280228057011c11940238056008c14b82910d4e1ab426c804900b2518411681df075e0044035404987f2003416640238056008c1fc82cd04aa07bc01480ef055e0ac4024800a805320f407d4023805601640c1806d006a158c2d780230252040a011d46100460074014825d01bd004e02380ab0aae011c0db801324c642e401c807f037241848428ee10162084c09f87370e6a0a743c887ad064e0ef405f81e0816308f410c81e10e0102ae0f7873700eb156c05b4047854602ec080807502420394086876715220d2c07b87a90172011caa8885121ca07e4948842f15d202ac05881eb234a2c0205cc2a3020201d409080e501ee1e7c086834b152202e41018ae9024a4a440e78863019a1d0490a8b0881ef0434548885d10d65544948804701722ba203ac2a3017604040b086c706f61ca4072872701ee1efc42e886b2aa2)))) (q (q (ReplayFast.packedGroup 5 0x445e0801700060d740a5837f001220b403982d103bd005e1eb837f058600440a581f5178201fc188884f24c6086401c800902b20614001807313a215dc3044011800207d4008837f21de005411f93490081004600580a4801300041ba8008801f03bc060952322ea4dca000c1e50001000e2c080018006000400d8005001e0c0407040038002000c005834d002d000e005808b0009000600883e3002204a40088001000a11dc0b88097000500460108011001e006c9258035007a1532010c01b001e0044106803524aa4c640ec40118022003402c8021001e00d42b1814527260d24002834105924a942e24021802200340368255011d0046046801a801f003c00580930245003e2c1801b00424e4c2a18545006e0f8c002856325b2095401e8011001e50e408a4021806e00d2008c5430b06015438187050ab20f3c1a3839f03e200360068010803b0d7402f401b80360ae4002401b8702001200cd24301bd0036006804d1bda065478f401180221dea009c58f03bd004635c856e801f0dac002400785de03940c74005803a003c0038019071642e4002926300fe06e405f838306260784008801b00261cac0ee4013802215dc0078375000e06c4008800502be007400c80bf062601fc931838b037242e40f0801b04c2485c3de8771037e1efc43580390026075c0e492910162161c132401b8aae0ef42c9858f10221fa44cc401180421be400281b9000e006485c801d001e02fc0f0821906260e2c01c926300fe006c008803b05a621b40688a21053d0086003800f0032001400e80bf06260e0c1ba81b102be081c01092170f7a1dc401181bf10b5008e0118019060e011c1174023800e003c00c8005003a0e0c039833d234200e4a4d84d1011e1fa44d88095038d008600c80e900550076007800700320e2c8d090b900720014931801d0fd20b14057401d800e003c00c807f001614dc1ba800507060cf416b810702424cfc3df886b0e62011c32f91d30ada51c40ad4019800e00e400280070ac653cc12a800f24c60e2c0578122801f001c03f8039001e0d7400e82550e1e006200ec00f03de071c21180072342003c0f7801d01da02fa00ec005000e003c0f781c70cae155c1ae803900fe00745e080ff00a6062c9a8808f05da002a00ec005000e46842ac8557001e0d7401c807f293626c43a980f28033002c047400f80be001e003800f073e0014003800f003200741528312803b020ca74950d07f203e406b400f800a155c007401b808e08da007c06d000e001402a80890226006c007808f101a15dc164400f80da001400380550112006c007808f04aa077a007c06d000a) (ReplayFast.packedGroup 3 0x13ac1038017021e0c7c16d8062801f002c000800f0395004600881e50035004600d8073004203bc009802101de00248808011011d008601080152311008600d807322020024010801100fe42e48d0882d0fd203d406c85dd02a214dca5e844500ae08ea010c009000600940db801b00e61974009c07f0396034c96f4011803615cc170911902720aea001d2f300060f0c1bf83d700120004039801100720864931807f061e43bc427835d000e273c00b80130af1005e102832b19f9004600183c3001600041bf804101de000c1e1800100e60dfc00683f90012016c1eb83290226052402880d5000e03f447f400383ea)) (q (ReplayFast.packedGroup 2 0x8d441792870bc5001e042800f073e0044007859d000201cc00b83f900220d14007800b00fa000c004908f0226016c0a4800701aa017407e83f6802f003c0008011000601cc0068013a11e1672007c01d0022000c19e800b00020024007839524c601cc009808f01020cdc0de8063054e081a009c073005a) (q (ReplayFast.packedGroup 1 0xc0098011001a0044005839d07f200040058009004d0006000800b0022000c08d908f001a006406281c6801b155c006400b800200540088009054a) (ReplayFast.packedGroup 0 0x50702001c00f800b0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33665 : (runProg 6 (evenMask 217) (s33665,get4 s33665 0) p33665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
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
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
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
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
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
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h63 h64 h78 h79 h87 h90 h96 h106 h109 h110 h116
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33665 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3718,Z7469,(R u1 Z6 1)⟩,⟨Z967,Z5141,Z967,Z967⟩,⟨(R u4 Z1837 4),Z5998,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2690,Z6922,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z172 68),Z4154,Z7691,(R u68 Z172 68)⟩,⟨(R u87 Z1167 87),(R Z5405 u90 90),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2024,(R Z6286 u116 116),Z2024,Z2024⟩,⟨Z2901,Z7057,Z2901,Z2901⟩⟩,⟨⟨(R u65 Z427 65),Z4412,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1376,Z5552,Z1376,Z1376⟩,⟨Z2215,Z6630,Z2215,Z2215⟩,⟨Z3072,Z7175,Z3072,Z3072⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),Z4658,(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨(R u96 (R u87 Z1581 87) 96),Z5750,(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨(R u109 Z2428 109),Z6790,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3506,Z7321,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3778,(R Z7520 u116 116),(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),Z5175,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1913 117),Z6070,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2742 117),Z6943,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u14 Z237 14),(R (R Z4274 u90 90) u106 106),Z7742,(R u14 Z237 14)⟩,⟨(R Z1208 u32 32),Z5451,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2058,Z6358,Z2058,Z2058⟩,⟨(R (R u57 Z2929 57) u61 61),Z7076,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z517,Z4498,Z517,Z517⟩,⟨(R Z1415 u32 32),Z5582,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2241,Z6722,Z2241,Z2241⟩,⟨(R u64 (R u63 Z3220 63) 64),Z7194,(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨(R u15 Z720 15),Z4681,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5781 u106 106),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R Z2476 u46 46),Z6836,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3572,Z7359,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3837,Z7578,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1087,(R (R Z5330 u90 90) u106 106),Z1087,Z1087⟩,⟨Z1957,Z6142,Z1957,Z1957⟩,⟨(R u53 Z2762 53),Z6995,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u87 Z323 87),Z4322,Z7784,(R u87 Z323 87)⟩,⟨(R u57 Z1248 57),Z5491,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2079,(R Z6442 u116 116),Z2079,Z2079⟩,⟨(R u57 Z2950 57),Z7109,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4540,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1476,Z5687,Z1476,Z1476⟩,⟨Z2278,Z6745,Z2278,Z2278⟩,⟨Z3331,Z7243,Z3331,Z3331⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4721,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1736,Z5838,Z1736,Z1736⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6866,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3613,Z7401,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3881,Z7649,(R u4 Z155 4)⟩,⟨Z1122,(R (R Z5376 u90 90) u106 106),Z1122,Z1122⟩,⟨Z1998,Z6210,Z1998,Z1998⟩,⟨(R u53 Z2809 53),(R Z7034 u116 116),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4378,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1314,Z5527,Z1314,Z1314⟩,⟨(R Z2157 u46 46),Z6534,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u63 (R u57 Z3010 57) 63),Z7134,(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R Z4582 u106 106),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u14 Z1510 14),(R Z5713 u106 106),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6768,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3427,Z7284,Z3427,Z3427⟩⟩,⟨⟨(R Z911 u90 90),Z5096,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1802,Z5863,Z1802,Z1802⟩,⟨Z2634,(R Z6899 u116 116),Z2634,Z2634⟩,⟨Z3680,Z7441,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3724,Z7476,(R u1 Z15 1)⟩,⟨(R u4 Z978 4),(R Z5151 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1853 68),Z6018,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2724 53),Z6926,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z186 1),Z4168,Z7700,(R u1 Z186 1)⟩,⟨(R u87 Z1175 87),(R Z5413 u90 90),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2028,Z6306,Z2028,Z2028⟩,⟨(R Z2909 u128 128),Z7061,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z436,Z4470,Z436,Z436⟩,⟨Z1384,Z5566,Z1384,Z1384⟩,⟨Z2224,Z6654,Z2224,Z2224⟩,⟨(R (R Z3100 u116 116) u128 128),Z7179,(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z708 15),Z4663,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 Z1634 96),(R Z5758 u106 106),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6803,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3533,Z7334,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3784,Z7526,(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),Z5181,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1925,Z6090,Z1925,Z1925⟩,⟨(R u117 Z2748 117),Z6961,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z251,(R Z4288 u90 90),Z7751,Z251⟩,⟨(R u96 (R u87 Z1213 87) 96),Z5462,(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨Z2062,Z6374,Z2062,Z2062⟩,⟨(R u121 Z2934 121),Z7083,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z540 u79 79),Z4505,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u96 Z1425 96),Z5661,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2248,Z6731,Z2248,Z2248⟩,⟨(R u64 (R u63 Z3266 63) 64),Z7199,(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩,⟨⟨(R u15 Z724 15),Z4693,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u65 Z1692 65),Z5796,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2485,Z6843,Z2485,Z2485⟩,⟨Z3579,Z7365,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3854,Z7609,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1098,(R Z5337 u90 90),Z1098,Z1098⟩,⟨(R u110 Z1964 110),Z6150,(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u117 Z2782 117),Z7003,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4345,Z7800,(R u4 Z339 4)⟩,⟨(R u121 Z1279 121),Z5496,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,Z6466,Z2083,Z2083⟩,⟨(R u57 Z2954 57),(R Z7116 u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4554 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1487,Z5691,Z1487,Z1487⟩,⟨(R Z2290 u106 106),Z6750,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3351,Z7252,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z845 65),(R Z5074 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1761,Z5843,Z1761,Z1761⟩,⟨Z2581,(R Z6881 u116 116),Z2581,Z2581⟩,⟨Z3641,Z7414,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3885,Z7655,(R u68 Z160 68)⟩,⟨Z1126,(R Z5383 u90 90),Z1126,Z1126⟩,⟨Z2007,(R Z6226 u116 116),Z2007,Z2007⟩,⟨(R u117 Z2833 117),Z7040,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4384 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1349,Z5535,Z1349,Z1349⟩,⟨(R Z2161 u46 46),Z6558,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3014 57),Z7139,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u14 Z653 14),Z4601,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u14 Z1520 14),Z5719,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u110 Z2388 110),Z6773,(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨Z3454,Z7295,Z3454,Z3454⟩⟩,⟨⟨(R Z916 u90 90),Z5103,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1815,Z5954,Z1815,Z1815⟩,⟨(R Z2660 u116 116),Z6906,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3686,Z7448,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,Z7501,(R u65 Z21 65)⟩,⟨(R u4 Z986 4),Z5158,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1865 u116 116),Z6038,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u53 Z2729 53),Z6932,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4175,Z7715,(R u65 Z208 65)⟩,⟨(R u87 Z1179 87),Z5424,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2033,Z6322,Z2033,Z2033⟩,⟨(R u57 Z2917 57),(R Z7066 u116 116),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z464,Z4480,Z464,Z464⟩,⟨Z1389,Z5570,Z1389,Z1389⟩,⟨Z2233,(R Z6682 u116 116),Z2233,Z2233⟩,⟨(R (R Z3104 u116 116) u128 128),Z7183,(R (R Z3104 u116 116) u128 128),(R (R Z3104 u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z712 15),Z4667,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u96 Z1640 96),(R Z5771 u106 106),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2461,Z6820,Z2461,Z2461⟩,⟨Z3547,(R Z7341 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3800,Z7536,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1059 117),Z5190,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1946 u46 46),Z6114,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2754 53),Z6974,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4297 u90 90),(R Z7761 u116 116),(R Z276 u78 78)⟩,⟨(R u96 Z1222 96),(R Z5471 u106 106),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2067,(R Z6394 u116 116),Z2067,Z2067⟩,⟨(R u121 Z2942 121),Z7089,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z545 u79 79),Z4517,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u96 Z1439 96),(R Z5668 u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2265,Z6735,Z2265,Z2265⟩,⟨(R u64 (R u63 Z3272 63) 64),Z7224,(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨Z758,Z4701,Z758,Z758⟩,⟨Z1706,Z5802,Z1706,Z1706⟩,⟨(R u110 Z2493 110),Z6849,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3586,Z7377,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3873,(R Z7630 u116 116),(R u4 Z146 4)⟩,⟨Z1107,(R Z5359 u90 90),Z1107,Z1107⟩,⟨(R u110 Z1968 110),Z6170,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u117 Z2786 117),Z7010,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4354,(R Z7810 u116 116),(R u4 Z346 4)⟩,⟨Z1299,Z5503,Z1299,Z1299⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z6486 u116 116),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2974 121),Z7122,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4566 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1498 u125 125),Z5698,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2294 u106 106),Z6755,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3357,Z7260,Z3357,Z3357⟩⟩,⟨⟨Z873,(R Z5081 u90 90),Z873,Z873⟩,⟨Z1765,Z5848,Z1765,Z1765⟩,⟨Z2604,Z6889,Z2604,Z2604⟩,⟨Z3647,Z7426,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3934 u106 106),Z7661,(R u68 Z164 68)⟩,⟨(R u87 Z1157 87),(R Z5388 u90 90),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2011,Z6246,Z2011,Z2011⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7046,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨Z387,Z4397,Z387,Z387⟩,⟨Z1358,Z5540,Z1358,Z1358⟩,⟨Z2194,Z6582,Z2194,Z2194⟩,⟨(R u121 Z3029 121),Z7149,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u14 Z658 14),Z4608,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u96 Z1541 96),Z5723,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u15 Z2408 15),Z6779,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3465,Z7299,Z3465,Z3465⟩⟩,⟨⟨Z941,Z5110,Z941,Z941⟩,⟨(R u4 Z1822 4),Z5970,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2667,Z6910,Z2667,Z2667⟩,⟨Z3696,Z7454,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R Z7510 u116 116),(R u65 Z26 65)⟩,⟨(R u68 Z999 68),Z5163,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6054,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2737 117),Z6937,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4258 u90 90),Z7735,(R u65 Z218 65)⟩,⟨Z1195,(R Z5444 u106 106),Z1195,Z1195⟩,⟨Z2052,Z6338,Z2052,Z2052⟩,⟨(R u57 Z2922 57),Z7071,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4490,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1393,Z5577,Z1393,Z1393⟩,⟨Z2237,Z6715,Z2237,Z2237⟩,⟨(R u110 Z3203 110),Z7190,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨(R u15 Z716 15),Z4676,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u96 Z1649 96),(R Z5776 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u64 Z2471 64),(R Z6827 u116 116),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3566,Z7350,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3823,Z7567,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5323 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1950 u46 46),Z6130,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2758 53),(R Z6980 u116 116),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z281,(R Z4304 u90 90),Z7777,Z281⟩,⟨(R u96 Z1228 96),Z5479,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2073,Z6418,Z2073,Z2073⟩,⟨Z2946,Z7098,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z554 4),Z4529,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1470 u61 61),Z5675,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2273,Z6739,Z2273,Z2273⟩,⟨(R u64 Z3281 64),Z7235,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u14 Z771 14),Z4713,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1726,Z5808,Z1726,Z1726⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6854 u116 116),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3593,Z7389,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3877,Z7644,(R u4 Z151 4)⟩,⟨Z1114,(R Z5370 u90 90),Z1114,Z1114⟩,⟨Z1982,Z6186,Z1982,Z1982⟩,⟨Z2805,(R Z7020 u116 116),Z2805,Z2805⟩⟩,⟨⟨(R u4 Z353 4),Z4361,Z7834,(R u4 Z353 4)⟩,⟨Z1310,(R Z5522 u106 106),Z1310,Z1310⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6502,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u63 (R u57 Z3000 57) 63),Z7128,(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4574 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u14 Z1506 14),Z5705,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u110 (R u109 Z2328 109) 110),Z6764,(R u110 (R u109 Z2328 109) 110),(R u110 (R u109 Z2328 109) 110)⟩,⟨Z3385,Z7269,Z3385,Z3385⟩⟩,⟨⟨Z887,(R Z5086 u90 90),Z887,Z887⟩,⟨Z1789,Z5855,Z1789,Z1789⟩,⟨(R Z2610 u116 116),Z6893,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3672,(R Z7432 u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4136,(R Z7671 u116 116),(R u68 Z168 68)⟩,⟨(R u87 Z1163 87),(R Z5400 u90 90),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2016,Z6266,Z2016,Z2016⟩,⟨(R u64 Z2877 64),Z7053,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4406,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1370,(R Z5546 u106 106),Z1370,Z1370⟩,⟨Z2207,Z6606,Z2207,Z2207⟩,⟨Z3052,(R Z7161 u116 116),Z3052,Z3052⟩⟩,⟨⟨(R u14 Z666 14),Z4614,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u63 Z1566 63),Z5738,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u63 Z2418 63),Z6783,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3495,Z7304,Z3495,Z3495⟩⟩,⟨⟨Z952,Z5131,Z952,Z952⟩,⟨(R u4 Z1831 4),Z5986,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2673,(R Z6915 u116 116),Z2673,Z2673⟩,⟨Z3712,(R Z7459 u116 116),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3719,Z7471,(R u1 Z7 1)⟩,⟨Z970,Z5146,Z970,Z970⟩,⟨(R u4 Z1838 4),Z6002,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2692,Z6923,Z2692,Z2692⟩⟩,⟨⟨(R u68 Z173 68),Z4162,Z7692,(R u68 Z173 68)⟩,⟨(R u87 Z1169 87),(R Z5408 u90 90),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2025,Z6294,Z2025,Z2025⟩,⟨(R (R Z2906 u116 116) u128 128),Z7058,(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4414,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1377,Z5555,Z1377,Z1377⟩,⟨Z2219,Z6634,Z2219,Z2219⟩,⟨Z3088,Z7176,Z3088,Z3088⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),Z4660,(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨(R u96 (R u87 Z1584 87) 96),(R Z5755 u106 106),(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,⟨(R u109 Z2429 109),(R Z6791 u116 116),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3527,Z7323,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3780,Z7522,(R u65 Z31 65)⟩,⟨(R u68 Z1013 68),Z5176,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6074,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2744 117),(R Z6944 u116 116),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u14 Z242 14),(R Z4278 u90 90),Z7745,(R u14 Z242 14)⟩,⟨(R u87 Z1209 87),Z5452,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2059,Z6362,Z2059,Z2059⟩,⟨(R u121 Z2930 121),Z7077,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z523,Z4499,Z523,Z523⟩,⟨Z1418,Z5584,Z1418,Z1418⟩,⟨Z2242,Z6725,Z2242,Z2242⟩,⟨(R u64 (R u63 Z3221 63) 64),Z7195,(R u64 (R u63 Z3221 63) 64),(R u64 (R u63 Z3221 63) 64)⟩⟩,⟨⟨(R u15 Z721 15),Z4682,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5783 u106 106),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u110 Z2481 110),Z6839,(R u110 Z2481 110),(R u110 Z2481 110)⟩,⟨Z3574,(R Z7360 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3839,(R Z7586 u116 116),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1088,(R Z5333 u90 90),Z1088,Z1088⟩,⟨(R u110 Z1959 110),Z6145,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u53 Z2763 53),Z6996,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4329 u106 106),(R Z7785 u116 116),(R Z329 u79 79)⟩,⟨(R u121 Z1274 121),Z5492,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2080,Z6450,Z2080,Z2080⟩,⟨(R u57 Z2951 57),Z7110,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4541,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1479,Z5688,Z1479,Z1479⟩,⟨Z2285,(R Z6746 u116 116),Z2285,Z2285⟩,⟨Z3333,Z7245,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z814 1),Z4722,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1738,Z5839,Z1738,Z1738⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6871,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3620,Z7402,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3882,(R Z7650 u116 116),(R u4 Z156 4)⟩,⟨Z1123,(R (R Z5378 u90 90) u106 106),Z1123,Z1123⟩,⟨Z2001,Z6214,Z2001,Z2001⟩,⟨(R u63 (R u53 Z2817 53) 63),Z7037,(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨(R u68 Z371 68),Z4380,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1341,Z5528,Z1341,Z1341⟩,⟨(R Z2158 u46 46),Z6538,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u63 (R u57 Z3011 57) 63),(R Z7135 u116 116),(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨(R u109 Z644 109),Z4596,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u14 Z1517 14),(R Z5714 u106 106),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u110 (R u109 Z2376 109) 110),Z6769,(R u110 (R u109 Z2376 109) 110),(R u110 (R u109 Z2376 109) 110)⟩,⟨Z3428,(R Z7290 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z913,Z5098,Z913,Z913⟩,⟨Z1808,Z5864,Z1808,Z1808⟩,⟨Z2635,Z6901,Z2635,Z2635⟩,⟨Z3682,(R Z7442 u116 116),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3725,(R Z7477 u116 116),(R u1 Z17 1)⟩,⟨(R u4 Z980 4),(R Z5153 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1857 68),(R Z6022 u116 116),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2725 53),Z6927,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4169,Z7702,(R u65 Z202 65)⟩,⟨(R u87 Z1176 87),(R Z5415 u90 90),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2029,Z6310,Z2029,Z2029⟩,⟨(R (R Z2910 u116 116) u128 128),Z7062,(R (R Z2910 u116 116) u128 128),(R (R Z2910 u116 116) u128 128)⟩⟩,⟨⟨Z440,Z4472,Z440,Z440⟩,⟨Z1386,Z5567,Z1386,Z1386⟩,⟨Z2225,Z6662,Z2225,Z2225⟩,⟨(R Z3101 u128 128),Z7180,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u15 Z709 15),Z4664,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u96 Z1635 96),(R Z5768 u106 106),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2454,Z6809,Z2454,Z2454⟩,⟨Z3534,Z7336,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z35,Z3789,Z7528,Z35⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5183,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1931,(R Z6094 u116 116),Z1931,Z1931⟩,⟨(R u117 Z2751 117),Z6964,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z264,(R Z4289 u90 90),Z7754,Z264⟩,⟨(R u96 (R u87 Z1216 87) 96),(R Z5466 u106 106),(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z2064,Z6378,Z2064,Z2064⟩,⟨(R u121 Z2936 121),Z7084,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4506,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 Z1426 96),(R Z5663 u106 106),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2254,Z6732,Z2254,Z2254⟩,⟨(R u64 (R u63 Z3267 63) 64),(R Z7200 u116 116),(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨(R u15 Z725 15),Z4694,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u65 Z1694 65),Z5798,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2487,Z6845,Z2487,Z2487⟩,⟨Z3581,Z7367,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3861,Z7615,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1099,(R Z5338 u90 90),Z1099,Z1099⟩,⟨(R u110 Z1965 110),Z6157,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u117 Z2783 117),Z7004,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4346,Z7803,(R u4 Z340 4)⟩,⟨(R u121 Z1280 121),Z5497,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2086 57),Z6470,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2955 57),Z7118,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4556 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1495 u125 125),Z5693,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2291 u106 106),Z6751,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3352,Z7254,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z849 65),(R Z5076 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1762 u106 106),Z5844,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2582,Z6884,Z2582,Z2582⟩,⟨Z3642,Z7420,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3886,Z7657,(R u68 Z161 68)⟩,⟨Z1127,(R Z5384 u90 90),Z1127,Z1127⟩,⟨Z2008,Z6234,Z2008,Z2008⟩,⟨(R u117 Z2835 117),Z7042,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4386,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1351,Z5537,Z1351,Z1351⟩,⟨(R Z2162 u46 46),(R Z6562 u116 116),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3015 57),Z7140,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u14 Z654 14),Z4604,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u96 Z1528 96),Z5720,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u110 (R (R Z2400 u78 78) u106 106) 110),Z6774,(R u110 (R (R Z2400 u78 78) u106 106) 110),(R u110 (R (R Z2400 u78 78) u106 106) 110)⟩,⟨Z3455,Z7296,Z3455,Z3455⟩⟩,⟨⟨Z917,Z5106,Z917,Z917⟩,⟨Z1816,Z5958,Z1816,Z1816⟩,⟨(R Z2661 u116 116),Z6907,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3689,Z7450,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3730,Z7502,(R u65 Z22 65)⟩,⟨(R u4 Z987 4),Z5159,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1874 53),Z6042,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2732 53),Z6934,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4178,Z7724,(R u65 Z212 65)⟩,⟨(R u87 Z1180 87),Z5426,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2038,Z6326,Z2038,Z2038⟩,⟨(R u57 Z2918 57),Z7068,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4486,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1390,Z5572,Z1390,Z1390⟩,⟨Z2234,(R Z6702 u116 116),Z2234,Z2234⟩,⟨Z3158,Z7185,Z3158,Z3158⟩⟩,⟨⟨(R u15 Z713 15),Z4668,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u96 Z1643 96),(R Z5772 u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u64 Z2462 64),Z6821,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3548,Z7343,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3803,Z7540,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z5313 u90 90),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1947,Z6121,Z1947,Z1947⟩,⟨(R u53 Z2755 53),Z6975,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z277,(R Z4298 u90 90),(R Z7766 u116 116),Z277⟩,⟨(R u96 Z1223 96),Z5476,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2068,Z6402,Z2068,Z2068⟩,⟨(R u121 Z2943 121),Z7092,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z546,Z4520,Z546,Z546⟩,⟨(R Z1444 u90 90),(R Z5669 u106 106),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2266,Z6736,Z2266,Z2266⟩,⟨(R u64 Z3275 64),Z7228,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z4702,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨Z1712,Z5803,Z1712,Z1712⟩,⟨(R u110 Z2495 110),Z6850,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3587,Z7380,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3874,Z7633,(R u4 Z148 4)⟩,⟨Z1108,(R Z5360 u90 90),Z1108,Z1108⟩,⟨(R u110 Z1970 110),Z6174,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u117 Z2787 117),(R Z7014 u116 116),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4355,(R Z7815 u116 116),(R u4 Z347 4)⟩,⟨Z1300,Z5504,Z1300,Z1300⟩,⟨(R u121 Z2123 121),Z6494,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2977 121),Z7123,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4569 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1499 u125 125),Z5699,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u110 (R u109 Z2322 109) 110),Z6758,(R u110 (R u109 Z2322 109) 110),(R u110 (R u109 Z2322 109) 110)⟩,⟨Z3359,Z7262,Z3359,Z3359⟩⟩,⟨⟨Z879,(R Z5082 u90 90),Z879,Z879⟩,⟨Z1782,Z5850,Z1782,Z1782⟩,⟨Z2606,Z6890,Z2606,Z2606⟩,⟨Z3649,Z7427,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4126 u90 90),Z7664,(R u68 Z165 68)⟩,⟨(R u87 Z1158 87),(R Z5397 u90 90),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2012,Z6253,Z2012,Z2012⟩,⟨(R u117 (R u87 Z2848 87) 117),Z7047,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4398,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1363,(R Z5542 u106 106),Z1363,Z1363⟩,⟨Z2196,Z6590,Z2196,Z2196⟩,⟨(R u121 Z3039 121),(R Z7150 u116 116),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u14 Z660 14),Z4609,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R (R Z1551 u78 78) u90 90),Z5734,(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u63 Z2409 63),Z6780,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3488,Z7300,Z3488,Z3488⟩⟩,⟨⟨(R Z942 u23 23),Z5111,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u4 Z1825 4),Z5974,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2668,Z6911,Z2668,Z2668⟩,⟨Z3707,Z7455,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3761,Z7512,(R u65 Z27 65)⟩,⟨(R u68 Z1002 68),Z5172,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1907 117),Z6058,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2738 117),Z6938,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4266 u90 90),Z7736,(R u65 Z219 65)⟩,⟨(R (R Z1203 u23 23) u32 32),Z5447,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2053,(R Z6342 u116 116),Z2053,Z2053⟩,⟨(R u57 Z2926 57),Z7072,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z493,Z4493,Z493,Z493⟩,⟨Z1394,Z5578,Z1394,Z1394⟩,⟨Z2238,Z6716,Z2238,Z2238⟩,⟨(R u110 Z3204 110),Z7191,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R u15 Z717 15),Z4678,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5777 u106 106),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2472,Z6829,Z2472,Z2472⟩,⟨Z3568,Z7353,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3830,Z7568,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5324 u90 90),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u110 Z1952 110),Z6133,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u53 Z2759 53),Z6983,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4305 u90 90),Z7779,(R u15 Z290 15)⟩,⟨Z1235,Z5488,Z1235,Z1235⟩,⟨Z2076,Z6422,Z2076,Z2076⟩,⟨(R u57 Z2947 57),Z7104,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4533,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1471 u61 61),Z5676,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2274,Z6740,Z2274,Z2274⟩,⟨(R u64 (R Z3290 u32 32) 64),(R Z7236 u116 116),(R u64 (R Z3290 u32 32) 64),(R u64 (R Z3290 u32 32) 64)⟩⟩,⟨⟨(R u14 Z773 14),Z4714,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1729,Z5811,Z1729,Z1729⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6857,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3594,(R Z7395 u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3878,Z7645,(R u4 Z152 4)⟩,⟨Z1116,(R Z5371 u90 90),Z1116,Z1116⟩,⟨Z1984,Z6190,Z1984,Z1984⟩,⟨Z2806,Z7024,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z361 68),Z4362,(R Z7835 u116 116),(R u68 Z361 68)⟩,⟨Z1311,Z5523,Z1311,Z1311⟩,⟨Z2138,Z6510,Z2138,Z2138⟩,⟨(R u57 Z3001 57),Z7129,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4577 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1507,(R Z5710 u106 106),Z1507,Z1507⟩,⟨(R u110 (R u109 Z2330 109) 110),Z6765,(R u110 (R u109 Z2330 109) 110),(R u110 (R u109 Z2330 109) 110)⟩,⟨Z3417,Z7275,Z3417,Z3417⟩⟩,⟨⟨Z888,Z5088,Z888,Z888⟩,⟨Z1790,Z5857,Z1790,Z1790⟩,⟨Z2611,Z6895,Z2611,Z2611⟩,⟨Z3674,Z7434,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4142,Z7675,(R u68 Z169 68)⟩,⟨(R u87 Z1164 87),(R Z5401 u90 90),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2018,Z6270,Z2018,Z2018⟩,⟨Z2878,Z7054,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z421 65),Z4407,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1372,(R Z5547 u106 106),Z1372,Z1372⟩,⟨Z2210,Z6610,Z2210,Z2210⟩,⟨(R u64 Z3069 64),Z7164,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u14 Z669 14),Z4616,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5741,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u15 Z2419 15),Z6784,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3498,(R Z7305 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u87 Z954 87),Z5132,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u4 Z1833 4),Z5989,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2675,Z6917,Z2675,Z2675⟩,⟨Z3713,Z7461,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3721,(R Z7472 u116 116),(R u1 Z8 1)⟩,⟨(R u4 Z973 4),(R Z5148 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1848 68),Z6006,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2721 53),Z6924,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z174 68),Z4166,Z7694,(R u68 Z174 68)⟩,⟨(R u87 Z1172 87),(R Z5409 u90 90),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2026,Z6298,Z2026,Z2026⟩,⟨(R (R Z2907 u116 116) u128 128),Z7059,(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4416,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1379,Z5556,Z1379,Z1379⟩,⟨Z2220,Z6642,Z2220,Z2220⟩,⟨Z3094,Z7177,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z706 15),Z4661,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u87 Z1590 87),(R Z5756 u106 106),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2432,Z6796,Z2432,Z2432⟩,⟨Z3530,Z7329,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3782,Z7523,(R u65 Z32 65)⟩,⟨(R Z1018 u116 116),Z5179,(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6078,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2745 117),Z6949,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u14 Z243 14),(R Z4285 u90 90),(R Z7746 u116 116),(R u14 Z243 14)⟩,⟨(R u96 (R u87 Z1210 87) 96),Z5460,(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨Z2060,Z6366,Z2060,Z2060⟩,⟨(R u121 Z2932 121),Z7079,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z529,Z4501,Z529,Z529⟩,⟨(R Z1419 u32 32),Z5659,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2243,Z6728,Z2243,Z2243⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7196,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u15 Z722 15),Z4685,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u1 Z1663 1),(R Z5784 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u110 Z2482 110),Z6840,(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3575,Z7362,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3840,Z7588,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1090,(R Z5335 u90 90),Z1090,Z1090⟩,⟨(R u110 Z1961 110),Z6146,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u117 Z2780 117),Z6998,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z334,(R Z4330 u106 106),Z7788,Z334⟩,⟨(R u121 Z1276 121),Z5494,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2081,Z6454,Z2081,Z2081⟩,⟨(R u57 Z2952 57),Z7112,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4546,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1481,Z5689,Z1481,Z1481⟩,⟨Z2287,Z6748,Z2287,Z2287⟩,⟨Z3337,Z7248,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z840 65),Z4723,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1750,Z5840,Z1750,Z1750⟩,⟨Z2560,(R Z6872 u116 116),Z2560,Z2560⟩,⟨Z3632,Z7408,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3883,Z7653,(R u4 Z157 4)⟩,⟨Z1124,(R (R Z5379 u90 90) u106 106),Z1124,Z1124⟩,⟨Z2003,Z6221,Z2003,Z2003⟩,⟨(R u53 Z2818 53),Z7038,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4381 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1346,Z5529,Z1346,Z1346⟩,⟨(R Z2159 u46 46),Z6546,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u63 (R u57 Z3012 57) 63),Z7137,(R u63 (R u57 Z3012 57) 63),(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨(R u109 Z645 109),Z4597,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1518,(R Z5715 u106 106),Z1518,Z1518⟩,⟨(R u110 (R u109 Z2377 109) 110),Z6770,(R u110 (R u109 Z2377 109) 110),(R u110 (R u109 Z2377 109) 110)⟩,⟨Z3430,Z7293,Z3430,Z3430⟩⟩,⟨⟨(R Z914 u90 90),Z5099,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1813,Z5866,Z1813,Z1813⟩,⟨Z2639,Z6902,Z2639,Z2639⟩,⟨Z3683,Z7444,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3726,Z7480,(R u1 Z18 1)⟩,⟨(R u4 Z982 4),(R Z5154 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1859 68),Z6030,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2726 53),Z6929,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4170,(R Z7703 u116 116),(R u65 Z206 65)⟩,⟨(R u87 Z1177 87),Z5419,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2030,Z6314,Z2030,Z2030⟩,⟨(R (R Z2911 u116 116) u128 128),Z7063,(R (R Z2911 u116 116) u128 128),(R (R Z2911 u116 116) u128 128)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4474 u106 106),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1387,Z5568,Z1387,Z1387⟩,⟨Z2228,(R Z6666 u116 116),Z2228,Z2228⟩,⟨(R Z3102 u116 116),Z7181,(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨(R u15 Z710 15),Z4665,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u96 Z1637 96),(R Z5769 u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2459,Z6815,Z2459,Z2459⟩,⟨Z3545,Z7337,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3794,(R Z7529 u116 116),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1056 117),Z5187,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1937,Z6106,Z1937,Z1937⟩,⟨(R (R u117 Z2752 117) u125 125),Z6972,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨Z270,(R Z4290 u90 90),(R Z7757 u116 116),Z270⟩,⟨(R u96 (R u87 Z1217 87) 96),(R Z5468 u106 106),(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨Z2065,Z6382,Z2065,Z2065⟩,⟨(R u121 Z2937 121),Z7085,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z543,(R Z4513 u106 106),Z543,Z543⟩,⟨(R u96 Z1427 96),(R Z5665 u106 106),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2263,Z6733,Z2263,Z2263⟩,⟨(R u64 (R u63 Z3269 63) 64),Z7212,(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨(R u15 Z728 15),Z4696,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u65 Z1698 65),Z5799,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2489,(R Z6846 u116 116),Z2489,Z2489⟩,⟨Z3583,(R Z7368 u116 116),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3866,Z7620,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1100,(R (R Z5353 u90 90) u106 106),Z1100,Z1100⟩,⟨Z1966,Z6158,Z1966,Z1966⟩,⟨(R u117 Z2784 117),Z7006,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4349,Z7805,(R u4 Z341 4)⟩,⟨(R Z1282 u90 90),Z5499,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u57 Z2091 57),Z6474,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2956 57),Z7119,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4562 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1496 u125 125),Z5694,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2292 u106 106),Z6753,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3353,Z7258,Z3353,Z3353⟩⟩,⟨⟨Z859,(R Z5077 u90 90),Z859,Z859⟩,⟨(R Z1763 u106 106),Z5845,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2583,Z6885,Z2583,Z2583⟩,⟨Z3644,Z7424,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3890,(R Z7658 u116 116),(R u68 Z162 68)⟩,⟨Z1128,(R Z5386 u90 90),Z1128,Z1128⟩,⟨Z2009,Z6238,Z2009,Z2009⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7043,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4388,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1352,Z5538,Z1352,Z1352⟩,⟨Z2189,Z6570,Z2189,Z2189⟩,⟨(R u121 Z3027 121),Z7142,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u14 Z655 14),Z4605,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u96 Z1530 96),Z5721,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2401,Z6776,Z2401,Z2401⟩,⟨Z3456,Z7297,Z3456,Z3456⟩⟩,⟨⟨(R Z938 u23 23),Z5108,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1817,Z5962,Z1817,Z1817⟩,⟨(R Z2663 u116 116),Z6908,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3691,(R Z7451 u116 116),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3732,Z7503,(R u65 Z24 65)⟩,⟨(R u4 Z989 4),Z5161,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1900 117),Z6046,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2735 53),Z6935,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4182,(R Z7730 u116 116),(R u65 Z213 65)⟩,⟨(R u87 Z1181 87),Z5427,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2042,Z6330,Z2042,Z2042⟩,⟨(R u57 Z2920 57),Z7069,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4487,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1391,Z5573,Z1391,Z1391⟩,⟨Z2235,Z6713,Z2235,Z2235⟩,⟨(R (R Z3183 u46 46) u61 61),(R Z7186 u116 116),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u15 Z714 15),Z4673,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u96 Z1644 96),(R Z5774 u106 106),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2463,Z6823,Z2463,Z2463⟩,⟨Z3550,Z7344,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3806,Z7541,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z5317 u90 90) u106 106),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R Z1948 u46 46),Z6122,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2756 53),Z6976,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4301 u90 90),Z7773,(R Z279 u78 78)⟩,⟨Z1224,Z5477,Z1224,Z1224⟩,⟨Z2070,Z6406,Z2070,Z2070⟩,⟨(R u121 Z2944 121),(R Z7093 u116 116),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4526,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1447,(R Z5670 u106 106),Z1447,Z1447⟩,⟨Z2267,Z6737,Z2267,Z2267⟩,⟨(R u64 Z3276 64),Z7229,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z4710,(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨Z1718,Z5804,Z1718,Z1718⟩,⟨Z2498,Z6851,Z2498,Z2498⟩,⟨Z3589,Z7385,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3875,(R Z7641 u116 116),(R u4 Z149 4)⟩,⟨Z1110,(R Z5366 u90 90),Z1110,Z1110⟩,⟨Z1973,Z6178,Z1973,Z1973⟩,⟨(R u117 Z2788 117),Z7016,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4356,Z7824,(R u4 Z351 4)⟩,⟨Z1302,Z5506,Z1302,Z1302⟩,⟨(R u121 Z2125 121),Z6497,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2998 u90 90) u106 106),Z7125,(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4570 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1500,Z5702,Z1500,Z1500⟩,⟨(R u110 (R u109 Z2323 109) 110),Z6759,(R u110 (R u109 Z2323 109) 110),(R u110 (R u109 Z2323 109) 110)⟩,⟨Z3373,(R Z7263 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z882,(R Z5084 u90 90),Z882,Z882⟩,⟨Z1787,Z5853,Z1787,Z1787⟩,⟨(R Z2607 u116 116),Z6891,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3651,Z7428,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4130,(R Z7665 u116 116),(R u68 Z166 68)⟩,⟨(R u87 Z1160 87),(R Z5398 u90 90),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2013,Z6254,Z2013,Z2013⟩,⟨Z2859,Z7048,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z398 1),Z4400,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1364,(R Z5544 u106 106),Z1364,Z1364⟩,⟨Z2198,(R Z6594 u116 116),Z2198,Z2198⟩,⟨(R u121 Z3040 121),Z7155,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u14 Z663 14),Z4612,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1553,Z5735,Z1553,Z1553⟩,⟨(R u15 Z2410 15),Z6781,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3489,Z7301,Z3489,Z3489⟩⟩,⟨⟨(R u87 Z948 87),Z5112,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u4 Z1827 4),Z5978,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2669,Z6912,Z2669,Z2669⟩,⟨Z3708,Z7456,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,Z7513,(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),Z5173,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1909 117),Z6062,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2740 117),Z6940,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z225,(R Z4270 u90 90),Z7738,Z225⟩,⟨(R (R Z1204 u23 23) u32 32),Z5449,(R (R Z1204 u23 23) u32 32),(R (R Z1204 u23 23) u32 32)⟩,⟨Z2055,Z6350,Z2055,Z2055⟩,⟨(R u57 Z2927 57),Z7073,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z500 15),Z4494,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1396,Z5579,Z1396,Z1396⟩,⟨Z2239,Z6719,Z2239,Z2239⟩,⟨(R (R Z3206 u125 125) u128 128),Z7192,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z718 15),Z4679,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5779 u106 106),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u64 Z2473 64),Z6830,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3569,Z7356,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z88,Z3833,Z7575,Z88⟩,⟨Z1076,(R Z5325 u90 90),Z1076,Z1076⟩,⟨Z1954,Z6134,Z1954,Z1954⟩,⟨(R u53 Z2760 53),Z6989,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z304 u23 23),(R Z4306 u90 90),(R Z7780 u116 116),(R Z304 u23 23)⟩,⟨(R u57 Z1239 57),Z5489,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2077,Z6426,Z2077,Z2077⟩,⟨(R u57 Z2948 57),Z7107,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4537,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1472 u61 61),Z5677,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2275,Z6742,Z2275,Z2275⟩,⟨Z3317,Z7238,Z3317,Z3317⟩⟩,⟨⟨(R u96 Z803 96),Z4715,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1734,Z5812,Z1734,Z1734⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6858,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3595,Z7399,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3879,Z7646,(R u4 Z153 4)⟩,⟨Z1119,(R (R Z5373 u90 90) u106 106),Z1119,Z1119⟩,⟨Z1986,Z6202,Z1986,Z1986⟩,⟨(R u53 Z2807 53),(R Z7025 u116 116),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4374,(R Z7840 u116 116),(R u68 Z365 68)⟩,⟨Z1312,Z5525,Z1312,Z1312⟩,⟨Z2145,Z6514,Z2145,Z2145⟩,⟨(R u57 Z3002 57),Z7131,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z595,(R Z4578 u106 106),Z595,Z595⟩,⟨(R u14 Z1508 14),(R Z5711 u106 106),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u109 Z2334 109),Z6766,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3422,Z7280,Z3422,Z3422⟩⟩,⟨⟨Z890,Z5090,Z890,Z890⟩,⟨Z1796,Z5858,Z1796,Z1796⟩,⟨Z2613,Z6896,Z2613,Z2613⟩,⟨Z3675,Z7435,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4148,(R Z7685 u116 116),(R u68 Z170 68)⟩,⟨(R u87 Z1165 87),(R Z5403 u90 90),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2021,Z6274,Z2021,Z2021⟩,⟨(R u64 Z2879 64),Z7055,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4408,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1373,(R Z5548 u106 106),Z1373,Z1373⟩,⟨Z2212,Z6618,Z2212,Z2212⟩,⟨(R u64 Z3070 64),(R Z7170 u116 116),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),Z4650,(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5747,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6787,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3500,Z7310,Z3500,Z3500⟩⟩,⟨⟨(R u87 Z956 87),Z5134,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u4 Z1834 4),Z5990,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2677,Z6920,Z2677,Z2677⟩,⟨Z3715,Z7465,Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3722,Z7474,(R u1 Z10 1)⟩,⟨(R u4 Z976 4),(R Z5150 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1851 68),Z6010,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2722 53),Z6925,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z176 1),Z4167,(R Z7695 u116 116),(R u1 Z176 1)⟩,⟨(R u87 Z1174 87),(R Z5412 u90 90),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2027,Z6302,Z2027,Z2027⟩,⟨(R Z2908 u116 116),Z7060,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u65 Z431 65),Z4469,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1381,Z5557,Z1381,Z1381⟩,⟨Z2222,(R Z6646 u116 116),Z2222,Z2222⟩,⟨(R (R Z3099 u116 116) u128 128),Z7178,(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z707 15),Z4662,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 Z1633 96),(R Z5757 u106 106),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u109 Z2438 109),Z6797,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3531,Z7333,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3783,Z7525,(R u65 Z33 65)⟩,⟨Z1023,Z5180,Z1023,Z1023⟩,⟨Z1924,Z6082,Z1924,Z1924⟩,⟨(R u117 Z2747 117),Z6956,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u14 Z248 14),(R Z4286 u90 90),Z7749,(R u14 Z248 14)⟩,⟨(R u87 Z1212 87),Z5461,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2061,Z6370,Z2061,Z2061⟩,⟨(R u121 Z2933 121),(R Z7080 u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z535,Z4502,Z535,Z535⟩,⟨(R Z1420 u32 32),Z5660,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2245,(R Z6729 u116 116),Z2245,Z2245⟩,⟨(R u64 (R u63 Z3265 63) 64),Z7197,(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨(R u15 Z723 15),Z4686,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u65 Z1689 65),(R Z5786 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u110 Z2484 110),Z6842,(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3578,Z7364,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3841,Z7602,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1093,(R Z5336 u90 90),Z1093,Z1093⟩,⟨Z1963,Z6149,Z1963,Z1963⟩,⟨(R u117 Z2781 117),(R Z6999 u116 116),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4332 u106 106),(R Z7789 u116 116),(R u4 Z335 4)⟩,⟨(R u121 Z1277 121),Z5495,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2082,Z6462,Z2082,Z2082⟩,⟨(R u57 Z2953 57),Z7115,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4553 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1485,Z5690,Z1485,Z1485⟩,⟨(R Z2289 u106 106),Z6749,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3341,Z7250,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z843 65),Z4724,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1760 u106 106),Z5841,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2576,Z6875,Z2576,Z2576⟩,⟨Z3633,Z7412,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3884,Z7654,(R u4 Z158 4)⟩,⟨Z1125,(R (R Z5380 u90 90) u106 106),Z1125,Z1125⟩,⟨Z2005,Z6222,Z2005,Z2005⟩,⟨(R u63 (R u53 Z2820 53) 63),Z7039,(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4382 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1347,Z5530,Z1347,Z1347⟩,⟨Z2160,Z6550,Z2160,Z2160⟩,⟨(R u57 Z3013 57),Z7138,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4600,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u14 Z1519 14),Z5718,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u110 (R u109 Z2382 109) 110),Z6772,(R u110 (R u109 Z2382 109) 110),(R u110 (R u109 Z2382 109) 110)⟩,⟨Z3451,Z7294,Z3451,Z3451⟩⟩,⟨⟨(R Z915 u90 90),Z5100,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1814,Z5869,Z1814,Z1814⟩,⟨Z2659,Z6905,Z2659,Z2659⟩,⟨Z3684,Z7447,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3727,(R Z7486 u116 116),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),(R Z5155 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1862 68),Z6034,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2728 53),(R Z6930 u116 116),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4174,Z7713,(R u65 Z207 65)⟩,⟨(R u87 Z1178 87),(R Z5421 u106 106),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2032,Z6318,Z2032,Z2032⟩,⟨(R u57 Z2916 57),Z7065,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u14 Z459 14),Z4478,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1388,Z5569,Z1388,Z1388⟩,⟨Z2230,Z6678,Z2230,Z2230⟩,⟨(R (R Z3103 u116 116) u128 128),Z7182,(R (R Z3103 u116 116) u128 128),(R (R Z3103 u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z711 15),Z4666,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u96 Z1638 96),(R Z5770 u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u64 Z2460 64),Z6819,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3546,Z7340,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3799,Z7534,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1058 117),Z5188,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1945 u46 46),Z6110,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2753,Z6973,Z2753,Z2753⟩⟩,⟨⟨(R Z275 u78 78),(R Z4293 u90 90),Z7760,(R Z275 u78 78)⟩,⟨(R u96 Z1219 96),(R Z5469 u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2066,Z6390,Z2066,Z2066⟩,⟨(R u121 Z2938 121),Z7086,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4514 u106 106),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u96 Z1438 96),(R Z5667 u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2264,Z6734,Z2264,Z2264⟩,⟨(R u64 (R u63 Z3270 63) 64),Z7217,(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨(R u15 Z729 15),Z4697,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u65 Z1700 65),Z5800,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u110 Z2491 110),Z6848,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3585,Z7374,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3868,Z7624,(R u4 Z144 4)⟩,⟨Z1101,(R Z5356 u90 90),Z1101,Z1101⟩,⟨(R u110 Z1967 110),(R Z6162 u116 116),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u117 Z2785 117),Z7009,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4353,(R Z7806 u116 116),(R u4 Z345 4)⟩,⟨Z1294,Z5500,Z1294,Z1294⟩,⟨(R u57 Z2093 57),Z6482,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2973 121),Z7120,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4565 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1497 u125 125),Z5695,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2293,Z6754,Z2293,Z2293⟩,⟨Z3355,Z7259,Z3355,Z3355⟩⟩,⟨⟨Z864,(R (R Z5078 u90 90) u106 106),Z864,Z864⟩,⟨(R Z1764 u106 106),Z5847,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2585,Z6886,Z2585,Z2585⟩,⟨Z3645,Z7425,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3903,Z7660,(R u68 Z163 68)⟩,⟨(R u87 Z1156 87),(R Z5387 u90 90),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2010,Z6242,Z2010,Z2010⟩,⟨(R u117 Z2844 117),Z7044,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z384,Z4396,Z384,Z384⟩,⟨Z1353,Z5539,Z1353,Z1353⟩,⟨Z2193,Z6578,Z2193,Z2193⟩,⟨(R u121 Z3028 121),(R Z7143 u116 116),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u14 Z657 14),Z4606,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1535,Z5722,Z1535,Z1535⟩,⟨(R u63 Z2407 63),(R Z6777 u116 116),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3458,Z7298,Z3458,Z3458⟩⟩,⟨⟨(R Z940 u23 23),Z5109,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1818,Z5966,Z1818,Z1818⟩,⟨Z2665,Z6909,Z2665,Z2665⟩,⟨Z3692,Z7453,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,Z7509,(R u65 Z25 65)⟩,⟨(R u4 Z990 4),Z5162,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1903 117),Z6050,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6936,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4254 u90 90),Z7733,(R u65 Z214 65)⟩,⟨Z1182,Z5429,Z1182,Z1182⟩,⟨Z2044,Z6337,Z2044,Z2044⟩,⟨(R u57 Z2921 57),Z7070,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4488,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1392,Z5574,Z1392,Z1392⟩,⟨Z2236,Z6714,Z2236,Z2236⟩,⟨(R u110 Z3201 110),Z7189,(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨(R u15 Z715 15),Z4674,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u96 Z1646 96),(R Z5775 u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u64 Z2464 64),Z6826,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3563,Z7347,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3808,(R Z7564 u116 116),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5320 u90 90),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R Z1949 u46 46),Z6126,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2757 53),Z6979,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4302 u90 90),(R Z7774 u116 116),(R Z280 u78 78)⟩,⟨(R u96 Z1226 96),Z5478,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2072,Z6414,Z2072,Z2072⟩,⟨(R (R u121 Z2945 121) u125 125),Z7096,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u4 Z551 4),Z4528,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1469 u61 61),Z5673,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2268,Z6738,Z2268,Z2268⟩,⟨(R u64 Z3278 64),Z7232,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4712,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1723,Z5807,Z1723,Z1723⟩,⟨(R Z2505 u128 128),Z6853,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3591,(R Z7386 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3876,Z7643,(R u4 Z150 4)⟩,⟨Z1113,(R Z5369 u90 90),Z1113,Z1113⟩,⟨Z1977,Z6182,Z1977,Z1977⟩,⟨(R u117 Z2789 117),Z7019,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4358,(R Z7830 u116 116),(R u4 Z352 4)⟩,⟨Z1305,Z5521,Z1305,Z1305⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6498,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2999,(R Z7126 u116 116),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z589 68),(R Z4573 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1505,Z5703,Z1505,Z1505⟩,⟨(R u110 (R u109 Z2325 109) 110),Z6761,(R u110 (R u109 Z2325 109) 110),(R u110 (R u109 Z2325 109) 110)⟩,⟨Z3382,Z7266,Z3382,Z3382⟩⟩,⟨⟨Z885,(R Z5085 u90 90),Z885,Z885⟩,⟨Z1788,Z5854,Z1788,Z1788⟩,⟨(R Z2608 u116 116),Z6892,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3671,Z7431,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4134,Z7670,(R u68 Z167 68)⟩,⟨(R u87 Z1161 87),(R Z5399 u90 90),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2014,Z6262,Z2014,Z2014⟩,⟨(R u64 Z2876 64),Z7050,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4405,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1367,(R Z5545 u106 106),Z1367,Z1367⟩,⟨Z2200,Z6602,Z2200,Z2200⟩,⟨(R u121 Z3041 121),Z7160,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u14 Z664 14),Z4613,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u15 Z1565 15),Z5736,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6782,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3491,Z7302,Z3491,Z3491⟩⟩,⟨⟨(R u87 Z950 87),Z5113,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u4 Z1828 4),Z5982,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2671,Z6914,Z2671,Z2671⟩,⟨Z3710,Z7458,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3775,Z7516,(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),Z5174,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6066,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2741 117),Z6941,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z228,(R (R Z4273 u90 90) u106 106),(R Z7739 u116 116),Z228⟩,⟨(R (R Z1207 u23 23) u32 32),Z5450,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2056,Z6354,Z2056,Z2056⟩,⟨(R u57 Z2928 57),Z7074,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4497,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1398,Z5581,Z1398,Z1398⟩,⟨Z2240,Z6721,Z2240,Z2240⟩,⟨(R u64 (R u63 Z3219 63) 64),Z7193,(R u64 (R u63 Z3219 63) 64),(R u64 (R u63 Z3219 63) 64)⟩⟩,⟨⟨(R u15 Z719 15),Z4680,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5780 u106 106),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u64 Z2474 64),Z6834,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3570,Z7357,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3835,(R Z7576 u116 116),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1077,(R Z5328 u90 90),Z1077,Z1077⟩,⟨(R u110 Z1955 110),Z6138,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u53 Z2761 53),Z6992,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u87 Z317 87),Z4321,Z7782,(R u87 Z317 87)⟩,⟨(R u57 Z1242 57),Z5490,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2078,Z6430,Z2078,Z2078⟩,⟨(R u57 Z2949 57),Z7108,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4538,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1473 u61 61),Z5678,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2276,Z6743,Z2276,Z2276⟩,⟨Z3319,Z7239,Z3319,Z3319⟩⟩,⟨⟨(R u96 Z804 96),Z4716,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1735,Z5814,Z1735,Z1735⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6860,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3596,Z7400,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3880,Z7647,(R u4 Z154 4)⟩,⟨Z1120,(R (R Z5375 u90 90) u106 106),Z1120,Z1120⟩,⟨Z1995,Z6206,Z1995,Z1995⟩,⟨(R u63 (R u53 Z2808 53) 63),Z7028,(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨(R u68 Z366 68),Z4376,(R Z7846 u116 116),(R u68 Z366 68)⟩,⟨Z1313,Z5526,Z1313,Z1313⟩,⟨Z2151,(R Z6526 u116 116),Z2151,Z2151⟩,⟨(R u57 Z3003 57),Z7132,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z599,(R Z4581 u106 106),Z599,Z599⟩,⟨Z1509,(R Z5712 u106 106),Z1509,Z1509⟩,⟨(R u109 Z2336 109),Z6767,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3424,(R Z7281 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z897,Z5095,Z897,Z897⟩,⟨Z1797,Z5860,Z1797,Z1797⟩,⟨Z2623,Z6898,Z2623,Z2623⟩,⟨Z3677,Z7439,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4150 u106 106),Z7688,(R u68 Z171 68)⟩,⟨(R u87 Z1166 87),(R Z5404 u90 90),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2022,Z6282,Z2022,Z2022⟩,⟨Z2895,Z7056,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z424 65),Z4410,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1375,(R Z5549 u106 106),Z1375,Z1375⟩,⟨Z2214,(R Z6622 u116 116),Z2214,Z2214⟩,⟨(R u64 Z3071 64),Z7173,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),Z4653,(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨(R u96 Z1580 96),Z5748,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6788,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3505,Z7311,Z3505,Z3505⟩⟩,⟨⟨(R u87 Z961 87),Z5135,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u4 Z1836 4),Z5994,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2679,Z6921,Z2679,Z2679⟩,⟨Z3716,(R Z7466 u116 116),Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33665 ok33665)
