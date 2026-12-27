import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s35184 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211609) (lf 103364025614356) (lf 155653)) (node (lf 3288670245) (lf 1135039056553410672) (lf 8117423179721670639676) (lf 3288670245)) (node (lf 8707854109071898132620) (lf 1026943867054456886) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958059) (lf 15235252284) (lf 1958059) (lf 1958059))) (node (node (lf 11476770955) (lf 3539327) (lf 104463671476246) (lf 11476770955)) (node (lf 3691421747) (lf 139651667968076) (lf 3691421747) (lf 3691421747)) (node (lf 48933972369429) (lf 9150548943038434689100) (lf 48933972369429) (lf 48933972369429)) (node (lf 974931) (lf 6936696424625011425292) (lf 974931) (lf 974931))) (node (node (lf 5704425491) (lf 1116988374025961518) (lf 7969732118148251156512) (lf 5704425491)) (node (lf 8389107765) (lf 7896044228741662457902) (lf 8389107765) (lf 8389107765)) (node (lf 68725718556749) (lf 9372081014206750490710) (lf 68725718556749) (lf 68725718556749)) (node (lf 1121531563521933496) (lf 6124994650483552600078) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 4093812749) (lf 1035940073541779532) (lf 7674737337554715590692) (lf 4093812749)) (node (lf 118211393151171) (lf 1144026463994478644) (lf 118211393151171) (lf 118211393151171)) (node (lf 57731273252903) (lf 1022405086409916438) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309861) (lf 108861181181966) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597579) (lf 3359079) (lf 8117504222524730900500) (lf 1597579)) (node (lf 8560118009301034123428) (lf 126455514972206) (lf 8117450202418946539582) (lf 8560118009301034123428)) (node (lf 16040730831) (lf 7896125300132025040954) (lf 16040730831) (lf 16040730831)) (node (lf 15906676941) (lf 1022438076188426328) (lf 15906676941) (lf 15906676941))) (node (node (lf 1171471) (lf 13690830853) (lf 7231844337501482516506) (lf 1171471)) (node (lf 93091568007182266614972436) (lf 17046683732) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12618104419557713690646) (lf 9372081008709192351820) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2007157) (lf 8117360102938608271372) (lf 2007157) (lf 2007157))) (node (node (lf 963853893275631750) (lf 126452763508788) (lf 7674674284960909033504) (lf 963853893275631750)) (node (lf 17114325167) (lf 9298086850338686091310) (lf 17114325167) (lf 17114325167)) (node (lf 2089175) (lf 9372063007504822370404) (lf 2089175) (lf 2089175)) (node (lf 139104597410012) (lf 7674539167076483022862) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 4228046863) (lf 117656804573268) (lf 7231979452087373643814) (lf 4228046863)) (node (lf 7047028805) (lf 1035951066443415604) (lf 7047028805) (lf 7047028805)) (node (lf 9076870067985174806694) (lf 1022435873004388378) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424565) (lf 6493947549655459119124) (lf 3424565) (lf 3424565)))) (node (node (node (lf 188423) (lf 3441009) (lf 84672461881366) (lf 188423)) (node (lf 34637770711055) (lf 12482723894) (lf 114362363281476) (lf 34637770711055)) (node (lf 62128917192721) (lf 8265105217603160948794) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194319) (lf 5682263784414951669772) (lf 16175194319) (lf 16175194319))) (node (node (lf 5435957263) (lf 15301640199) (lf 6936804518712649908250) (lf 5435957263)) (node (lf 66524279136281) (lf 136354743648356) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526963769429) (lf 9150621001731984375886) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523817079) (lf 7969849200743446724620) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805780631) (lf 113258757996598) (lf 7674737335355692335136) (lf 10805780631)) (node (lf 104465954111648) (lf 9298167915131978907694) (lf 104465954111648) (lf 104465954111648)) (node (lf 15101272273) (lf 1022425976460066828) (lf 15101272273) (lf 15101272273)) (node (lf 3416479) (lf 7010501416418004992014) (lf 3416479) (lf 3416479))) (node (node (lf 11476967587) (lf 1035945570965700694) (lf 7010609521500759752752) (lf 11476967587)) (node (lf 13758980291) (lf 918836583665713206) (lf 13758980291) (lf 13758980291)) (node (lf 132506789404873) (lf 1022408385884373028) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473723) (lf 7231844334202947633172) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1187973) (lf 3539321) (lf 7010510428015306260502) (lf 1187973)) (node (lf 8781505959783715651750) (lf 123157785346106) (lf 127557845188696) (lf 8781505959783715651750)) (node (lf 8855446076609906966728) (lf 9372080998813587701818) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192074417) (lf 7010438364923710062604) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14027202705) (lf 95666437537838) (lf 8117450182627737239578) (lf 14027202705)) (node (lf 105016045559979) (lf 1116988373152989230) (lf 105016045559979) (lf 105016045559979)) (node (lf 9150593986187843141784) (lf 1117024657037197396) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2039929) (lf 127552744914956) (lf 2039929) (lf 2039929))) (node (node (lf 2214813717) (lf 102263507550266) (lf 7010555471708161441828) (lf 2214813717)) (node (lf 125907571876035) (lf 136347495350324) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731139018789) (lf 1022405086275698708) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227925) (lf 8560081961807954444302) (lf 3227925) (lf 3227925))) (node (node (lf 1368103) (lf 1035953267681312868) (lf 8117414170323392626744) (lf 1368103)) (node (lf 121509793849541) (lf 963883575726948406) (lf 121509793849541) (lf 121509793849541)) (node (lf 9150666052578913616040) (lf 1022420481317765168) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3440975) (lf 7969786154746709934100) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 7969849205141493235732) (lf 548883)) (node (lf 7046832169) (lf 1144050653720461432) (lf 8117450201319434911804) (lf 7046832169)) (node (lf 44535523106831) (lf 1144037459110920246) (lf 44535523106831) (lf 44535523106831)) (node (lf 1071986468854513834) (lf 15235268670) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 13624270987) (lf 139647037456389) (lf 108861718052886) (lf 13624270987)) (node (lf 3691405347) (lf 125358150811726) (lf 3691405347) (lf 3691405347)) (node (lf 51132995510293) (lf 8486511192379956658252) (lf 51132995510293) (lf 51132995510293)) (node (lf 111830139851395718072385586) (lf 7674566187574735667212) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 83418980840614172431630340) (lf 1144009971790233646) (lf 7010510433512864399392) (lf 83418980840614172431630340)) (node (lf 34638576148527) (lf 9150422825756193669166) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305037) (lf 9371972933313251541088) (lf 15101305037) (lf 15101305037)) (node (lf 1121530463204868280) (lf 7231799294908138962958) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10478164998020239933460) (lf 1135019264605519877) (lf 118758262374436) (lf 10478164998020239933460)) (node (lf 7896134315035445444742) (lf 1035941170838618164) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563297027211302) (lf 1022420479572934678) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3408175) (lf 118756785979406) (lf 3408175) (lf 3408175)))) (node (node (node (lf 7158066364012550996100) (lf 3506535) (lf 8560280123490093989908) (lf 7158066364012550996100)) (node (lf 3959775243) (lf 442420) (lf 108864402407486) (lf 3959775243)) (node (lf 16040714439) (lf 9298077849736501100602) (lf 16040714439) (lf 16040714439)) (node (lf 7584211047) (lf 1044959922884509788) (lf 7584211047) (lf 7584211047))) (node (node (lf 81605370723237347941498886) (lf 13825515598) (lf 8117288053041151606810) (lf 81605370723237347941498886)) (node (lf 34638441930775) (lf 131955757547606) (lf 34638441930775) (lf 34638441930775)) (node (lf 16577667287) (lf 1135020364117213262) (lf 16577667287) (lf 16577667287)) (node (lf 8121131061) (lf 7231952416195958210572) (lf 8121131061) (lf 8121131061))) (node (node (lf 1253401) (lf 136348368306228) (lf 7674692299359418548256) (lf 1253401)) (node (lf 12819341489) (lf 1035923578652622894) (lf 12819341489) (lf 12819341489)) (node (lf 1843297) (lf 9372063008604333998182) (lf 1843297) (lf 1843297)) (node (lf 1139544861982818492) (lf 6125039686479826386958) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1288063580436086798) (lf 125353386082388) (lf 104464745218086) (lf 1288063580436086798)) (node (lf 13490512069) (lf 1035953265466703924) (lf 13490512069) (lf 13490512069)) (node (lf 57731273498697) (lf 1022407286104293408) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408183) (lf 7231817312605183361044) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1237127) (lf 3359091) (lf 6936696430122569564182) (lf 1237127)) (node (lf 91277957943849737030778894) (lf 14362001462) (lf 8117504250012521594950) (lf 91277957943849737030778894)) (node (lf 101553901350691461164236816) (lf 9371909862027747311674) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16040911023) (lf 6789068428839538032652) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288604689) (lf 15436144742) (lf 101165404979226) (lf 3288604689)) (node (lf 11511308765289616048152) (lf 138553901154406) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103972048106303450790821912) (lf 1135024762163740756) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8523800679) (lf 8117450174931155845132) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416393365) (lf 123154228576310) (lf 7969930276531855818784) (lf 12416393365)) (node (lf 5570601027) (lf 8855473078959908634670) (lf 5570601027) (lf 5570601027)) (node (lf 123709890896033) (lf 1044959917515800588) (lf 123709890896033) (lf 123709890896033)) (node (lf 3383707) (lf 6936723447322287325198) (lf 3383707) (lf 3383707))) (node (node (lf 12013887651) (lf 1135024762768031830) (lf 8117423173124600873008) (lf 12013887651)) (node (lf 1663171) (lf 1008908577555300406) (lf 1663171) (lf 1663171)) (node (lf 136905372803301) (lf 1044959919126413348) (lf 136905372803301) (lf 136905372803301)) (node (lf 3547567) (lf 8117288049742616723476) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1253521) (lf 3391869) (lf 7010555464011580047382) (lf 1253521)) (node (lf 8781505959233624260750) (lf 136351925076026) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8855446076609906933904) (lf 9298086866831360507980) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507057660081) (lf 6493947545257412608012) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10134659219) (lf 837765197262700590) (lf 108861986488346) (lf 10134659219)) (node (lf 105015911276715) (lf 918829986595913774) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810587) (lf 1144052852273938516) (lf 1810587) (lf 1810587)) (node (lf 13872496543863466164280) (lf 6124985643284297842702) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1812111373) (lf 1035930177802911802) (lf 7010591500505180471332) (lf 1812111373)) (node (lf 1026930679425286276) (lf 927843783054671924) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 134706081112293) (lf 1022413882368851988) (lf 134706081112293) (lf 134706081112293)) (node (lf 3211543) (lf 7305757407988951777294) (lf 3211543) (lf 3211543))) (node (node (lf 56628540203047) (lf 1117018060839911524) (lf 8560145035292481929272) (lf 56628540203047)) (node (lf 130306155323589) (lf 1135020364117164086) (lf 130306155323589) (lf 130306155323589)) (node (lf 892971) (lf 1022435874480783408) (lf 892971) (lf 892971)) (node (lf 3342673) (lf 7010591491709087449108) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 7305793440084505690132) (lf 1335429)) (node (lf 12416524455) (lf 11677384750) (lf 8117504244514963456060) (lf 12416524455)) (node (lf 12322920481182758518798) (lf 1117019159478976566) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7584194637) (lf 1022435875957178438) (lf 7584194637) (lf 7584194637))) (node (node (lf 1155085) (lf 1089588) (lf 118757322850326) (lf 1155085)) (node (lf 31339638579237) (lf 139651802185806) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726246480931749908) (lf 8855464088253328293964) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007219) (lf 7010501415318493364236) (lf 2007219) (lf 2007219))) (node (node (lf 10201768068) (lf 112159112134708) (lf 91270202834976) (lf 10201768068)) (node (lf 69823216705583) (lf 8265060175009817395246) (lf 69823216705583) (lf 69823216705583)) (node (lf 138553499295948) (lf 9298240000213807661152) (lf 138553499295948) (lf 138553499295948)) (node (lf 2072701) (lf 8117243010447808053262) (lf 2072701) (lf 2072701))) (node (node (lf 2214813711) (lf 963883579015348302) (lf 8117360117232259432486) (lf 2214813711)) (node (lf 8486466157489704943750) (lf 131948912214068) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805324288167) (lf 1044959918186889238) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522863) (lf 5903633724897170210836) (lf 3522863) (lf 3522863)))) (node (node (node (lf 303109) (lf 3309929) (lf 6493947550754970746902) (lf 303109)) (node (lf 11745452171) (lf 688180) (lf 8560262132181328658494) (lf 11745452171)) (node (lf 1712209) (lf 8412643141396086767674) (lf 1712209) (lf 1712209)) (node (lf 8523735143) (lf 5460875833932270125068) (lf 8523735143) (lf 8523735143))) (node (node (lf 927820697673220230) (lf 688135) (lf 6789149501329412243482) (lf 927820697673220230)) (node (lf 34638307581975) (lf 125359358771296) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430036119) (lf 9298122896727891165262) (lf 14430036119) (lf 14430036119)) (node (lf 7852564565) (lf 7010609501709550452748) (lf 7852564565) (lf 7852564565))) (node (node (lf 5972893719) (lf 139646432870405) (lf 7674701306558673305632) (lf 5972893719)) (node (lf 12819243169) (lf 8265105211006091182126) (lf 12819243169) (lf 12819243169)) (node (lf 53332287299617) (lf 1022399588180606988) (lf 53332287299617) (lf 53332287299617)) (node (lf 1720444884832141374) (lf 7010483402019495477262) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 270353) (lf 136348368306260) (lf 8117504232420335550502) (lf 270353)) (node (lf 14027399365) (lf 1080990361923141684) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642341) (lf 1022420480244023328) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522871) (lf 8559982885914686996500) (lf 3522871) (lf 3522871)))) (node (node (node (lf 598033) (lf 3506547) (lf 7674566193072293806102) (lf 598033)) (node (lf 97318524477583) (lf 16107044918) (lf 120959567364166) (lf 97318524477583)) (node (lf 132505178595473) (lf 9298167921729048674362) (lf 132505178595473) (lf 132505178595473)) (node (lf 1974385) (lf 7305577262904345001996) (lf 1974385) (lf 1974385))) (node (node (lf 10805715087) (lf 16912449541) (lf 8560136011600552755226) (lf 10805715087)) (node (lf 1531963) (lf 139654083887216) (lf 1531963) (lf 1531963)) (node (lf 136903762043081) (lf 1135030259721961556) (lf 136903762043081) (lf 136903762043081)) (node (lf 7986798647) (lf 8117459182130410602508) (lf 7986798647) (lf 7986798647))) (node (node (lf 14564139161) (lf 131950455947318) (lf 8560262115688654241824) (lf 14564139161)) (node (lf 13624729795) (lf 9372026949020989390894) (lf 13624729795) (lf 13624729795)) (node (lf 843875) (lf 1022401787338113038) (lf 843875) (lf 843875)) (node (lf 3260681) (lf 7969741115451901263886) (lf 3260681) (lf 3260681))) (node (node (lf 55528894308389) (lf 1026943869403299936) (lf 107763951239216) (lf 55528894308389)) (node (lf 51132727140421) (lf 112155823800374) (lf 51132727140421) (lf 51132727140421)) (node (lf 136904835899561) (lf 1022420480646676518) (lf 136904835899561) (lf 136904835899561)) (node (lf 3342661) (lf 7231862348601457147924) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646745) (lf 3506557) (lf 7969822184643240591382) (lf 1646745)) (node (lf 1369155862660448272) (lf 13690896460) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 5704933443) (lf 1026932871938080844) (lf 5704933443) (lf 5704933443)) (node (lf 8892402629997261095088) (lf 7674539165976971395084) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10403111059) (lf 963865986695086126) (lf 118757591285786) (lf 10403111059)) (node (lf 855787295844221082) (lf 1026916379263418414) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 120960373571738) (lf 9298167937122211463254) (lf 120960373571738) (lf 120960373571738)) (node (lf 136905775456473) (lf 7010429358823966933006) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6241345549) (lf 1144016568860000314) (lf 101166076067876) (lf 6241345549)) (node (lf 56630687899719) (lf 1080966172666970164) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108474179749) (lf 1022431474555158548) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440925) (lf 7674701296663068655630) (lf 3440925) (lf 3440925))) (node (node (lf 1035920284480454790) (lf 1080990363466727526) (lf 8117459206319666413624) (lf 1035920284480454790)) (node (lf 130306155323533) (lf 138546787287094) (lf 130306155323533) (lf 130306155323533)) (node (lf 614443) (lf 1022421581366280248) (lf 614443) (lf 614443)) (node (lf 3473749) (lf 8117396136133673811988) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335431) (lf 3391845) (lf 107762072190996) (lf 1335431)) (node (lf 15637749925) (lf 11677630510) (lf 120958896275516) (lf 15637749925)) (node (lf 114912858300559) (lf 1135043453861691446) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177957) (lf 1022435876628267088) (lf 16175177957) (lf 16175177957))) (node (node (lf 79174300680324) (lf 1105974) (lf 6493974574551758274586) (lf 79174300680324)) (node (lf 31339638464533) (lf 15435874388) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587159) (lf 9150621000632472748108) (lf 48934106587159) (lf 48934106587159)) (node (lf 1859795) (lf 7010510422517748121612) (lf 1859795) (lf 1859795))) (node (node (lf 5838921751) (lf 123154228576308) (lf 7969786161343779700768) (lf 5838921751)) (node (lf 8523341879) (lf 927837186387722286) (lf 8523341879) (lf 8523341879)) (node (lf 15101255887) (lf 9371981942711529554020) (lf 15101255887) (lf 15101255887)) (node (lf 14020088513050138345532) (lf 6493947546356924235790) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 4228128783) (lf 1135020364721520718) (lf 7010609516003201613862) (lf 4228128783)) (node (lf 5973286983) (lf 1080981565829988404) (lf 5973286983) (lf 5973286983)) (node (lf 9076870068535266394310) (lf 1022418280818081818) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260721) (lf 7969669061156398088212) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1351813) (lf 3457387) (lf 7231817313704694988822) (lf 1351813)) (node (lf 1433647) (lf 15435874356) (lf 7674737355146901635140) (lf 1433647)) (node (lf 53331750412305) (lf 963872580610719802) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523735087) (lf 7010402336126691033100) (lf 8523735087) (lf 8523735087))) (node (node (lf 1187857) (lf 15033475168) (lf 7305703371390492999706) (lf 1187857)) (node (lf 1515577) (lf 138553498501216) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 9298167932724164952142) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712114405) (lf 8560136003903971360780) (lf 16712114405) (lf 16712114405))) (node (node (lf 3825475609) (lf 102263641554998) (lf 104464342564896) (lf 3825475609)) (node (lf 12416589985) (lf 9371909855430677545006) (lf 12416589985) (lf 12416589985)) (node (lf 12986944727638820388896) (lf 1022408384273760268) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 17114718399) (lf 8117288046444081840142) (lf 17114718399) (lf 17114718399))) (node (node (lf 15100813457) (lf 139646903238740) (lf 127554489745446) (lf 15100813457)) (node (lf 15638077641) (lf 1117024657037197364) (lf 15638077641) (lf 15638077641)) (node (lf 108807751488355205353373736) (lf 1022435873407041568) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3309881) (lf 6493974571253223391252) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1187975) (lf 3408249) (lf 87970996813846) (lf 1187975)) (node (lf 105015105904783) (lf 112162668904506) (lf 120960238452816) (lf 105015105904783)) (node (lf 123709085556881) (lf 9371972912422530613306) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488510992432) (lf 8559955859918876213260) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879456909) (lf 17046683655) (lf 7674701303260138422298) (lf 11879456909)) (node (lf 94905178124558541550600218) (lf 837765192095268910) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1117015867454570696) (lf 1117018059967332436) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16712130775) (lf 114358605185036) (lf 16712130775) (lf 16712130775))) (node (node (lf 3959644171) (lf 139646903238710) (lf 127554087092256) (lf 3959644171)) (node (lf 55530505183301) (lf 113254932594740) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892579) (lf 1022431474152505358) (lf 1892579) (lf 1892579)) (node (lf 3244301) (lf 6936768483318561112078) (lf 3244301) (lf 3244301))) (node (node (lf 1026913085091496068) (lf 1135030260460388448) (lf 118759067680816) (lf 1026913085091496068)) (node (lf 59929625468941) (lf 1080976068271767606) (lf 59929625468941) (lf 59929625468941)) (node (lf 9150666052579048063144) (lf 1022438072832983078) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3342663) (lf 7010510426915794632724) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2885787659) (lf 3408255) (lf 7674701301061115166742) (lf 2885787659)) (node (lf 16174686377) (lf 126457528238156) (lf 16174686377) (lf 16174686377)) (node (lf 1728707) (lf 1135019264605585484) (lf 1728707) (lf 1728707)) (node (lf 974965) (lf 84671790792716) (lf 974965) (lf 974965))) (node (node (lf 14161240211) (lf 1026916381478387758) (lf 6493992592248802672672) (lf 14161240211)) (node (lf 1548349) (lf 1144009971319881774) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 9371981935014948159574) (lf 6510321749) (lf 6510321749)) (node (lf 136905641238713) (lf 8559955861018387841038) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6241394709) (lf 1008918475777507404) (lf 7231979450987862016036) (lf 6241394709)) (node (lf 98531217785703672605851654) (lf 112155823800372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8707908163813707907236) (lf 1044959918052671508) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3490079) (lf 104463134605326) (lf 3490079) (lf 3490079))) (node (node (lf 2751782949) (lf 1135033558995271782) (lf 120958627840056) (lf 2751782949)) (node (lf 130306960629901) (lf 1035945568885194806) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941707) (lf 1022421581634715708) (lf 1941707) (lf 1941707)) (node (lf 3424599) (lf 7674692292762348781588) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 548869) (lf 3227993) (lf 7231979442191768993812) (lf 548869)) (node (lf 3825541157) (lf 1144046255808168048) (lf 8560145037491505184828) (lf 3825541157)) (node (lf 8707854107422429315212) (lf 1035951066443415606) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859787) (lf 972881979761164350) (lf 1859787) (lf 1859787))) (node (node (lf 13624254603) (lf 1089543) (lf 7969885235038023893014) (lf 13624254603)) (node (lf 3959857203) (lf 13825114190) (lf 3959857203) (lf 3959857203)) (node (lf 51133264076869) (lf 9298122895628379537484) (lf 51133264076869) (lf 51133264076869)) (node (lf 974899) (lf 7010483400919983849484) (lf 974899) (lf 974899))) (node (node (lf 3556974613) (lf 1116988374160179246) (lf 90170691190816) (lf 3556974613)) (node (lf 16980091067) (lf 8264979110216524578862) (lf 16980091067) (lf 16980091067)) (node (lf 6241820749) (lf 8486529217773582450784) (lf 6241820749) (lf 6241820749)) (node (lf 1121531563521802424) (lf 6493929531958414721038) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6241296397) (lf 1080976069681348684) (lf 108862657576996) (lf 6241296397)) (node (lf 127007486173379) (lf 113255335444532) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563847118798918) (lf 1022408384944848918) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326245) (lf 8117504219226196017166) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335443) (lf 3408231) (lf 114359142055956) (lf 1335443)) (node (lf 1400875) (lf 131953073193006) (lf 8560172060188781084734) (lf 1400875)) (node (lf 14027448463) (lf 8265060181606887161914) (lf 14027448463) (lf 14027448463)) (node (lf 16980484301) (lf 1044959922616074328) (lf 16980484301) (lf 16980484301))) (node (node (lf 3154255887) (lf 13691297868) (lf 7305631313796454940698) (lf 3154255887)) (node (lf 93091568025196665124454420) (lf 123159664394326) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12618104419007622332438) (lf 1008919572671791182) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389599349) (lf 96766418878476) (lf 8389599349) (lf 8389599349))) (node (node (lf 963853893275631750) (lf 131948911951877) (lf 7969822190140798730272) (lf 963853893275631750)) (node (lf 140200551866543) (lf 963865983540953134) (lf 140200551866543) (lf 140200551866543)) (node (lf 2089167) (lf 9298240003512342544486) (lf 2089167) (lf 2089167)) (node (lf 139104597409980) (lf 7969687072256372719630) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 1288047087359016974) (lf 123154228576340) (lf 7969849215037097885734) (lf 1288047087359016974)) (node (lf 5973352521) (lf 1080987063388209204) (lf 5973352521) (lf 5973352521)) (node (lf 1908841) (lf 1022438072027676698) (lf 1908841) (lf 1908841)) (node (lf 3473717) (lf 6789095454835348815892) (lf 3473717) (lf 3473717)))) (node (node (node (lf 319495) (lf 3457393) (lf 6051252714582900473878) (lf 319495)) (node (lf 91277957943850287122169894) (lf 13690830902) (lf 118760409858116) (lf 91277957943850287122169894)) (node (lf 101553310987325458780586000) (lf 8855401027962940342330) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175194287) (lf 5903624713299868942348) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214731789) (lf 15301927012) (lf 7010591495007622332442) (lf 2214731789)) (node (lf 11511025036863824265240) (lf 138553766936676) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332287332377) (lf 9298194954321929224270) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121147495) (lf 8117423153333391573004) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416393367) (lf 8926167094) (lf 7969885240535582031904) (lf 12416393367)) (node (lf 103366442483872) (lf 9371954891426951331886) (lf 103366442483872) (lf 103366442483872)) (node (lf 15101272225) (lf 1022431474018287628) (lf 15101272225) (lf 15101272225)) (node (lf 3482023) (lf 7674584203072756809742) (lf 3482023) (lf 3482023))) (node (node (lf 12013838499) (lf 1035945571099918422) (lf 8117414165925346115632) (lf 12013838499)) (node (lf 1679563) (lf 927843783054671926) (lf 1679563) (lf 1679563)) (node (lf 132506789404841) (lf 1022418281489170468) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506491) (lf 7305631310497920057364) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1253509) (lf 3187075) (lf 7969741119849947774998) (lf 1253509)) (node (lf 8781442908838841073806) (lf 125356808634426) (lf 127558113624156) (lf 8781442908838841073806)) (node (lf 8265082710607389065360) (lf 8412643151291691417676) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507191877809) (lf 7969669056758351577100) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7674638256168252850316) (lf 95661135872007) (lf 107762474844186) (lf 7674638256168252850316)) (node (lf 105016045559963) (lf 1135002771930906670) (lf 105016045559963) (lf 105016045559963)) (node (lf 1117015867454455960) (lf 1135039055815114836) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 66528305946681) (lf 5534689832924518449166) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 2214813709) (lf 963872583764852794) (lf 8117360116132747804708) (lf 2214813709)) (node (lf 125907840311491) (lf 138546787041332) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280644) (lf 1022407285298987028) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277077) (lf 96766553096206) (lf 3277077) (lf 3277077))) (node (node (lf 30239724216359) (lf 1080989263820882020) (lf 103366441533496) (lf 30239724216359)) (node (lf 112713566560397) (lf 1008919572671742006) (lf 112713566560397) (lf 112713566560397)) (node (lf 909421) (lf 1022424879364341808) (lf 909421) (lf 909421)) (node (lf 3457359) (lf 8117360107336654782484) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 8117423157731438084116) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 1144050653854679160) (lf 107764756545596) (lf 7046897705)) (node (lf 43435743043599) (lf 1117018059967332406) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941613) (lf 1022425980218163268) (lf 1941613) (lf 1941613))) (node (node (lf 11476885643) (lf 11678031918) (lf 8117504223624242528278) (lf 11476885643)) (node (lf 12550824099) (lf 126457662455886) (lf 12550824099) (lf 12550824099)) (node (lf 102762974726248130400632900) (lf 9298167931624653324364) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023669) (lf 7969714092754625363980) (lf 2023669) (lf 2023669))) (node (node (lf 83572884127876) (lf 1144009971924451374) (lf 7674593220167616217120) (lf 83572884127876)) (node (lf 4228341815) (lf 9297996778346138517550) (lf 4228341815) (lf 4228341815)) (node (lf 16980386013) (lf 8855473106447699329120) (lf 16980386013) (lf 16980386013)) (node (lf 1024123) (lf 7305586271203111387150) (lf 1024123) (lf 1024123))) (node (node (lf 10478164998020239933452) (lf 1135019265344110668) (lf 120957285662756) (lf 10478164998020239933452)) (node (lf 8486430125394151096454) (lf 1080977167783411764) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777095) (lf 1022431474689376278) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440943) (lf 120955809267726) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1089541) (lf 3539303) (lf 120956211920916) (lf 1089541)) (node (lf 10994520702000933650442) (lf 12482723892) (lf 8560226103384309628990) (lf 10994520702000933650442)) (node (lf 13893165199) (lf 9371864826031473524794) (lf 13893165199) (lf 13893165199)) (node (lf 8523751535) (lf 14764761180) (lf 8523751535) (lf 8523751535))) (node (node (lf 113811198713999) (lf 13825064967) (lf 87971265249306) (lf 113811198713999)) (node (lf 31339772698647) (lf 136353804124246) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384919) (lf 1144027563506171982) (lf 14564384919) (lf 14564384919)) (node (lf 8389566565) (lf 7674674273965792755724) (lf 8389566565) (lf 8389566565))) (node (node (lf 1677910037) (lf 136347495333895) (lf 8117414157129253093408) (lf 1677910037)) (node (lf 12819341473) (lf 1080959575597416494) (lf 12819341473) (lf 12819341473)) (node (lf 53332555800657) (lf 9298276037806919712880) (lf 53332555800657) (lf 53332555800657)) (node (lf 2089087) (lf 6493974567954688507918) (lf 2089087) (lf 2089087))) (node (node (lf 1288063580033433614) (lf 126452763508820) (lf 107763280150566) (lf 1288063580033433614)) (node (lf 14027399367) (lf 1080989262411497524) (lf 14027399367) (lf 14027399367)) (node (lf 57731273498665) (lf 1022408385615937568) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424567) (lf 7674539170375017906196) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1368199) (lf 3391859) (lf 7010483406417541988374) (lf 1368199)) (node (lf 97318524510375) (lf 15033172022) (lf 114362497499206) (lf 97318524510375)) (node (lf 132505178595533) (lf 8412724206189379584058) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114718415) (lf 6936642381429482881036) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436088337) (lf 16107217008) (lf 7010609509406131847194) (lf 5436088337)) (node (lf 16711622825) (lf 139653412798566) (lf 16711622825) (lf 16711622825)) (node (lf 103972048137830297584074776) (lf 1026943867054456916) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8523800663) (lf 107761535320076) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563877013) (lf 123154362794038) (lf 8117504229121800667168) (lf 14563877013)) (node (lf 13356277955) (lf 9298194936729743179822) (lf 13356277955) (lf 13356277955)) (node (lf 123709622460577) (lf 15234859020) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178761) (lf 7010510423617259749390) (lf 3178761) (lf 3178761))) (node (node (lf 8338730055520019054755) (lf 1135024762902249558) (lf 104465416306736) (lf 8338730055520019054755)) (node (lf 1663115) (lf 1080966172666970166) (lf 1663115) (lf 1663115)) (node (lf 132506789388489) (lf 15235055652) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178821) (lf 8560009907512451268628) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1384593) (lf 3416479) (lf 96767089967126) (lf 1384593)) (node (lf 1450033) (lf 138550948364346) (lf 1450033) (lf 1450033)) (node (lf 8855446076609772716176) (lf 9371873843126332932172) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132506789224625) (lf 6789095450437302304780) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10403094675) (lf 918829990421299246) (lf 8117504225823265783834) (lf 10403094675)) (node (lf 105015911276699) (lf 95663149203502) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832787611) (lf 8412724221582542372950) (lf 14832787611) (lf 14832787611)) (node (lf 13872496543863466033208) (lf 6493920524759159963662) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 4093861909) (lf 1080966174210916410) (lf 7231952429390097743908) (lf 4093861909)) (node (lf 1026932878448541828) (lf 102260219002932) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130307766132933) (lf 1022418280415428628) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277079) (lf 8117414147233648443406) (lf 3277079) (lf 3277079))) (node (node (lf 127005338427555) (lf 1117018059967332359) (lf 104465953177656) (lf 127005338427555)) (node (lf 114912724033677) (lf 123151745450038) (lf 114912724033677) (lf 114912724033677)) (node (lf 909411) (lf 1044959919931719728) (lf 909411) (lf 909411)) (node (lf 3375445) (lf 7231952420594004721684) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 7674728321559367811092) (lf 1597573)) (node (lf 15637749927) (lf 102266258800686) (lf 114361826410556) (lf 15637749927)) (node (lf 12322920480632667160590) (lf 1135033558256894006) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8389501029) (lf 1022438074980466758) (lf 8389501029) (lf 8389501029))) (node (node (lf 5167489035) (lf 1105972) (lf 120956346138646) (lf 5167489035)) (node (lf 33538661834789) (lf 14362001492) (lf 33538661834789) (lf 33538661834789)) (node (lf 102762974726248130400518164) (lf 9150611993433217990732) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023651) (lf 7231862344203410636812) (lf 2023651) (lf 2023651))) (node (node (lf 1237015) (lf 113258623778868) (lf 6789194540624220913696) (lf 1237015)) (node (lf 8523341883) (lf 8412634127599762243630) (lf 8523341883) (lf 8523341883)) (node (lf 1843415) (lf 9372026976508780085344) (lf 1843415) (lf 1843415)) (node (lf 14020088513050675347548) (lf 8559964868217642598414) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 4228128795) (lf 1008919575289135182) (lf 96768163708966) (lf 4228128795)) (node (lf 1646665) (lf 136347495596084) (lf 1646665) (lf 1646665)) (node (lf 128108608413863) (lf 15234940950) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178801) (lf 6124994653782087483412) (lf 3178801) (lf 3178801)))) (node (node (node (lf 565253) (lf 3342697) (lf 6789095455934860443670) (lf 565253)) (node (lf 12550758563) (lf 14362001460) (lf 118760007204926) (lf 12550758563)) (node (lf 53331750412365) (lf 8855364999165921312826) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449927759) (lf 5682236762817187397644) (lf 7449927759) (lf 7449927759))) (node (node (lf 7600842263877932630150) (lf 14362386518) (lf 7010510430214329516058) (lf 7600842263877932630150)) (node (lf 93696104730989123407855654) (lf 126458870415456) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16577650839) (lf 8412724217184495861838) (lf 16577650839) (lf 16577650839)) (node (lf 7852564533) (lf 7674692288364302270476) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214797333) (lf 139646903238708) (lf 7969849211738563002400) (lf 2214797333)) (node (lf 12685090993) (lf 8855401021365870575662) (lf 12685090993) (lf 12685090993)) (node (lf 1585320401323098192) (lf 1022401787203895308) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1720444884832075838) (lf 7231844330904412749838) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 794657) (lf 136347495596039) (lf 114360350015526) (lf 794657)) (node (lf 14564270277) (lf 1117019159478976564) (lf 14564270277) (lf 14564270277)) (node (lf 66527500738601) (lf 1022424878290599968) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211577) (lf 84672327663636) (lf 3211577) (lf 3211577)))) (node (node (node (lf 598057) (lf 3539315) (lf 7969714098252183502870) (lf 598057)) (node (lf 105015240155279) (lf 16643981366) (lf 127556637229126) (lf 105015240155279)) (node (lf 123709085556937) (lf 9371954898024021098554) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722499121) (lf 7674512144379207122956) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11879456911) (lf 16912523388) (lf 103364428267546) (lf 11879456911)) (node (lf 34638710399003) (lf 139654620758136) (lf 34638710399003) (lf 34638710399003)) (node (lf 136903762043033) (lf 1144037459110920276) (lf 136903762043033) (lf 136903762043033)) (node (lf 7986667575) (lf 108861046964236) (lf 7986667575) (lf 7986667575))) (node (node (lf 7969822190145161576596) (lf 136348368306230) (lf 118757993938976) (lf 7969822190145161576596)) (node (lf 8338874188302428700867) (lf 9372062977818008420398) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811075) (lf 1022405085873045518) (lf 811075) (lf 811075)) (node (lf 3293449) (lf 8117315068041846112270) (lf 3293449) (lf 3293449))) (node (node (lf 10773132748219717271556) (lf 1035951068658057312) (lf 108863462883376) (lf 10773132748219717271556)) (node (lf 44535388872717) (lf 1008918473160097846) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803273) (lf 1022424878693253158) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162439) (lf 7674584206371291693076) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1646761) (lf 3539325) (lf 101165136543766) (lf 1646761)) (node (lf 11879702697) (lf 117661435084876) (lf 11879702697) (lf 11879702697)) (node (lf 5704933395) (lf 1035940071327039564) (lf 5704933395) (lf 5704933395)) (node (lf 1085498367919390896) (lf 7969687071156861091852) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12013723795) (lf 963865986829303854) (lf 120956614574106) (lf 12013723795)) (node (lf 855787295844155546) (lf 1035923578652377134) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1810525) (lf 8486529212276024311894) (lf 1810525) (lf 1810525)) (node (lf 136905775456441) (lf 7674512145478718750734) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6241624091) (lf 927853682484691020) (lf 7010609514903689986084) (lf 6241624091)) (node (lf 56630687883331) (lf 1135009369000722484) (lf 56630687883331) (lf 56630687883331)) (node (lf 134705543946405) (lf 1022435872601735188) (lf 134705543946405) (lf 134705543946405)) (node (lf 3490077) (lf 7969849201842958352398) (lf 3490077) (lf 3490077))) (node (node (lf 1035923583082487942) (lf 1117019160351539302) (lf 8117504242315940200504) (lf 1035923583082487942)) (node (lf 130306960629957) (lf 139646433132598) (lf 130306960629957) (lf 130306960629957)) (node (lf 109412288176133264657432618) (lf 1022435875017654328) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3490133) (lf 101165002326036) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597575) (lf 3424613) (lf 7674737328758622568468) (lf 1597575)) (node (lf 12416589993) (lf 117659421818926) (lf 127555966140476) (lf 12416589993)) (node (lf 14027448519) (lf 1144052852273938486) (lf 14027448519) (lf 14027448519)) (node (lf 16980517101) (lf 1022438075651555408) (lf 16980517101) (lf 16980517101))) (node (node (lf 918813498284261508) (lf 12482723845) (lf 6789122479731647971354) (lf 918813498284261508)) (node (lf 33538661720085) (lf 16107044948) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106488855) (lf 9298194953222417596492) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859763) (lf 7010555458514021908492) (lf 1859763) (lf 1859763))) (node (node (lf 84023517546404981246148614) (lf 123154362794036) (lf 8117360113933724549152) (lf 84023517546404981246148614)) (node (lf 8523341871) (lf 8265069182209072152622) (lf 8523341871) (lf 8523341871)) (node (lf 17114603735) (lf 9298240002412830916708) (lf 17114603735) (lf 17114603735)) (node (lf 114852565098911132447113276) (lf 6789095451536813932558) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1812127759) (lf 1135020364855738446) (lf 7231970444888118886438) (lf 1812127759)) (node (lf 7047028807) (lf 1135024762163740724) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266394278) (lf 1022420479841370138) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309873) (lf 8117243013746342936596) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1613957) (lf 3285391) (lf 7674539171474529533974) (lf 1613957)) (node (lf 34637904994343) (lf 16107044916) (lf 8117459212916736180292) (lf 34637904994343)) (node (lf 62128917192781) (lf 1008908577555513402) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449731119) (lf 7674485122781442850828) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973581) (lf 15033491552) (lf 7674638252865355120666) (lf 1140973581)) (node (lf 31339772813353) (lf 139653010145376) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526426882133) (lf 9371954909019137376334) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980549861) (lf 103363488743436) (lf 16980549861) (lf 16980549861))) (node (node (lf 5972959257) (lf 112159112134710) (lf 7969876233336327274528) (lf 5972959257)) (node (lf 104466222612656) (lf 8412724199592309817390) (lf 104466222612656) (lf 104466222612656)) (node (lf 15101305049) (lf 1022418279878557708) (lf 15101305049) (lf 15101305049)) (node (lf 140204243271870) (lf 8560009904213916385294) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 123156108083344) (lf 1008923973335646294) (lf 6936804530807277813808) (lf 123156108083344)) (node (lf 15638143177) (lf 1135039055815114804) (lf 15638143177) (lf 15638143177)) (node (lf 132506789404901) (lf 1022438072430329888) (lf 132506789404901) (lf 132506789404901)) (node (lf 3359035) (lf 6789122476433113088020) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1253511) (lf 3424633) (lf 6125057705276382412822) (lf 1253511)) (node (lf 105015105872015) (lf 113262180548666) (lf 127557308317776) (lf 105015105872015)) (node (lf 132505178579089) (lf 9298239979323086733370) (lf 132505178579089) (lf 132505178579089)) (node (lf 111225344864161882050265136) (lf 81373255860236) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14026940557) (lf 17046757502) (lf 7969849208440028119066) (lf 14026940557)) (node (lf 94905178115550791936065562) (lf 927837185984856110) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1008925627905540248) (lf 1080990361923141716) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114783975) (lf 8117540246923703418892) (lf 17114783975) (lf 17114783975))) (node (node (lf 12550627475) (lf 139647037456438) (lf 6936723459416915230756) (lf 12550627475)) (node (lf 55531042086981) (lf 117653515976756) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859779) (lf 1044959917650018318) (lf 1859779) (lf 1859779)) (node (lf 3162383) (lf 7010555459613533536270) (lf 3162383) (lf 3162383))) (node (node (lf 1026913085091496068) (lf 1144037459110920199) (lf 120958090969136) (lf 1026913085091496068)) (node (lf 100344827939109294114947140) (lf 1117004865827602486) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8855486620552901755048) (lf 1044959919260631078) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3457357) (lf 7231871355800711905300) (lf 3457357) (lf 3457357)))) (node (node (node (lf 5033271307) (lf 3441023) (lf 7969849206241004863510) (lf 5033271307)) (node (lf 16174686353) (lf 131955086458956) (lf 16174686353) (lf 16174686353)) (node (lf 1728659) (lf 1144026463994544204) (lf 1728659) (lf 1728659)) (node (lf 958547) (lf 6051252709085342334988) (lf 958547) (lf 958547))) (node (node (lf 7748434236364146507923) (lf 1035923580733145134) (lf 6789140497428692369440) (lf 7748434236364146507923)) (node (lf 4094124085) (lf 7527109347266800336942) (lf 4094124085) (lf 4094124085)) (node (lf 68725987057741) (lf 9150666042126304673878) (lf 68725987057741) (lf 68725987057741)) (node (lf 136905641107641) (lf 81373390077966) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 4093911053) (lf 1026932874152804428) (lf 7674701308757696561188) (lf 4093911053)) (node (lf 98531217821732469624815622) (lf 1008918473160097844) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003056068993060733092) (lf 9932922900) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522847) (lf 8117450176030667472910) (lf 3522847) (lf 3522847))) (node (node (lf 3288670247) (lf 1144040758115811430) (lf 7231979464182001549372) (lf 3288670247)) (node (lf 8707854109071898132676) (lf 1080981565829988406) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941675) (lf 1022425979681292348) (lf 1941675) (lf 1941675)) (node (lf 3473751) (lf 7969840197942238478356) (lf 3473751) (lf 3473751)))))) (node (node (node (node (node (lf 286731) (lf 3277145) (lf 7305766418486741418004) (lf 286731)) (node (lf 7046766629) (lf 1135043454465704056) (lf 104466221613116) (lf 7046766629)) (node (lf 8707854109071898083468) (lf 1080987063388209206) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859755) (lf 1044959920871243838) (lf 1859755) (lf 1859755))) (node (node (lf 10403045515) (lf 9060139013) (lf 8117459187627968741398) (lf 10403045515)) (node (lf 3557187603) (lf 117661569302606) (lf 3557187603) (lf 3557187603)) (node (lf 51133264076821) (lf 9371909871923351961676) (lf 51133264076821) (lf 51133264076821)) (node (lf 811059) (lf 7231844329804901122060) (lf 811059) (lf 811059))) (node (node (lf 5704458261) (lf 1135002772535476270) (lf 6494001599448057430048) (lf 5704458261)) (node (lf 16912982202) (lf 8412553062806469427246) (lf 16912982202) (lf 16912982202)) (node (lf 8389369941) (lf 8855464099248444571744) (lf 8389369941) (lf 8389369941)) (node (lf 9187586568371679461560) (lf 6789077437138304417806) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 6241624085) (lf 1080976069815566412) (lf 8117504231320823922724) (lf 6241624085)) (node (lf 127008023044291) (lf 963883575726948404) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798886) (lf 1022413882503069718) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162411) (lf 114358739402766) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3424615) (lf 8117540251321749930004) (lf 1597587)) (node (lf 3959808043) (lf 138550143057966) (lf 107764890763326) (lf 3959808043)) (node (lf 13893198023) (lf 8412634134196832010298) (lf 13893198023) (lf 13893198023)) (node (lf 1135039063399366860) (lf 14496325720) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 3154239499) (lf 13690830855) (lf 7674566195271317061658) (lf 3154239499)) (node (lf 31339772796967) (lf 125358687682646) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384979) (lf 1035941170838667342) (lf 14564384979) (lf 14564384979)) (node (lf 8121131109) (lf 6936804511016068513804) (lf 8121131109) (lf 8121131109))) (node (node (lf 117657945956486) (lf 131950321729588) (lf 101165807632416) (lf 117657945956486)) (node (lf 139650796044462) (lf 1008901980485746734) (lf 139650796044462) (lf 139650796044462)) (node (lf 17114521807) (lf 9372026979807314968678) (lf 17114521807) (lf 17114521807)) (node (lf 139104597278908) (lf 8117261024846317568014) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 1288063580436119574) (lf 123154362794068) (lf 8117423167627042734118) (lf 1288063580436119574)) (node (lf 7047094345) (lf 1135030259721961524) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243941) (lf 1044959918455324698) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506485) (lf 6936669407425293664276) (lf 3506485) (lf 3506485)))) (node (node (node (lf 581639) (lf 3482023) (lf 6493974572352735019030) (lf 581639)) (node (lf 91277957943850287122169870) (lf 13825065014) (lf 120959433146436) (lf 91277957943850287122169870)) (node (lf 101553901283135817486237712) (lf 9150548933142830039098) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114718439) (lf 6051198665889813790732) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288473613) (lf 15436128358) (lf 7674674281662374150170) (lf 3288473613)) (node (lf 94300641405253634983526424) (lf 139653278580836) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 66526426865737) (lf 9372026966613175435342) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121147479) (lf 8560145011103226118156) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563877015) (lf 9060384822) (lf 8117459193125526880288) (lf 14563877015)) (node (lf 1597507) (lf 9298185929530488422446) (lf 1597507) (lf 1597507)) (node (lf 15101206689) (lf 1022435872064864268) (lf 15101206689) (lf 15101206689)) (node (lf 3514795) (lf 8560027918612425900046) (lf 3514795) (lf 3514795))) (node (node (lf 11476983971) (lf 1080981567373705302) (lf 103365904662576) (lf 11476983971)) (node (lf 13758980235) (lf 102260219002934) (lf 13758980235) (lf 13758980235)) (node (lf 136904835915977) (lf 1022420480512458788) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522875) (lf 7674566191972782178324) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384581) (lf 3219847) (lf 91269531746326) (lf 1384581)) (node (lf 8781505959783715651726) (lf 126456320278586) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8855378520966094717072) (lf 8855365009061525962828) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507057856721) (lf 82472767504396) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1204243) (lf 95666571755566) (lf 7674737332057157451802) (lf 1204243)) (node (lf 103916399648923) (lf 1144009971319865390) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810643) (lf 1144046255204073556) (lf 1810643) (lf 1810643)) (node (lf 66527500640313) (lf 5682263785514463297550) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 4093911067) (lf 1008908580172857402) (lf 96768029491236) (lf 4093911067)) (node (lf 918844288368394372) (lf 139646432886836) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076773038304280612) (lf 1022408384810631188) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326229) (lf 8560117990604973473806) (lf 3326229) (lf 3326229))) (node (node (lf 56628003282983) (lf 1080989262411497479) (lf 7231979461982978293816) (lf 56628003282983)) (node (lf 121509793849485) (lf 1026933971449659446) (lf 121509793849485) (lf 121509793849485)) (node (lf 893027) (lf 1022425978875985968) (lf 893027) (lf 893027)) (node (lf 3490127) (lf 96766955749396) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 8560145015501272629268) (lf 1138821)) (node (lf 11342766245) (lf 1144052852877934716) (lf 8117459208518689669180) (lf 11342766245)) (node (lf 12322920481182758551622) (lf 1135032458745249846) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7584194661) (lf 15235317828) (lf 7584194661) (lf 7584194661))) (node (node (lf 13624369291) (lf 11678048302) (lf 114359276273686) (lf 13624369291)) (node (lf 12550824083) (lf 131955220676686) (lf 12550824083) (lf 12550824083)) (node (lf 102762089264516544363790356) (lf 9371954907919625748556) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007267) (lf 8117288045344570212364) (lf 2007267) (lf 2007267))) (node (node (lf 83572884127876) (lf 8925921332) (lf 7969741125347505913888) (lf 83572884127876)) (node (lf 69823216705591) (lf 9371783754641110941742) (lf 69823216705591) (lf 69823216705591)) (node (lf 16980353229) (lf 9298194964217533874272) (lf 16980353229) (lf 16980353229)) (node (lf 1040507) (lf 7674521152677973508110) (lf 1040507) (lf 1040507))) (node (node (lf 10478164998019837231116) (lf 1144026464598868044) (lf 127554355527716) (lf 10478164998019837231116)) (node (lf 8486466154191170060422) (lf 1135020364117164084) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777063) (lf 1022435872735952918) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457327) (lf 127552879132686) (lf 3457327) (lf 3457327)))) (node (node (node (lf 106501) (lf 3178857) (lf 127553281785876) (lf 106501)) (node (lf 11745452195) (lf 13690830900) (lf 114361960628286) (lf 11745452195)) (node (lf 16040714383) (lf 927843783457488954) (lf 16040714383) (lf 16040714383)) (node (lf 7584211023) (lf 15235514460) (lf 7584211023) (lf 7584211023))) (node (node (lf 113811198697611) (lf 688133) (lf 7010501423015074758682) (lf 113811198697611)) (node (lf 34638307680295) (lf 138552827412566) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311441649815) (lf 8265105228598277226574) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566549) (lf 8117396131735627300876) (lf 8389566549) (lf 8389566549))) (node (node (lf 2214797335) (lf 138547391594548) (lf 103364830920736) (lf 2214797335)) (node (lf 12819308721) (lf 1116988373153251374) (lf 12819308721) (lf 12819308721)) (node (lf 53332555800609) (lf 1022395190134030348) (lf 53332555800609) (lf 53332555800609)) (node (lf 1720444884832141422) (lf 6789122473134578204686) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1318945) (lf 126452897726548) (lf 7969885243834116915238) (lf 1318945)) (node (lf 14564270279) (lf 1117018059967332404) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642343) (lf 1022413883174158368) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473719) (lf 7969687075554907602964) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1630343) (lf 3424627) (lf 7231844335302459260950) (lf 1630343)) (node (lf 97318524510351) (lf 15301640246) (lf 8117540278809540624454) (lf 97318524510351)) (node (lf 132505178595529) (lf 8486511182484352008250) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114718383) (lf 7010429357724455305228) (lf 17114718383) (lf 17114718383))) (node (node (lf 5436219409) (lf 16644087928) (lf 7969840201240773361690) (lf 5436219409)) (node (lf 16711622809) (lf 136355548954736) (lf 16711622809) (lf 16711622809)) (node (lf 103972048137830297449857048) (lf 1035951066443415636) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8523800631) (lf 7674737324360576057356) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416458905) (lf 125353251864630) (lf 114359947362336) (lf 12416458905)) (node (lf 13624713411) (lf 9371981913024715604014) (lf 13624713411) (lf 13624713411)) (node (lf 1013430876934635680) (lf 1022398488803180558) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3211529) (lf 7305658328797149446158) (lf 3211529) (lf 3211529))) (node (node (lf 1351717) (lf 1144031962157006934) (lf 7674728336952530599984) (lf 1351717)) (node (lf 1679437) (lf 1116994970222805046) (lf 1679437) (lf 1679437)) (node (lf 132506789388457) (lf 1022413883576811558) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195205) (lf 87970862596116) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1646737) (lf 3441021) (lf 6936804516513626652694) (lf 1646737)) (node (lf 1369121227842846736) (lf 139650460008506) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1728595) (lf 963882476215369804) (lf 1728595) (lf 1728595)) (node (lf 1085498367919587536) (lf 6936669403027247153164) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013707411) (lf 927837189676056622) (lf 114359544709146) (lf 12013707411)) (node (lf 105015911211163) (lf 963865983540707374) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728667) (lf 8486511197877514797142) (lf 1728667) (lf 1728667)) (node (lf 113643491687329514818043960) (lf 6789068429939049660430) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6241345557) (lf 1116994971095728186) (lf 7674674287159932289060) (lf 6241345557)) (node (lf 1026932878649892996) (lf 963872580610506804) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 130307766132901) (lf 1022420479438716948) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293463) (lf 8560136005003482988558) (lf 3293463) (lf 3293463))) (node (node (lf 783718705347707014) (lf 1135032459483644004) (lf 7674728341350577111096) (lf 783718705347707014)) (node (lf 130306960662733) (lf 126450682986550) (lf 130306960662733) (lf 130306960662733)) (node (lf 909355) (lf 15235153968) (lf 909355) (lf 909355)) (node (lf 3391829) (lf 7674674278363839266836) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 8117450179329202356244) (lf 1138823)) (node (lf 11879653541) (lf 112161863598126) (lf 8117540273311982485564) (lf 11879653541)) (node (lf 114912858300615) (lf 1135039055815114806) (lf 114912858300615) (lf 114912858300615)) (node (lf 7315693645) (lf 1044959921408114758) (lf 7315693645) (lf 7315693645))) (node (node (lf 5167521805) (lf 442373) (lf 127553416003606) (lf 5167521805)) (node (lf 33538930286629) (lf 15033172052) (lf 33538930286629) (lf 33538930286629)) (node (lf 1761367) (lf 9371972922318135263308) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 90169349013516) (lf 2023635) (lf 2023635))) (node (node (lf 5838675991) (lf 113258757996596) (lf 7010555469509138186272) (lf 5838675991)) (node (lf 4228309039) (lf 8855355985369596788782) (lf 4228309039) (lf 4228309039)) (node (lf 1843407) (lf 9372081019704308629600) (lf 1843407) (lf 1843407)) (node (lf 14020088513050675347516) (lf 82472901722126) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2214780943) (lf 1026933973798649934) (lf 7010591501604692099110) (lf 2214780943)) (node (lf 4899528773) (lf 1008923970718318644) (lf 4899528773) (lf 4899528773)) (node (lf 131407143297191) (lf 1022405086678351898) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211569) (lf 6789077440436839301140) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1155205) (lf 3359083) (lf 6936669408524805292054) (lf 1155205)) (node (lf 12550758539) (lf 15033172020) (lf 120959030493246) (lf 12550758539)) (node (lf 62127843434573) (lf 9150512904345811009594) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449927727) (lf 5903597691702104670220) (lf 7449927727) (lf 7449927727))) (node (node (lf 927837190414786694) (lf 14362001415) (lf 91269800181786) (lf 927837190414786694)) (node (lf 93696104730989123407855638) (lf 131956428636256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076770979996205891734) (lf 8486511193479468286030) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852433461) (lf 7969840193544191967244) (lf 7852433461) (lf 7852433461))) (node (node (lf 3825410069) (lf 139646432870407) (lf 8117423164328507850784) (lf 3825410069)) (node (lf 12685090977) (lf 9150548926545760272430) (lf 12685090977) (lf 12685090977)) (node (lf 1585320401323098144) (lf 1022405085738827788) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 14093884496544902529086) (lf 7674566188674247294990) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6509830161) (lf 136348502523988) (lf 118758396592166) (lf 6509830161)) (node (lf 15638012101) (lf 1135033558256894004) (lf 15638012101) (lf 15638012101)) (node (lf 108807456308923179341512744) (lf 1022425977802244128) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227961) (lf 6051252713483388846100) (lf 3227961) (lf 3227961)))) (node (node (node (lf 79791760605869320014184452) (lf 3252619) (lf 8117288050842128351254) (lf 79791760605869320014184452)) (node (lf 131403519221903) (lf 16912449590) (lf 8560262142076933308496) (lf 131403519221903)) (node (lf 132505178579145) (lf 8855464078357723643962) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129454063665) (lf 7969660049559096819724) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14026940559) (lf 16912539772) (lf 7231979445490303877146) (lf 14026940559)) (node (lf 94905178124558541550665770) (lf 139654889193596) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136904298930377) (lf 1035953265466703956) (lf 136904298930377) (lf 136904298930377)) (node (lf 17114800375) (lf 7969930265536739541004) (lf 17114800375) (lf 17114800375))) (node (node (lf 1269787) (lf 138547391594550) (lf 8560280130087163756576) (lf 1269787)) (node (lf 1613893) (lf 9372080992216517935150) (lf 1613893) (lf 1613893)) (node (lf 811043) (lf 1022413881966198798) (lf 811043) (lf 811043)) (node (lf 3326217) (lf 8560036925811680657422) (lf 3326217) (lf 3326217))) (node (node (lf 10773348921001831055364) (lf 1080987064797626464) (lf 8117504237917893689392) (lf 10773348921001831055364)) (node (lf 51132727140365) (lf 1026932871938015286) (lf 51132727140365) (lf 51132727140365)) (node (lf 136905372803241) (lf 1022425978204897318) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211591) (lf 90169885884436) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7379454317793767374980) (lf 3359103) (lf 8117414151631694954518) (lf 7379454317793767374980)) (node (lf 11879702673) (lf 123158993305676) (lf 11879702673) (lf 11879702673)) (node (lf 1761491) (lf 1080976068271833164) (lf 1761491) (lf 1761491)) (node (lf 1085498367650955440) (lf 8117261023746805940236) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14161207443) (lf 1008901982968873006) (lf 127553684439066) (lf 14161207443)) (node (lf 846779546229620890) (lf 1116988373153005614) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332555767885) (lf 9371972927815693402198) (lf 53332555767885) (lf 53332555767885)) (node (lf 136905775325369) (lf 7969660050658608447502) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214764557) (lf 112159246417996) (lf 7674692301558441803812) (lf 2214764557)) (node (lf 56630687948871) (lf 1144016568389681204) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074085041039229124) (lf 990873288526495764) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3359007) (lf 8117423154432903200782) (lf 3359007) (lf 3359007))) (node (node (lf 1035923583015338118) (lf 1117019160485757030) (lf 114361557975096) (lf 1035923583015338118)) (node (lf 121509793800333) (lf 1008923970718318646) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958125) (lf 12348842040) (lf 1958125) (lf 1958125)) (node (lf 3359063) (lf 7010609506107596963860) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204363) (lf 3457381) (lf 8117459186528457113620) (lf 1204363)) (node (lf 15637815465) (lf 123156980039726) (lf 7674728344649111994430) (lf 15637815465)) (node (lf 131405666967751) (lf 7600977394952135344186) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175177933) (lf 1044959922079203408) (lf 16175177933) (lf 16175177933))) (node (node (lf 112159649513604) (lf 12483338298) (lf 6936696432321592819738) (lf 112159649513604)) (node (lf 93091568025198314593337380) (lf 16643981396) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104419557713788998) (lf 9372026965513663807564) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1728691) (lf 7231916387398939181068) (lf 1728691) (lf 1728691))) (node (node (lf 118207768879251) (lf 125353251864628) (lf 96767761055776) (lf 118207768879251)) (node (lf 12819325103) (lf 8486430111093989425198) (lf 12819325103) (lf 12819325103)) (node (lf 17114603727) (lf 9372026978707803340900) (lf 17114603727) (lf 17114603727)) (node (lf 139104664395965) (lf 7010456380421731205134) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 4228079639) (lf 1144027564110495822) (lf 8117414160427787976742) (lf 4228079639)) (node (lf 5436416069) (lf 1144031961552699444) (lf 5436416069) (lf 5436416069)) (node (lf 8781695141208057757862) (lf 1022425977399590938) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375413) (lf 82473304375316) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1105927) (lf 3375473) (lf 7969687076654419230742) (lf 1105927)) (node (lf 26941189316623) (lf 16912449588) (lf 108864805060676) (lf 26941189316623)) (node (lf 53331750395921) (lf 1080966172667183162) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194343) (lf 8117206980551277395980) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214731791) (lf 15301640197) (lf 8117360110635189665818) (lf 2214731791)) (node (lf 66524279136309) (lf 126459138850916) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287348809) (lf 9150611994532729618510) (lf 53332287348809) (lf 53332287348809)) (node (lf 138555110105316) (lf 7231979437793722482700) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 5973155865) (lf 112159246352438) (lf 8117450185926272122912) (lf 5973155865)) (node (lf 104466222612640) (lf 8486511175887282241582) (lf 104466222612640) (lf 104466222612640)) (node (lf 15101305041) (lf 1022420478901846028) (lf 15101305041) (lf 15101305041)) (node (lf 3162371) (lf 87970459942926) (lf 3162371) (lf 3162371))) (node (node (lf 2885984291) (lf 1026938369496236039) (lf 8117396151526836600880) (lf 2885984291)) (node (lf 5302231115) (lf 1144046255204073524) (lf 5302231115) (lf 5302231115)) (node (lf 136904835916005) (lf 1044959918857977888) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391803) (lf 6936696429023057936404) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1384583) (lf 3449251) (lf 7010501420816051503126) (lf 1384583)) (node (lf 131404458745999) (lf 12482936890) (lf 8560280160873489334360) (lf 131404458745999)) (node (lf 132506252353737) (lf 9372026955618059157562) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510795824) (lf 5903633720499123699724) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879587985) (lf 95666437521454) (lf 8117423161029972967450) (lf 11879587985)) (node (lf 94905178124557991190806554) (lf 1008901980485484590) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1117015867454570648) (lf 1117019159478976596) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 17114783959) (lf 118756651761676) (lf 17114783959) (lf 17114783959))) (node (node (lf 12550627467) (lf 918836587625283642) (lf 7010510435711887654948) (lf 12550627467)) (node (lf 97926090784102505085681668) (lf 123151745204276) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859747) (lf 15234875406) (lf 1859747) (lf 1859747)) (node (lf 3244303) (lf 7674638246268285353998) (lf 3244303) (lf 3244303))) (node (node (lf 125355399856260) (lf 1144037459715145824) (lf 7231970454783723536440) (lf 125355399856260)) (node (lf 100344827939109294114947084) (lf 1135019264605519926) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150634525732254580904) (lf 15235072038) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3490125) (lf 7969741118750436147220) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9597722763) (lf 3473791) (lf 8117423158830949711894) (lf 9597722763)) (node (lf 1080961229026295952) (lf 136353133035596) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 51133264076883) (lf 8265105227498765598796) (lf 51133264076883) (lf 51133264076883)) (node (lf 958515) (lf 6493974566855176880140) (lf 958515) (lf 958515))) (node (node (lf 1220629) (lf 1080959577006932014) (lf 7010501426313609642016) (lf 1220629)) (node (lf 68723570860085) (lf 7600896323561772761134) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510321741) (lf 9298239994716249522262) (lf 6510321741) (lf 6510321741)) (node (lf 136904835801273) (lf 5682272792713718054926) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6241394701) (lf 1026932874287022156) (lf 8560145024297365651492) (lf 6241394701)) (node (lf 127007486189767) (lf 1080976068271767604) (lf 127007486189767) (lf 127007486189767)) (node (lf 9003074083391570215076) (lf 15234924564) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195173) (lf 107761669537806) (lf 3195173) (lf 3195173))) (node (node (lf 3825541159) (lf 1144040758250029158) (lf 7674701321951836094524) (lf 3825541159)) (node (lf 8117504253868195217548) (lf 1117010363385823286) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958115) (lf 1022438074309378108) (lf 1958115) (lf 1958115)) (node (lf 3490135) (lf 8117414150532183326740) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 286739) (lf 3293529) (lf 7674701299961603538964) (lf 286739)) (node (lf 3825606697) (lf 1135043454599921784) (lf 7969876248729490063420) (lf 3825606697)) (node (lf 1695823) (lf 1135030259721961526) (lf 1695823) (lf 1695823)) (node (lf 1663147) (lf 12751495230) (lf 1663147) (lf 1663147))) (node (node (lf 11476787339) (lf 113258757996549) (lf 8560181045397803286550) (lf 11476787339)) (node (lf 3959873587) (lf 123159127523406) (lf 3959873587) (lf 3959873587)) (node (lf 48933972254741) (lf 8412724216084984234060) (lf 48933972254741) (lf 48933972254741)) (node (lf 679987) (lf 7305631306099873546252) (lf 679987) (lf 679987))) (node (node (lf 5704687637) (lf 1135002772669693998) (lf 6789149504627947126816) (lf 5704687637)) (node (lf 1564735) (lf 8855274920576303972398) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 9298185957018279116896) (lf 8389369933) (lf 8389369933)) (node (lf 1121531562716496056) (lf 7010438366023221690382) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6241624077) (lf 1117004866834595916) (lf 114360215797796) (lf 6241624077)) (node (lf 127008023109831) (lf 1008919572671742004) (lf 127008023109831) (lf 127008023109831)) (node (lf 108202919607636519910162470) (lf 1022418280549646358) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3359023) (lf 8117540248023215046670) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597603) (lf 3457383) (lf 118757188632596) (lf 1597603)) (node (lf 3959775267) (lf 139649654702126) (lf 7969885257028256448574) (lf 3959775267)) (node (lf 13893197967) (lf 8855355991966666555450) (lf 13893197967) (lf 13893197967)) (node (lf 1957999) (lf 15235481688) (lf 1957999) (lf 1957999))) (node (node (lf 5301985295) (lf 13691314252) (lf 7969714100451206758426) (lf 5301985295)) (node (lf 34638441930791) (lf 126458199326806) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384967) (lf 1080977167783460942) (lf 14564384967) (lf 14564384967)) (node (lf 8121131093) (lf 7010591487311040937996) (lf 8121131093) (lf 8121131093))) (node (node (lf 117657878806662) (lf 131948911951879) (lf 7010609512704666730528) (lf 117657878806662)) (node (lf 12819341497) (lf 1026916379263664174) (lf 12819341497) (lf 12819341497)) (node (lf 139653010866382) (lf 9298276032309361573990) (lf 139653010866382) (lf 139653010866382)) (node (lf 139104060407996) (lf 84671925010446) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 1288063580436119566) (lf 125351037140999) (lf 8560145025396877279270) (lf 1288063580436119566)) (node (lf 7047159881) (lf 1144037459110920244) (lf 7047159881) (lf 7047159881)) (node (lf 66527500755045) (lf 15234973722) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522869) (lf 7010456383720266088468) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1171591) (lf 3539313) (lf 6789122477532624715798) (lf 1171591)) (node (lf 91277957943850287122137102) (lf 688182) (lf 127556503011396) (lf 91277957943850287122137102)) (node (lf 101553901350691461298454544) (lf 9298122885732774887482) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16040911055) (lf 6493920523659648335884) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435957261) (lf 15435874311) (lf 8117396139432208695322) (lf 5435957261)) (node (lf 11511308765289750265880) (lf 131956831289446) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103971162662587912732344344) (lf 1080981565829988436) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8121147447) (lf 104463000387596) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805780629) (lf 117656670355510) (lf 108862389141536) (lf 10805780629)) (node (lf 4765294659) (lf 9371972905825460846638) (lf 4765294659) (lf 4765294659)) (node (lf 123709890961617) (lf 1022438071088152588) (lf 123709890961617) (lf 123709890961617)) (node (lf 3547567) (lf 90169483231246) (lf 3547567) (lf 3547567))) (node (node (lf 12013854883) (lf 1117010364258517078) (lf 7231979457584931782704) (lf 12013854883)) (node (lf 1695947) (lf 963872580610506806) (lf 1695947) (lf 1695947)) (node (lf 136904835915945) (lf 1022425978070679588) (lf 136904835915945) (lf 136904835915945)) (node (lf 3350935) (lf 7969714097152671875092) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1646725) (lf 3375485) (lf 6936768487716607623190) (lf 1646725)) (node (lf 8781505959783715618958) (lf 131953878499386) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8855446076609906966672) (lf 9150512914241415659596) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507057856689) (lf 5903651734897633214476) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1543675923) (lf 837765197128482862) (lf 8117459189826991996954) (lf 1543675923)) (node (lf 103916399583387) (lf 837765192095285294) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810635) (lf 1135043453861691476) (lf 1810635) (lf 1810635)) (node (lf 13872496543863466164312) (lf 5903624714399380570126) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6241394715) (lf 1026922976333217799) (lf 6936804524210208047140) (lf 6241394715)) (node (lf 8412634141899923931268) (lf 918836583665713204) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076771388835266596) (lf 747678910258659348) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162391) (lf 101164599672846) (lf 3162391) (lf 3162391))) (node (node (lf 56628003266595) (lf 1080989263955099748) (lf 7969849224932702535736) (lf 56628003266595)) (node (lf 121510062301381) (lf 1117005965339246646) (lf 121510062301381) (lf 121510062301381)) (node (lf 893003) (lf 1022431476434206768) (lf 893003) (lf 893003)) (node (lf 3244369) (lf 6936804515414115024916) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 104463537258516) (lf 1204357)) (node (lf 11879653543) (lf 11677368366) (lf 108864268189756) (lf 11879653543)) (node (lf 12322920481182758551566) (lf 1144039658134208566) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8389533805) (lf 1022431477910601798) (lf 8389533805) (lf 8389533805))) (node (node (lf 7453250302387237781643) (lf 425989) (lf 8117540252421261557782) (lf 7453250302387237781643)) (node (lf 102266595197074) (lf 138552290541646) (lf 102266595197074) (lf 102266595197074)) (node (lf 102762974726248130400632852) (lf 8486529206778466173004) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007251) (lf 87970325725196) (lf 2007251) (lf 2007251))) (node (node (lf 10000416900) (lf 102263507337268) (lf 8117315077937450762272) (lf 10000416900)) (node (lf 4228341807) (lf 7600977388355065577518) (lf 4228341807) (lf 4228341807)) (node (lf 139103322218701) (lf 9371981940512506298464) (lf 139103322218701) (lf 139103322218701)) (node (lf 1007675) (lf 7969669057857863204878) (lf 1007675) (lf 1007675))) (node (node (lf 2214813719) (lf 113258758045774) (lf 6936768496512700645414) (lf 2214813719)) (node (lf 8486466157489772093574) (lf 125351037141044) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805324288199) (lf 1022438071759241238) (lf 135805324288199) (lf 135805324288199)) (node (lf 3506479) (lf 5682272796012252938260) (lf 3506479) (lf 3506479)))) (node (node (node (lf 172037) (lf 3228009) (lf 5903651740395191353366) (lf 172037)) (node (lf 12550791339) (lf 13825065012) (lf 8117540274411494113342) (lf 12550791339)) (node (lf 8781587041621250719886) (lf 8265069188806141919290) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584210991) (lf 15571116136) (lf 7584210991) (lf 7584210991))) (node (node (lf 783705509597364358) (lf 1089620) (lf 90170288537626) (lf 783705509597364358)) (node (lf 34638307680279) (lf 139652339056726) (lf 34638307680279) (lf 34638307680279)) (node (lf 14430134423) (lf 8855401038958056620110) (lf 14430134423) (lf 14430134423)) (node (lf 8389566517) (lf 101164465455116) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410071) (lf 138547525812276) (lf 7231979448788838760480) (lf 3825410071)) (node (lf 12819308705) (lf 1135002771931168814) (lf 12819308705) (lf 12819308705)) (node (lf 53332555735073) (lf 1022398488668962828) (lf 53332555735073) (lf 53332555735073)) (node (lf 14093884496544902529086) (lf 6936696425724523053070) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 270361) (lf 131950455947348) (lf 108862791794726) (lf 270361)) (node (lf 15638012103) (lf 1144039658134208564) (lf 15638012103) (lf 15638012103)) (node (lf 66527500754985) (lf 1022418281220735008) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506487) (lf 8117261028144852451348) (lf 3506487) (lf 3506487)))) (node (node (node (lf 204817) (lf 3473779) (lf 7305631311597431685142) (lf 204817)) (node (lf 105015240155303) (lf 15435874358) (lf 118760544075846) (lf 105015240155303)) (node (lf 132506252353743) (lf 8855446063959214129210) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040714415) (lf 7231790286609372577804) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956877) (lf 16644104312) (lf 8117414153830718210074) (lf 9731956877)) (node (lf 136351858360472) (lf 138554572243056) (lf 136351858360472) (lf 136351858360472)) (node (lf 136904298930391) (lf 1080987063388209236) (lf 136904298930391) (lf 136904298930391)) (node (lf 7986798679) (lf 7969885229540465754124) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563942553) (lf 126452763508790) (lf 8117540257918819696672) (lf 14563942553)) (node (lf 14161584323) (lf 9298239972726016966702) (lf 14161584323) (lf 14161584323)) (node (lf 827491) (lf 1022399588314824718) (lf 827491) (lf 827491)) (node (lf 3227913) (lf 7674593210272011567118) (lf 3227913) (lf 3227913))) (node (node (lf 55528894275619) (lf 1026943869269082208) (lf 8117450194722365145136) (lf 55528894275619)) (node (lf 42336231399437) (lf 1144016568389681206) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835899593) (lf 1022418281623388198) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260741) (lf 7010501419716539875348) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1384601) (lf 3473789) (lf 7010591492808599076886) (lf 1384601)) (node (lf 11216124826914795094032) (lf 113263388508236) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5839167571) (lf 1008918473160163404) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919587504) (lf 7010456379322219577356) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14161191059) (lf 95666572001326) (lf 8117540254620284813338) (lf 14161191059)) (node (lf 855787295844221098) (lf 1008901980485500974) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1663131) (lf 8855446079352376918102) (lf 1663131) (lf 1663131)) (node (lf 13872496542763149099064) (lf 6936642382528994508814) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 4093861901) (lf 1135009369605242938) (lf 8117396144929766834212) (lf 4093861901)) (node (lf 1630279) (lf 1008908577555300404) (lf 1630279) (lf 1630279)) (node (lf 134705812644005) (lf 1022425976996937748) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326231) (lf 103363622961166) (lf 3326231) (lf 3326231))) (node (node (lf 8486285992611741450374) (lf 1080990363332509798) (lf 7674737348549831868472) (lf 8486285992611741450374)) (node (lf 121510062301325) (lf 131948912214070) (lf 121510062301325) (lf 121510062301325)) (node (lf 811051) (lf 1022420481854636088) (lf 811051) (lf 811051)) (node (lf 3424597) (lf 7969822183543728963604) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204359) (lf 3375461) (lf 8560172037099036901396) (lf 1204359)) (node (lf 12416524453) (lf 113261375242286) (lf 118759872987196) (lf 12416524453)) (node (lf 14027448523) (lf 1144046255204073526) (lf 14027448523) (lf 14027448523)) (node (lf 8389501005) (lf 15235334214) (lf 8389501005) (lf 8389501005))) (node (node (lf 9887797105876965343236) (lf 1089590) (lf 6125039693076896153626) (lf 9887797105876965343236)) (node (lf 33538930286613) (lf 15301640276) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106587207) (lf 8855473095452583051340) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023603) (lf 6936723446222775697420) (lf 2023603) (lf 2023603))) (node (node (lf 5838659603) (lf 8926167092) (lf 7674638256163890004000) (lf 5838659603)) (node (lf 69823216672815) (lf 9298077843139431333934) (lf 69823216672815) (lf 69823216672815)) (node (lf 2089185) (lf 9298194966416557129828) (lf 2089185) (lf 2089185)) (node (lf 14020088513050675216444) (lf 5903651735997144842254) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 4228128791) (lf 1117005966212005966) (lf 101166210285606) (lf 4228128791)) (node (lf 5436416071) (lf 1026938369496236084) (lf 5436416071) (lf 5436416071)) (node (lf 135805189808295) (lf 1022413882771505178) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244337) (lf 7010438369321756573716) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1220741) (lf 3391851) (lf 7010456384819777716246) (lf 1220741)) (node (lf 837765199679471754) (lf 15301640244) (lf 127556100358206) (lf 837765199679471754)) (node (lf 62128917192783) (lf 9298086856935755857978) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523735119) (lf 6493893502061884063756) (lf 8523735119) (lf 8523735119))) (node (node (lf 927837190347636870) (lf 14362402902) (lf 7010555466210603302938) (lf 927837190347636870)) (node (lf 93696104730988573316399126) (lf 136354475212896) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777753) (lf 8855446074954330406990) (lf 1777753) (lf 1777753)) (node (lf 16980582645) (lf 8117414146134136815628) (lf 16980582645) (lf 16980582645))) (node (node (lf 5972893717) (lf 102263507337270) (lf 8560145022098342395936) (lf 5972893717)) (node (lf 12685025441) (lf 9298122879135705120814) (lf 12685025441) (lf 12685025441)) (node (lf 1585320401323032608) (lf 1022407284762116108) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 17114783935) (lf 7969714093854136991758) (lf 17114783935) (lf 17114783935))) (node (node (lf 15100813465) (lf 138547391594580) (lf 120957419880486) (lf 15100813465)) (node (lf 14564335817) (lf 1144040757645852724) (lf 14564335817) (lf 14564335817)) (node (lf 108807751456828358694338600) (lf 1022431475360464928) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3277113) (lf 6125039689778361270292) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1106053) (lf 3375481) (lf 8560009908611962896406) (lf 1106053)) (node (lf 105015105904807) (lf 17046683702) (lf 118761215164496) (lf 105015105904807)) (node (lf 132506252353741) (lf 9298185936127558189114) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510992464) (lf 8117234002149041668108) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805715085) (lf 17046741118) (lf 7305766421785276301338) (lf 10805715085)) (node (lf 94905178124558541550665754) (lf 95661135921198) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136904298930329) (lf 1080989262411497556) (lf 136904298930329) (lf 136904298930329)) (node (lf 16712130791) (lf 8117504218126684389388) (lf 16712130791) (lf 16712130791))) (node (node (lf 483355) (lf 138547525812278) (lf 120957017227296) (lf 483355)) (node (lf 55530505150531) (lf 102258474139700) (lf 55530505150531) (lf 55530505150531)) (node (lf 1876195) (lf 1022420479036063758) (lf 1876195) (lf 1876195)) (node (lf 3195149) (lf 91268994875406) (lf 3195149) (lf 3195149))) (node (node (lf 92370051022980) (lf 1080987064931844192) (lf 114361021104176) (lf 92370051022980)) (node (lf 51132458639373) (lf 1035940071326974006) (lf 51132458639373) (lf 51132458639373)) (node (lf 9150666052579048063176) (lf 1022435873809694758) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3260743) (lf 6789149498030877360148) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1006739467) (lf 3383707) (lf 103364159832086) (lf 1006739467)) (node (lf 16174686383) (lf 125358016593996) (lf 16174686383) (lf 16174686383)) (node (lf 14430134419) (lf 1117004865827668044) (lf 14430134419) (lf 14430134419)) (node (lf 1085497268139327664) (lf 8559982881516640485388) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12013756563) (lf 1008901983103090734) (lf 6125057710773940551712) (lf 12013756563)) (node (lf 855786745484361882) (lf 1135002771930923054) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 68725987057749) (lf 8855473100950141190230) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905641238745) (lf 8117234003248553295886) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 4093911061) (lf 963882479503720524) (lf 103365099356196) (lf 4093911061)) (node (lf 98530627489893313900199942) (lf 927853678659469364) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041039229092) (lf 1022438071625023508) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408159) (lf 8560145012202737745934) (lf 3408159) (lf 3408159))) (node (node (lf 1384489) (lf 1135033558861054054) (lf 118759604551736) (lf 1384489)) (node (lf 130305886822541) (lf 1026938369496236086) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941731) (lf 15235219512) (lf 1941731) (lf 1941731)) (node (lf 3408215) (lf 7231970434992514236436) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335435) (lf 3506533) (lf 108861583835156) (lf 1335435)) (node (lf 15637881001) (lf 125356003328046) (lf 7969876249829001691198) (lf 15637881001)) (node (lf 114912858267791) (lf 918836584202731578) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484325) (lf 15235416144) (lf 16980484325) (lf 16980484325))) (node (node (lf 112159850864772) (lf 12483354682) (lf 7010483408616565243930) (lf 112159850864772)) (node (lf 93091568025198314593337364) (lf 16912449620) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104419557713788950) (lf 9298276018015710412876) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1108019663920054450) (lf 7674638245168773726220) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 83573018345606) (lf 125351036878855) (lf 7010591498306157215776) (lf 83573018345606)) (node (lf 17114325179) (lf 8855364992568851546158) (lf 17114325179) (lf 17114325179)) (node (lf 1761487) (lf 9298276031209849946212) (lf 1761487) (lf 1761487)) (node (lf 139104127525053) (lf 7231817309306648477710) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 4228079631) (lf 117656670355540) (lf 103365233573926) (lf 4228079631)) (node (lf 5973286981) (lf 1026943867054456884) (lf 5973286981) (lf 5973286981)) (node (lf 9076843046387410583718) (lf 1022431474957811738) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391797) (lf 5903651739295679725588) (lf 3391797) (lf 3391797)))) (node (node (node (lf 122887) (lf 3408241) (lf 8117261029244364079126) (lf 122887)) (node (lf 34637904994319) (lf 17046683700) (lf 8117504248913009967172) (lf 34637904994319)) (node (lf 62128917192777) (lf 1135009369000935482) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114734831) (lf 78074720927756) (lf 17114734831) (lf 17114734831))) (node (node (lf 3288473615) (lf 15301910628) (lf 96767358402586) (lf 3288473615)) (node (lf 66524279136297) (lf 131956697071716) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769431) (lf 9298185947122674466894) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023543) (lf 7674701295563557027852) (lf 2023543) (lf 2023543))) (node (node (lf 10268893333) (lf 113258623778870) (lf 107762877497376) (lf 10268893333)) (node (lf 104466222547104) (lf 8855446057362144362542) (lf 104466222547104) (lf 104466222547104)) (node (lf 15101304993) (lf 1022421578413490188) (lf 15101304993) (lf 15101304993)) (node (lf 3293443) (lf 6125057700878335901710) (lf 3293443) (lf 3293443))) (node (node (lf 11208532131) (lf 1026938371845161046) (lf 101166881374256) (lf 11208532131)) (node (lf 13893214411) (lf 1144052852273938484) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803303) (lf 15235022880) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440955) (lf 7010483405318030360596) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1646727) (lf 3473785) (lf 90170020102166) (lf 1646727)) (node (lf 7010555477762724118670) (lf 117660227125306) (lf 120960775323736) (lf 7010555477762724118670)) (node (lf 132506252353681) (lf 9298276008120105762874) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192074449) (lf 6936651388628737638412) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14027071633) (lf 95661135872005) (lf 104463939911706) (lf 14027071633)) (node (lf 105016045559987) (lf 1080959575597154350) (lf 105016045559987) (lf 105016045559987)) (node (lf 1117012018962432152) (lf 1135033558256894036) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16577781975) (lf 120955675049996) (lf 16577781975) (lf 16577781975))) (node (node (lf 102264984453258) (lf 927843786745823290) (lf 91270471270436) (lf 102264984453258)) (node (lf 97926681115941660810297348) (lf 131948911968308) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 1022401787740766228) (lf 1876069) (lf 1876069)) (node (lf 3195157) (lf 8117360104038119899150) (lf 3195157) (lf 3195157))) (node (node (lf 125355601207428) (lf 1035953267547095140) (lf 7674692312553558081592) (lf 125355601207428)) (node (lf 114912724082829) (lf 113255335444534) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579047833768) (lf 1022418282294476848) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3408207) (lf 7010555462912068419604) (lf 3408207) (lf 3408207)))) (node (node (node (lf 10403029131) (lf 3506559) (lf 8560145016600784257046) (lf 10403029131)) (node (lf 1466419) (lf 138552156323916) (lf 1466419) (lf 1466419)) (node (lf 48933972369477) (lf 8486466156383682871372) (lf 48933972369477) (lf 48933972369477)) (node (lf 974947) (lf 6789122472035066576908) (lf 974947) (lf 974947))) (node (node (lf 3556941843) (lf 1080959577141149742) (lf 7674584212968361459744) (lf 3556941843)) (node (lf 8389107771) (lf 837765193840148526) (lf 8389107771) (lf 8389107771)) (node (lf 8389402717) (lf 9372026971011221946454) (lf 8389402717) (lf 8389402717)) (node (lf 1121531563521933528) (lf 5903633721598635327502) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 6241624097) (lf 1035940073407561804) (lf 104464611000356) (lf 6241624097)) (node (lf 127008023060679) (lf 1117004865827602484) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 1022401787874983958) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 7674737325460087685134) (lf 3227941) (lf 3227941))) (node (node (lf 7046766631) (lf 1117024658043895920) (lf 7969849227131725791292) (lf 7046766631)) (node (lf 8707800064226900869260) (lf 1135024762163740726) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958091) (lf 1044959920737026108) (lf 1958091) (lf 1958091)) (node (lf 3178841) (lf 8560136008302017871892) (lf 3178841) (lf 3178841)))))))
set_option maxRecDepth 524288 in
private def p35184 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f3e2b091faa79b4f2c740816921394f2e0b081751cd91d263a487baa35746ac2c0923ca7931c3c112830905a9207640e88450f454f1e2c293a705a94f163008672a5f34b8c3e051e5a0060a648f242478c6a1b440f492f9048d1e1e43b8786a02f07e46ed50118c7e1cea7edc03700763f6c8088581202d4f0e31e859aa7831b6426786fea77f190c13b866ea77b155c9de4825904a21743f053bd8d7217242ba53bba44a15848bf53b9908a20729dbc8550e9e0152223c447271f4e3c02a481b9036217443653b5828601d29d0d3a327421c0a3b3c8630ecd4ece26b8074a74305349d0484b90d6212c344475f90ca1d7a9d8c2fd14c14ebe51f82fd14d94eb622f8074a75721743d553a98d66213642e884d0d111e7e435879e90072154401475b90c61d6a9d3d3730f814e96367849d25e6160a3abc8650ead4e8e0a793a181ba01d29cfc2fd11214e7606f8074a737054438053998fd6123a9cbc9cf13a201d29cad27b0f511336266875180aa1d44402538fa71e1d3a9c9c4492723200c9c7c8550fcd4e36199866e8eff21543bf538b81aa01d29c4c15100e94e1e13d827900e94e163218264a70713fc9b35315851a0a2c98a531f8c9a4c7a9c0c6db0c8a1cea9bfc70f061a204a9aec6d326b94d1e9a3873a8ff321743fc51878ac2461a9bec8150fc94dee0a8821b26f3038403a53778f921f129bac7ad26e7211441352f18e1e0c3497853718e1e0a1c18582d48e5f21d43dd870d0e5e1a0c16a536fa532219a9b6d3110c114dae1819290a6d321ac4065367836614da9b2c3751c2d4bd62a892f4a6c71b24318872ca6c3034c058535f8c061a64278535d82320ada9adc3750b054d6618c9234a5274a4c17753578c361c8a9aac16702f23e9a9a9c6390e654d46805817722694d3e1df83faa69b0ed403a5317a4ce0bd4934828b262d4a4639287270d224a429a5c75100a9499e3038233046a499a3dac8550f6920de41b886b0fbd1ee640487b8a693187433653478d2e0bba9a2c62b0e594d0e0a682cea683190c3394839907217ca996c3c726594cfe23c80288e831d0443447498e92219c38a533d845e0c74179533b845e1822995d32b0ff11cce3868732a67308d40ae82f4a66f01b403881baa66b18dc39948138d9a1cc23a2c74510254cce0788126a66318ac95244dd8972127a26cc4d900e21372997c6390e1a1b3418b872ea65b1904304532b90ba21ea994c70d0e264c9e3a193258e1a1b24318872ea64715442c453218ab2191c1c386df0b414c7e191873aa63b084c1068576a63715642ae81ee906b1d2441a85f2a62f0a341e59316a63302340ad9317879200a298ac3c5078200a2989d2f710f54c462ad855d00514c3e365872c8fb721143ed530d8a1e4c2e3118726907f1964434886b107d4c26936883ca60f1e1c43b883ca60b18ac981c70d0e5d4c06433874910ea1cb297fc5570d76187c2bb52fda2724bee80781751d8d1ef60e381f48f2308bc1324743a5ca21d2205c5510f7a1f043a087430f12208c41c82490b12102c2f947478e8e1e4297cc5850f164bde42e8824a5eb0dd42c452f3904e21143fd52f1850e0b52977c2490be2103a976c225050e0b72975c145023d4ba6237849ca5cf17f42fa92e68e5b1c3439652e78d7615da972c87710cd4b8e422878ca5c31e34422887c824302dc05a801d00d2048296fc1ed0c9207c296ec04b03da192495d52db858e01543db875190761d4296cc34b0715076601c820d03b1093e025820f049e07b2254c0ef01da1a7a04cc643013e026430e808304621822088c0370221129625284a90d3d45268a09143072e45228a0c3990746450296bc037029201d2963c593075e4b1a0ecc1bf03b14b560268351077e0e22212c42506a20e22932d26525aa0e3c1c6841b06960fea96ac3a907560fea932c42524c94b4e32383bf0c114b460fd820121ed4b1e02592c6821703ac08552cf82be0bb4966c4ef0c114b2e075814902154b261e18608a58f07c4013838ca58b0eac20d8468a587456432a914ca583156436d869ea57f0b8c0af52bd806a02623bec8650ef94ade02592b6a577083402581bf03e14ae612792b4a56f07c40088074a56b012c10781f28fa7218c3e952b38daa4ab2958c45300e94abe16e81ab0eef1ef44358776a55b1934190873aa5570c3c05381a6a553187c35d8722a54f0b2c1668074a54b1c3436683190e694a8e951871b10ce1d243dd884905aa17bc34452a38bca17a434482d5109a21743df52a181d2043a94fc06909b54a7623784b909394a6e1e4838aa53321dc3dd52978e1a0a1c36682dd24fa1cba233d2830a651186230806d08cd4a5621983bd07b94a4e3488722a52317ec177528f897214ca946c5570ae94a2e1e184f0a513188c1e18729250f1a3c278528587661bfa941d26d10154a0608c81a4a4ff0c4c17f927ea4f30d8c01452758e1a49e43a4886724ea1ef43a088790e621ccc33c85e30e2949d616b867d24e949fe386815709fe49e43a488670e2e19e433e873105ae49f643c927b90d61ef293cc70d0f7621d416b86830e6149de14182d4a4eb0b642f48714a4e70ed42ef5271836614d2937c34b07521ae41b4526d90ee21d2935c74510fd49a6278869d05e9499e278847908f600a2932c351072117661de83750819175e2eb80730bb1) (ReplayFast.packedGroup 6 0x21543b047b18f921ec23d3c7c90f4d1dee3e4877a8ffb20543fe47f3902a1fca3eec8150fb91de640a87788ee720543b94839908a20e2419c84510851fbe42e885a8f4321743d047d190ba1fba3e3c7c70fa120c63e388328fd31f1c3f447d98f8e1f62404c80910611e6e404879a8f0320243c047cd90ca1f32115c86304551cf6431873c8d13214c344478590a21a223aac84f0d111d4e424868884571e1411540558eaa01523a6c75300a91d2e3a680548e7f1d2c02a400b8e7e002a3e2c7c50f92502e4409302a66b1c3499a42d58e1e0b5216ec70f05b90b5e38782d685b71c3c16d47138e161c4a38dc70b0e351c6638587188acb153c2b245678a9e159a94dc04d253510560268414a7eb011c9fa50e18ab64382975c04925d54d860239360a78715649e1478d8c3a1e329f2c61d27c91ef602587bca5bb083496e52df80964b7aa04c0d925794c762ab931ca5b3013496c533380924cca987c637261d10960268424a59700dc96552c784264b1a085c03702154ef603f92bc83db012c0f641ef809607ba0f8c04b03e107d602581f4871b01341c64391809a0e421c5c04d07150e260268388871f01341c741f3809607ca944c50d2511027601a809c839715740e543538ab60d4a087c037021d02ce02380b2816f011c05b45a18ab21682950c0372541048e0248122824f012409341258092049205ac047016902be02380ae8163011c058409b806a026a04fc035013d043601b810c823f012408f45778aae15da2bdc5570af5167e2ac859e8b3b15642ce459b8ab2166a2ccc5590b31075e01c81d683bf00e40ef41db8072076a0eec03903b90d9e01d836686cb00ec1b2436b80760daa1b4c03b06d10db601d836c8af3155c2bc457d8aae15f220cc04708313f6e01c8fdaa63718649de526f80964c6a41bc03b24dd17ce41b85f2a80f0c6c9f65405897e3e22a01c3c7085d50061e386088e7b1cf40054447819a111a9ffc0cd25b51d3e9fe81e927fd09c602a874f10aa1e5c1384447872e111a9ffc11919ed4ff608c8b32a7f702bc04380890c114fe625f9090811f1a7c07d808ea4d744b49098531242d023e3028603011e4c428ddd18f23760aac83347e58c62161239ac70d0c6e103c39a926b0fc9106606a841927e9105620a929aa7ef1a3434986fea7eb022405853f3808e012c13152e18c72029c95292e104914fc635c85c90dfd4fb631a86c90e694fa61de8433081d491e7bc823d235146ae8d592468aeb1ae494285748e1342fc0b18ea28e0f1c1c3458708a78f1be437b8152a767416c2a653699d86402c0ba9134a64f11dc80250e1875a0ecc1a9505b89aa4eca826c16102ea39d2802c4d309693f6e02e801903b53ede7418fbf030644d2764c4d509d215324a6cef1200e102480249499e2e38d40b48ee6923b3ccc826819b2141209e281835b104d21a6854905503363ce2413d01521c205a4764478d8c82112c33947498c821144339444d8c82174c226866c80af019c032806100c6234c02b93bf0b7e1d244a4878c8f77219c43b87bb26e11e36033806500c2018c02b93bf0b7e1d2495988d31122231444e88d70d5e225c186932700764ef49f688be8e9309dc321822f063a4adc130472f912e222c184889c8b13154431a86d11299102e4628897111622742a886350da207a411293c680af234c2c4803b277a252402b93eb0816237448e890f1266184c35582250e5d102e02b88d30b122524205472f86221cba205d3eb0816222c2c4874906120c5c4b8440b8816238238ad36910d1102e9f585890e9224dc188895880af234c2c489490e1600ec9de805700220194183871503da43dc41388dd123a243c490854f0c26089414382d503d21b4431a87c1081621143c68912904f234c2c489491f6d1e363c688270c82090c9f485849f6f0c1c3a4c5890e9125360f4858492934e7c44e472f8c721c2c397493b826a4b6a38ac5890e291d26357870b00764ef4445889d117e49dc309874890eb21dc43a93248e2b2434183870b00764ef43578937129a238493b86130f7621dc433871b0a0e13cc49d89488b13015c032801103da43dc01d93bd0e2a4fac44b8589006e00e444588d71122231418b81e922ba0a6c7ec458980ae019400881ed0e1600dc01a80391116235c44888bf118a18e418b86cd0d5e184c0f4915d1d323f642c481830e3524ee9f2893a8e2b015c032801100c607b487b800f023e225c38a800d00c2015c05780370072222c44888c503d2457c14a829b1fae3ba47c9832f032a3eda38ac03b277a22fc032801100ae018c0f6831f11ae003c08f87148f57153c40b879d0aca0a742d182b90e011c5635586130d9a00340308057015e0c1c87b870b0072222c44888c50c7207a482d87150b130a042a7886f10da211442e88270f5616242c282b306de168c2b082991fb54fbe35593ed8c264f7e3858714a1ef15649ef505ba2b6416c79f832b032a43da9f5c6d520214fa62d1826b0cdd4f9e8bb90010532478a9f2c0350076115c20253e382d236529f0d0991f7205a473e494989fe252238bc70b0e2d49de1129276a7bf16fc36b93c2a16342c47eb8161220d4f769e881e127b709ac12153d99f9a4f5e74793d582d242aa9e9c641089e19ca9e8c5bf25cb18f4337472f8e2a4b9439753cfa79e480a3f1c8450fc5)) (q (ReplayFast.packedGroup 6 0x4c7c08c86d32a620c7c9c0874f0f7a336c34b86d5097e535c17b822f16554c7e2908aa8a0df29442798cfd02321b4c5dd906199c6331e25c846f09ba1ad408395048f7b13a4290874f0daa2b323a7ca51270253cc385931f0e76180417b827f29fa1d3c18a8b2b16664ff45a4846f09ba1544a3f474f8e76180417b828d024e4c7c9c087bd051654fc528874f198e0464830904b297a0cd40eb906f20ba0a6456f81e91761331e6638107173154c625c953109b9550e191822f263e1a5c17b554188de53da3a7d38114a21a5c146828b263e043c09381f51f2e1d3c7ec553f85e20bcc34b86010e7554f625c8534aa2b1854a8a5539a69654e2a9dc6c10e6152d619194b4aa7320142644cfbaa6e331c2608cfaaa6f12fc25c8ce0aa6b534453d553381e2048aa98c5352a5f1fd44054c27986610cc613552d8c020bdaa95c6c12a1154a6034810caa471ad4a915527aa422942a91d52317215496a7d8a50870f191c36f83870b31548e3588baaaa430c64409551f85022132a8ec31b0e614d4e18d9352aa370bf442154b98d5a1c5aa5bc31f060652dca5c8722aa331b0c426551781ba06eaa8ac35b0acd544e30b8a7a834b069c0d2811927fa029c657551196fa10cc5c5550f85720ad2a86c2e50d3d542e0f4935caa131c4c3a187308fdb1fb443c55078dbe1a7aa45c6b92915541624787ed0fed540e03e8028aa031b5c2d054ff8c6253b443d92a4a9fb1abc3568b90a8e71abca3954fba54a53e431c8b1ea9f318dc95254f7823212ec24f54c9850e5322a7ac11906ea128aa79c6d10da633daa78c6d103d216249bad375056553be1d28444a9db1544368884ca9d70c2c62e54e9846a0bcaa73c3f30c11539613594dea9c70c043578716a9c3046483d54df814e18ec12254dd831e064c83d54db824e4ccc07982f0a9b31d4c43354d784720c540f49233235207cca6ac07300de138aa69c1e923515346053863b27d1533ea3f849ea99b046436984dd88de1372a65c6a3285553261408b70a98f051409254c581ae0ffaa61d4c317760bec62d54c386020bfc5b854c18f4e1a22a5fc21103e552f6035806f037552ee2d18576a97317d42fd9346a96f1a2c348873b0c020bbaa5ac64d045e4d1aa59ca3b06022b3aa58c14d037601ac167536d82ba056c176936ca95f01a423554ad82ae0b5aa55c141023d4e3e15c86ea888b4e3c22254a990f21d0438954a78c261aac38954a5810e02daa51c081257952860a68074a9171b5ca45549f90e21dcc0c55271897e49c2406c6ad0d9612e44068534a93b1a7ca4dc34f06c9513e18e944ea6574cac24f480d901a202c3a0926d29331c4c2f1872ca92f0dbc24e54958b460dbc2cc549389ca1a7aa45c5bd0b3d4c760538f788b3f16642cf85f50c924c74a4581eca9231d0c9ef548f8386075aa46c1070602124438d87f310e1522e0df8576a9130d2c1c4548789f650ac2199415a82a21c2a42d3df26de0b5aa41c61509721ac423784f506b6122c1ed87db0fe152060538f66a8ff1ff43c2450f8a1e50daa3ec6450db616842cc82130bc151ee0c79080a8f30c849c05477a29a451c2048f3ca8eb084c0f6547386021c6aa38c35d0f8e0152a37c61f0d761c82a36c865085d51ae42d86e7102a215aa34d153228e126c82c45758b9e15d2a33c4830e35519604280aea8c71adca0383bb0e0551863a08858a8bf03c4a2ec143023d516e012838aa8b306e49535457843e176aa2ac6a50b4e1ba2a29c21f0bbd08b61328267045a07c23cdc79b0e9951460a4810ca89f08bc177544d851e512e00f815ea893021405b544789520432a22d15922a61b9489254438e9a1e6c13754418b4e4c9e30a9326a87f420424d9232a87b0d6c922543b8d76187ca1cc50b0e4150de3118720a86b02149b05433810a02c2a18c27504e601d2a17c563285b122c3f9881ea85713eca14c6170e25509e311850d0e41509636e92ac8bb310cc2ec5421844a5082a11c3032551508617f871b283f4dbc16c541d81aa02d2a0dc6230e45506606f81baa82f129c27054158e8a14caa09c7452705504627b928ea81f3cf40cb8f14a81b081c96d54078d6e1c029fdc21d0bb54fb6078811ea7971a9c26086e6a74b168c2b1535b8d72176a993c35b0ac54bb6309871aa5c3089416e52bf842a075a957c21d0bbd3da61ba80a71ed14a8e06980b48147028c8265297a36a1604927527786960e32932c13925b5413639e873ea00b12ec37347ab897249c2397c6b30f55102e397840a888f011422348778e1e4aba435c70b2545219602393fa90c715449d24099806a026242ec31525c115d62ab8574848f1544123485b8d9e4d6a42ac04d24c9214e18692968bb318cc2ec48518e1a501a3f2c5510fc9213e38693ec823b0474993484982f24132422c1772795210e387927690771b64802412180920482417c30925d9204e3868812904301fc95f45878aa2161a16cc70f05b1158e2a785628b0715442c141d5806207520e9c03103a50d76019835c86bf00cc1af4097805a025a08dc041023504260178108815300fc0544379808a0de21bdc04506f50dde02283768e631c3439845858aa216123f6c86b0fd9206643588188ea721dc3a9481590ee20823fac8770fe91dd643b87748f9f20ec3e7479990761e623ebc83b0fad1f2642a882e8ec3) (q (ReplayFast.packedGroup 6 0xda2256c0451f0212c425645738f9e2012256c4ad00e20492256c5971f1201147c080431eae4b1c7c68127095a01147c08025004603a41c68efb0b2a12b40218f572b2a3d9c37289b31256121c14c8f7d1e8e15cc1b44595808a3e040218f570b2a1a2c41b86b92c323df47a384870ac2269a2cbc0451f02010c7ab92c71f1a12b40a283ad0246137c07488370df61ae477d8f7d1ece07647a382990ac2247a256c0431eae01147c08d5d137a051425683ad02460094ad1859707195886ad1811e937b26f402284b11f0126f60218f57008a3e044de85971aba27aead18126937b3e240218f57008a3e0493b8f7d2c424aec9638f470af63e342b089a7137a12ec4f55621a58e58840a18706ac43048c96380230e0e587e10881f0ac3b03a409f8122ac3706fc0eb4e978482463a72fce970562397ab0cc1db03b208642cd5617851608cc17756158b4251d42cc56138afa08649464b0f887610dc58756118c420d8c2be560f82ba53a2b06c14b021556fe35295beabc31b54af0560b81be038419f54c581be5312b04c61d08b6035c20056078c3a112c21795a108014a0e26086c1250614d2b02c0d128c9580e33486630c11580633a83390e0d57fe95380750baa1c1aafec6cd260557ee31e85bf0cd957e630e8670abef18fcaf055f5abea1c1c26a84d70cef4e1c33ac6770bea19d2afac45f0a8211749538706abe7187422b866c90b7154442d55f18d6e4d5aaf7c69d09ca13b493382f6abdb1c4ca3086e6abd71adca13546b8c5a15442d6946aabd3050c09255e7902a219aaf2c4ed262d578e2d886e6a5a7156496955e1863e1ceaaefd5bd0ac957763ab8794abb71e7c42c55d9a60617b416a55d78f421fbc426829f09021baaaeac61b2871574e2dd863d0cd9207e2b183db0fbb1f7440f528586da0ed494255d18432077aae7c3b506d957362de8704ab9719f433c867b0d424eac3fc82b5093e572615c84b70e05571e1ba8862ab8b18ac308843b0cad570e31586c10b624c24981528186324a02adcd5b910f957061e1933908060fec06d92bcaabf557c43d55bf8b62158a570c6a30d5e2b82adec81910b156ee2d28562ab7320cc32c55b78d5e0bf49ef5283a5061cb2adac4750d3d4c269848656ab6713dcad8c6ad0e2556be2c481e910561ec415b55abab564baaad6c5d500ae01d2ad5c0f301ea56a637b86f10d3d569e14c81d2ab4b048cad1c0f501e61a7aad0c07d019e4af2acfc4872b3b039c08455018bea17fc1ff44058bb654042f043fd880a17e41fe559b87f20f943045599851608cc17a5597828e0432acac14304220b3a1f4c56b07d20d9aac9c3b908d6199432f8608ab2318642ee476f8fb21dbaac7c487068e0d72ac6c0e108d5562e03484e0a52f4a5c930558987de11aaac3c0db08d156161d7838eab0717d42ff840095572aac26084bf15252aae54e84b9155556060a784e0aaff01cc0358468aafb03c4975483f8c1e20faabdc39b276d55e608c954b212155de1ef83f10c1155d61018031008204bc9a55573843e0eec37e85e0aae34dcc3aa556f81ee1a7aab6c20d03d955ae37e82ceaad301fc04d40a980ee02a2ab3c07d019e02c233fc67f0d0a5596981927d05a9558e10a81da907f20fc38955618d5a13dc38b534d80764d32004d34b00aa1dac3ec811b00120ddaaafc7ef0dd155762f19302aab71d4c42b5559850e21aaaabc81b0ac5555605f80bd222d552606580c11e5538461d18e1c901338446eb85811c4516e63a688090b7154d6a308716a91b1abca464245844a0912a93c613284149de1d49276aa4b1fbc43d551386d20feaa7ec03b006a0ffaa7dc30f044a4aac3bb82d8a0c31ccc719d2830a6d21760f4885c8e9f0c6452841e38e86538a0d2c4e90e9e13cc0d2850b0a1a078a632c14b0221078e1818a51267a2b4455a81e30a3e2a6c3668aa90232137466387f915be21eca8e4b99829e136c03681ba83c753ec43e87e3151a54d451141a589d21d3c0f1853f0a1214542898ad1159e1c3427981a505f253f4a89871b10ce49b45cc831d045e0bdc528827f0d9a53e49528caf194e17ac2378752973349b4a9241a5a67a2944a7d88790e8206945cc84f32a2653f438d4b9994a205ec0bb8165060231941468b99024e043c08c8f8e98cb4ce405b809d151a288c0538e32834b2944a7d887f0ef221e43a0831909e6069483094fd0e3617a430b8b1518ea31945be81072aa94186528830102d605bc830828d1732049c08781191f21418699c80b7013a2a3451180a71c6933f614682f483c713ccaa481e32a4e344467e86cb1776294408c9060aa4f078caa48ab503662944a9088790e8213cca718b99101a2e420f1d54903c613cc17c9527159d5556053831b29f20a0442e887b10fe1e843bc829f055606a2a93d4fd0e2e130e433926d2a4d078e0f181b31569078e55a954909d2147c99e8a5109e62b3ca7d887f0e8a21e43a0887d25c61b3418c94e30a6a14dc1d18b8b172253f4491892715be10e426195090bd22174a6f81e304e1554e25c81072aa311bc247554fa0963984aa6c0d7013d552e0a08124aa931d3c568554781a202d2aa2c6470c115416067809ea9af18e4981474fa96e1d3a798c19b1e614ff63d0829ea63f17ec17a506f85021ef6083829e8e9f145c55a81b309d214848378a5109e6) (ReplayFast.packedGroup 6 0x5a461ca9690a8d71b3ca354cc789f2331aa7bc6d329ed53fe38694fe8f8b1b343e255e580d2042a2b9c3990ae556be36895ae8cff1394af245eb8bd619faaa0c6d32a815cd63229734abfb18acafe539d80924e72b7bc3ef2ded5b76062809686f30e841bc458d84261632b4ac3c92db90f7e1ef9694ace3034cb38558f8732563aacfc1312b3d569e10195a6a8ab1b0ca2a57398766137ab9bc42328390fa61dc83e8883b0ebc20e556b843e55aab0dc3b52c355ad610996b4ad2f152cb4b55bf8c1a56fa42dc63310b5574e30c95d2815302ec054555581825552aa4c0cd2a911f9636487e4823b1b6408e482f8e1e20bab2bc147021512b601f84ac8b2b0ea42ca40cf819e595aa44c3b32c714b761d49488882b0eac20a41bf837e4b7296cc3a925b11f1618687c525e15cd636d9614a95352a4afe5733a92257f2b98d6a70b315cbe2868726ae5b178c2f49564ae5709242f88412ae530eec271538984364e22b93c21d0bc115ce098834709360d7c2b984c8ae0b212c3d482b28ed714acb82400981b6027a001c3ab08360e3a000c0450936002400180010ed6046ab92c04102624edab91c6b90aed5c8606a842328655c7e327842eae3b04f49db571b81b24ef2b8cc0d328c95c5e06d83ef2ad151f6a3e85d6ae2b006c1b4408d811a022c304571381c20874335827cae23037c235441d8b1610741c5556d837e55b2b87c4232e1b0354231570b8c820efcb84c61d0c115c1eb25829ea73b05049ce5395850e0adc9ca82d4ae0b0e7424183d12d6f5adc1ae57038dba4042b80c24d2dff034c43243db877a0f6ab7ec6b70a1d5bee34786950e05562e1d5838a84cf01b4ac5425f84ce180412f56f98aa218a441a492b8c3e24aa940d6e925022a52b6fd6df09e14d1e3268321045e099419b9346ade70c6c0538ef0a5035ba4b79477ba5021dec44092a4adef0fc403f935f2d155bd62df8706ade7141455c56e989f25ba2b72d6e5034d5bc60a093ecab771834add56ef8ab6155c0388368addb0344a1956eb828203d607a953309e15ba627f8a9eadcf548494096e58ef221fab71c27727095b860a3810d021603bc27856df88ea149ab6ec021004a11e4b6dc15f09e15b6621b96d4adaf035c9de56d5814e3e12b69c5070a0a31bab68d2bd07f95b3e1ba85a710c55b36936937eaadf4d2c40284ca81f303e4ab756cb875a01d2b64c6490c115b1e36c929ead8b10acab3566381b6598ab61c4232d83035405856bf85320b22b5ec14f09c51dbe08d876f06f55aee0a796868b1b16340f786430bbd5ae600e92bcad6f15cc263556b82a255aab5ac59303e15ace1da8368ad630ebc1c656af87ea026ab56c1510dfa0eec26f56ab81ae026ab54c0d725795a9e1a583a906c95a9610f8074ad4702d41908526ad434acc293569f8f721db2b4ec5c90c3219baabdc0452af55a6e006801500e95a66034806d09c55a5e1db80df08c55a562a284172c455a4e425882326455a46022834728e15a3e10f85dcad1b191c2cd568b8102020c304561b8ae20d9a106c20d2c350de61a3858106f15a260a29532ad0f00d406b80748fab0e541a3837706ba1f343ea56858d464f7ab41c34f06d5093612682550c115a0629f81ba8e9b1d343dc82c2acff01c408644af80da01ac1b4802703b503d625780f5024559f621393f4acf70e3c1c8806d004202cab3cc14b02194a7e036929eacef087c10b85768faf10aca1940038fae4d2c0018376aceb11a423196738c3a100ab38c25103de007c0594e4187620f9c1b24845908a39040b28e4aaccf599c0bd81651a6559be24d8d90acdb021498850179b4214c46cf4dc39ac6370c6f7829b1ad5372605e8d5899ab358409b8db8993316b466a4bad8b4a32625d4c5570ab22ea45d685ad175507fe0ff90171b9159ae09d81331ae559a6067807d015d599e6cd81631a7959962ab855d2ac5371606680bf1ab12ee6074810c97672ee45d94d639b8a35b414a8d629b8b0a5c14c8dc4acc70fbc04d41ff840a07fc6e05661acc205dc0b28d5eacc335b40b08d9aacbf030c0658d42acbb0fd41b5565b802a016404d56598d1a1c8ab2bc07d016537aeb2b8deb03f6376ab2bc20903fe3732b1bc3ad2c6d59566b985311ae1594e3359456ab871834ae14cdd828e044266cc2d703121dcc3e14c7399b2169466e4c7198ee31cc2d38c70aca303ac0874bb98b4a2ee2b27c5570aba5862b26c5a70b5a3412b25d2990f3959261d19644ac8f007404d4db38ac236cab22c0c904e1590e00e810cac831a4c34c85590ab612d420d838aac7f38bc71386e51bed58f62ab855d0432076aa17c61506b650bab1dce0d090e389ab1cc5570ab60da2b1bc5590ab6129c1c656359c4e387c2988dbeac670f9cb18c3b106cd58be1558d80a58f00dc963562d82920442b15c87924f60b5ab14c5570ab2017c02e85daac4f589c6a381751aed589e0bc817d1a5d565671481672b2958960f88260ab13036cac4479b8f3609b2b11c0db08c5586610b81da850b36bc6d482991ac103fe07f8285053d111e2048446ab2b3694714817902fa35e46a492c781d601fc9884f7d8aae15644dec07100de176a4d9c3b90cd6269e070846892571aec394491f8c561b0498144ad808212b478a47518ea2131a41bc5f50bf609923e7c2990b2f043477d45958696)))) (q (q (ReplayFast.packedGroup 6 0x618e13b9340b0c305848135565862218e41129564b0bf02340af562b82ae0c4cb159302a7331a9c23784bb0ea64e62148ca350b62183436086a710fa21ecbe493b90fde159414886e8af9316c42a786c10e1a1a9c43e887b27721fbcbe4884cb0bb186c393585b8c6e4c0ac2cc5bb0cdd20d631d83bd10695ef624797bd053d615e13b825eb0ab169c75558478a0a611aaaed55d0e25614e25d9232b0a3219c93692992bb1613e38b984d860228d2bcac5050d4e2ad4307871310da12745ca83012f29612e24e886caf5b1a9c5d08ced020e5eb2c24c5b11a05611e17f8716893b1b1425d846f0ff21fbc24e94951d5556de14194d92b6d611635390c72f8633b2bb4c1d72ece5da2b38c20f2ce1610e1879740b0830344058583f841e09f25c3cb8716f560f62809428b07721ec4095839a42e486c37291e2b06f573c1b683b10ce12e1e5d18435170d60d604e9761010613c2c19c521181160c6004978f0ce560be30d8720b05b29d455c8abb0c2e54aa88ad6d30a06322a834c2370c113d6e88a9069032a3d6ac15d5d710d95cc631e85bb2e624a32c14d5cf06da0ec43365827a056497c2439244b04b189c31586310c12156456358218e1a6082c01c70f24f6600ac11d1532122063c878581b8c72606ac0fc7bf303d60862f58689109a4ddcc0fc87b2bb117ae2f785eab03b041c815581b8c6e2c6a99dc6432675606690b920b090e4002c0bc64d267560560ae815b2621604e35d857cb02347e4b16902ab01f455c81581751dbd547e5d2951f180d60365b7951f1791602e25d8aa2af330a1cbcc580988aa0da2c03d64b2e7953ee0ab94fab00b0b9c3045803afae212ac00c5bb0ce15fa65ca8b87174211bc25d86c52fd153f6033803b006a0184b3a94fcaf47187422597a2a9c312eca7057ff9eea41f40ca9134affb112c1df83feaff70ec41b657f98e26529c30b8c86a977073435d94ba9ccf060473357f7aefa58528f0d72907764782bfac6450b315fce362955b1d555fc61d9836ca85b20cc408485f89ea130435390050b6250b49dc868110be1b9abf7c03b007215f2a16c6a706b650b480257ed81a22192bf5c3752d255eb623797acafd30dd424e57e788ae187428497e587861002bf1c1e1278554662a89518afc312ecbefceab2fa35f4424557dd8f4e21cabedd6a725195e9620097a5080521ae14386ad10d55f661d3956eafaf17bc34282d490d711bc43557d58d725d8a843c5a5210d5f4e08389328adb15b431257d18b460d5494657cf958a169456557cd8dae1662be5c6910d2e1c12435c6d310d55f26373847f2b7d5f1e025804d0b4155663639558abaf1b1c14095d68b0b18a42d686c30b095f16017803309215f0e2d686c30dd15f063ce85510d9e1d4abdfc0692c8d12a6254810eaf7b1fcc3d257bb81f2057abdcd37310b55ede243914eaf6b122c3c2c7f30f095ece2a88633107156f601383632ec53aae3538eaaa18f1a9c86346ef8d4e5ecc14f8485091256f437757b38d4e1e8c3d393b910c256fc24186eea803193ca00500586b656fa755c6c520093aa675583d11d515ec603891e180de17823c0d1e12c5a3ff2005c78100155ebe32286db0b355eb625d848ea5f34be4a6f55d78d4e575abd5c3b306c95ea641e8787048956f6ade95beaf4f0084012815eaf4b114c1b457a3877e1002964c61d2591547e363951eaf4312043a9579f8dbe4f0abccc5512f315e767ef90b702d23a6abcdcffd1d6e05d48954d2b8302060c8954d23845e0bca68dcd2b1a36169c6914d278b62349a85ecfe3217a05a475043f787c60fdc304579983d25c12bcbc8330cb95e560838ffcaf275a2c04d57918ea6205abc7c0d9013d5dfe2fa85ff07f54da61d983689fe33fc4bbf817926d15e362de978b8dae166abc4cf6b2256065483a5787aec65d9c1b2434d869a0d92bc2c025021d5e0eb459408af031ae42de948b0aef15dc2bd83a9069618841b25369aefe05b484c4fb7a6d23edc0bc817d1c995dfe7d081671f71431e36284bb0dd53fc688d8fe302c242f2418c8310b6d3ab67f890c702d23ab2bbec04d070a00a2bbdc21103dd5de603984deaeef036c9de577584c2097c3279432a8db1804302860728d934662d68d18aee7041c5de5771ab4250cc06a9582aedf1a7417284f0a67f0bdc34f80f902ba4cfabb6c5570c120f1c1e183cb07925db41b2820d0af95db6130936104d15dae10685910aed4b9e35d861f2ece4abc95f92e6aed3177c2bb5613ac26177c946458d841a16349735767aec601cc1da81d70aed5d96369855106ea5a4c3c282b10ffa128abb1c57d2c26075a991d37326455d8603f809c8487089414381e90566090cbafd2e30f595d760c88f6eaeb70f0c30e936caeb315644d69310a563116495847bb8f764f7ababc5b12abf557c48f57558c3640443458722ab7318ac306891f0b6256e2ba9c61b15355d4636a873aa6eb07a49ba974f8b4e16229eed3dd21ed5d361d78388ae974f7c3a19520ae931acc2d8973aadcb18e405396e526055d1e39387252e8b17d4345873aae8716c418b973b2a4b549448f5491a9224c0a9d6c45d27595d06adb936f2a355cfe2d28588ae7b0a0c17d94ac993316c464c573b857a1b1c37456938aa25a4aad6c5d32b5952a630794a8ae67183cb99400187320002b5bc39f2d6d) (ReplayFast.packedGroup 6 0x11f45e98b5d180660cc28182830aa21b0c5fa879f820e4e6223ec6a7055a08c404c87e501161c3c36382870f3e0af423e92a928de313417c84f323ce2d0c59e97030aa2041c9cc8b30a3cf0a1c184884319db380c3df447d84621b1c15680990fca2aecb81830b08f91f96a138abb0d1640423cfc70f0dc22e9cb8184d928fe2e5204cca4b0d820ab404582310d4e0a1c18680990f3e479c23ec2310dc20ab404587e50dc213645ca8ba1173e11f425d85a72b9e48c23cfc6e101321364118830d050e1b0404582ad0e1e0f0c286942730ba1a3c17c84f102aa0b5c3df937730f62204676863126050266118830d050e1b04156808b0d4e02643cf91e7a5520be451a82bd189a380c3df88431439380e3d087bc989b186c13b8643277e19ccc4385cb2e1d1e7e15682310d820c34370808b0f3e1f963f28c4d156132b60f487bf27560aca626c2bd050e3006559937514391f9630d82770c864efc33983b90bba5a3ca5e83408f3f0ab411886c101320c340458ba1173e2dec3189441102e0e169369302813311d418682870c360f0c286942730ba147ca3784f10d1a0be40aa969505ae02649bb981b2815022e9c08abb0116292a122c6e109b2153c70184bb19d5022e045863d0ab20ab430d8245078e182411183850f3e1aec2dd8c012ed65f6c2ce479f8dc21364118830d050e1b04156861b0e1e60a423e87e50f7e61ec3cf47e584620bec978479f98fa33ac1ad922488fb1b8426c8b9516f62e7c25d835b243d0e16286878d2f4609eca514245811618f4156861b04621b841c2847d04f6091435d85bb1802574cbb5879e848b1b8423e827b061a1b0451a824508de2a8a122c2bd0d4e2ac4143863d0e1e153c12297050b460784336879f8b3a0eac23143858dc2022c26c8231061a0a1c360863d0ab20ab4387850d2592617411182f925e21efc9bb987b1102616c65642458e1e153c3a98817264e29d2045c475070a08c4156861b0dc2147cc0d808b08fa09ac543830d29f221f49718a1d014e091223ec63d0cde19cc2e085c308fa118a045c63d0ab20f0c28692c909e2022c11b86858046057a1c2c2ad0dc2186c13b863d0ce64efc2e1847d0c364efc2e0863d04ee19cc28f838508c511f603480df059e0d021c2c63d04ee61642ac861b07861434b4a8098846308c49c08c4d070a313c2908c41097611bc31485ad10c60dd42918c2e870b0ab4118872b17921a9c80897552e061a2c17c8c4130e260bc23784bb057a0a0427981072f7908c65e48c530632314c5e486a7070a313c48f887b0fde08c462685ad2e762dba118c559123e21ec3fc870d17921b1c15686a72a82310423a86df0a3e08c423e8c2f16065f240538c4b0d0a308c1de84350e691a1630f86bb185e029c1e1850d09e20554c3f80f92dca3dd408781792de508c6324855910fa20cc3f1887b0c561c3435384750dbe147c617847d2f92312c1188c23086a18441de8657292a1032118c61f0d760f0c286860909e208c4bdd447d8d0e1a14c06438598a60ab45e486a7070a31343cf8b0316de0a0423e8c4108de53fa3cfcbc916de0a0415e86c70d4e07a49ba82b318961ea4954879f05f21ef223ec61b04ee190c9df86730b46147c61794f910fa4dcc3f281e104c2097c11896c0870b2f24156861b16de0a0415e870d0d8e1a9c370863d070a1364620846f0976380c8f3884b2e0a21640f086ed0b4619bc2cd83330d164d5a1c2c70d070a11f2600c61b0d765cc223ecbc90a3e53e461743858dbe18f45e482ad16de0a0415e86c70d4e21f443d93b927561fbc15981e10b424f0c1c285a30b765acc3768c4b0a9e4c9cc068c2308fe11f42869220855b557415686a730165d941858c0717ea11bc25d8c01180a620cc234c01a702148c6018be30c660dd4b67830f10c6300457785a30c324efac29c6190b764efac05c5212ecb0c2c1898c08855b557462882ad301553de2259348855b1c2c2908c4108de2f2436386a72702148c6268c2f0c660dd4bb294f7055a4c8e99187fab0172f24aae831918a55576aae852130155576530988b30a65574c4058918a0a52a2c45ca6131166234603588b94c2622c55c53a7905e4e9c2c4585185fe6144c2358858c12055cc4248538c7a1564964822302ae214c31b851f1971623e17f886aaabb0a1c363988d0a0a5572c46c6a731163024c2386c110ce49b498186370a3e2f8ac45c6a731130a1c17f984710ce4a64a56588784be084c116587faace5c8420058598c326162c05c6e109b2602c91958538dc2614aa54c62b2951614e26c9852b0f71a9cc3d555d8dc213643538aa330fe557241ac225106962161118852aabb2aec551846f2ab9614ec298bf4b10721b43f798831806191436d8521093a2fd2c41c5ad1d5614845fa58818dc233c426c9852b0ff12ec701587daca2043c14682f0b0f711bc25d8e03109951063539440b0f349f416e5877842607cac3ac1e90b095576385884b109a21e4436955ca8ff0a1c25d846f0d8e1a9c18594f71c0651fac39d5bd005161c65b794b7174d61be59d8b9f061e5cf2bf9c6a708de5fcac36c5590bae38babf0c46f2fc161aeb9e8b94ad5701fcb5557df8ea61fac42b97deb0d358b466e833cb0cf12ec7fd409984ee190c9df86732d66116c04c8402ac0f190422596070b2a0feac32c6372c55)) (q (ReplayFast.packedGroup 6 0x1c4c2f4885ca9af4b24111851f10bb2a1c42e8ab2a8ff11d42ac863d25920bb494584f3309d4dd604586ef063a2872701c2f91c05214e55c86130d8e022c18386a70a0a5422377c6ef0e560c9404546efa6ea190c30e83c328fe31443778d0710a6155c6868631310951fe39586c701160c1c3538a61050e6234551846f28fd52d615e9481820e0bec14f5399844a0a1c36386a708de21343df882f05aa05cc0b59398a8ff0bfcc1053758abe153ca4094b528fe14144369374a96b479c628548181160c1c3538b6f174a510614382ff02ae184ca4252e7857a5202626c08b060e31345d3529381e6049a918c2d526de1c6a3d3c63d30b11bbe04583070dde1e9a837c26303c20aca677c87b1c4a2132430c5f909e11e9eaa08cf08f3f5504377c7f9307508c630e803b006a5ff4a7e408b9496022c11894b70f3e1bbc5d282bd0d4e0a0417c8107053e1e9c43090c70a4233c23cfc6ef05f208c4290852319de41bc43685050e161b1c353871b0bca28d455182810f3d41be35387a10ff25fa415e906e99df4e0411847818c1e1c4a377c08b046254fc0458231296e4b9c3c092930dde08c43538505309e21b43f7923119de0af451a5231811661f432286db09d25e523c0c52104611bbe0459617046252dcb81938109d2536c0fa86ef0f02141491852e7811652d41184cefa18e61146775293968248c60458231296e0c54a7046efa46a424c15891b6846308c455d458d80d209f2118c6e1011608c494983030e1a585c36394410d76187c49597672ec613cc2c68ab50c564b9c17982f10c0208d413f86970d3a0a3491896a72c2a5da4396806f10fa21ec08f84e326e61f4425a86ef30ea5eb2918d7ef2b7a48c2973c08b04620c0ca2084e91255163635d83032c2e187cbb3822f267a5db432492e70b1a5da40359774a883022c9499441156a287436382ad05222ac2a20c08b06064a4c18c808b289e09fc23e52938606585c30d935725524a4c34881dd045e0bc4b288a1d062e48148bf900f053628d29fed54115454d662a794d9294d49e615e828106021ef2918d3fd2f8e00a2118d507246208c488a8511246a38ac18b8b4115ba51fc43694e2846308c417c92311c06541a118c2312462541c93c808b26b2043c35383192a3e575a93cc08b24f24d66146815b05e149e618c808b2c1e585c310927903ea46a4a2093590d225fbcc39544193a607a447b53598116583cb0b86c70d4e53fc31084f329ae00ecae05231aa0e4d640458231246208bca8385570dc20f0c3108609304a1924a2082f90d8e1a9caae8ba51a1a344415e83190b5a557aaaec6a706325ccc55a54418aae0f0c11786210c121924b0b960f267a513c0ad869127fb1884bf797692b7a01740145231845e155c30c82770c864cec13284190ce5091668a8d09174e184c28282bd05020c0408393fd28e508c6a83870d288208c488a851124620c5c91a423184620be4a8394411c0508c6a8394412aba08c41225441a88244542888e2b222a1a9c55c8a352ff251fc436544181165104aaec6a70632575c15e828123d658b4aae55d7974a62445d15359a22a14449ac55d3829a06eaa20c2772881557618c8c4d2a3f041c80754e18dc2136499994e119e149e630c863d0b7649e4345976b2fde56f42ce804d005149e6be3859b2ada07b42bc806524f1380e36386a72a3e2874156887b10f21d04c278e02aa3f1b1c3538781055a21ec2828e03974a0af41408e02aa0f1a9c68a8ba70a0a0af414094e3020e0c049fed3fd10d953fe50e82ad10f21d04c278ab8a9af13ccae08363117600a2122c24529ae4452122c70d0d8e1a9c9188317055a091443d88790e824dd4678846f2a3d535e27983c30c3a581c29354418c3a0f0ca20547f8e160af418095d6a88308bc32193f304c24cec2ae85590d3607c417b8065302908c61e1861d0e1a1b1c04586a72c2e583ca20823124620c5c156887d10f621e49b993ab0fde1d049ba8d07174a5d3c15e82812e76343415985a30dbe5f8a9bad4e3294e2e7a918cb4116762b749ba854f057a0c04c1542318786187436384f30f02147cb6f82ad29fa056c43e9373246218f41185441a89e1a6c99d53759682529c59d52318f021414683974f1a191e062828b408ddf2cc459e846f0aa21bba156c31729ad08c636f97f681170ab49ba8c090a422fd4237808b180a4e0460185ad0d861544118870f0d4e1e04425882310b6148c5f1478185062d72377c4bb0d4e5f7a156c2ad04621bbc95482f9050e1a9c51a82bd020e0a7c3ce929906165cf22cfd28d2d4e167a377c781246208c414386c726ea022c38786e10dde13cc55d93810bae51046758b9f1a06041c2a89398a88316c4a2046ef8f0208c414386c726ea1c3c35386ef05f251fc6848ceb173e4e0423782bd020e340c14f94958aa25302a3fd23104624dd404586e10b622aec9c085d728830c2c91b4781a6ea148455d46efa46208c41439375055a5d1c68485b1174e0af417d81070dde1e02918d375011608c43708d13270214842eb8d0b09b233bcb2684bb061648c2802d79120094dd69ba8a4aa81711d4a835375846228d48f3c2fb0bd70af418682870d821c3cc0f85eb2bad31365d18099173d1f96186828709e20554c3c873088fb2ad45588099af92247a045c09901160ab4118870f0fca) (q (ReplayFast.packedGroup 6 0x60025c2c04300820ada5bec87916ef49ecb9e4927839a33ac0e68a9f12470bfca6c491f8d525cea160c30d123e21f49dc887b0d8e0a1c387854f0d4a56e4bab95c32b7e213406682c1057e10fc1a4947091031a94af143dd8c2210ec1ee85390be24dc21eec43b0a7205ec1ee472b886e10ec63141d388762dda0e6c1d30e560734954830d1102247c43d87ef29f92206186888117211cae0e981cd255253fc9ab86a114622a545c2937e83a753fc39581d290af10ec29941d390e6130467786a7039a0ab4954830d0d8e0a1c5c581d3123e026443d87ef0dd60af428f8b9683a7130435386c710ae0c3436382870e1e2df45d58923124e055c0e9937e971707349548b8a8e5753fc43984c119de1a9c0e6830d0d8e0b44c2e84f30e56541ca5a8857857a215c375472b89821a9c39593352a4e21ec0d687ef271e33b2677c87309821a9c36386e1050e1c3c24a846f09b233bc9bf4b8b89821a9c18686c7050e2e2ca6d891f013221ec3f786eb2abb0af451b4b85857a0c3436382871709549e31b9282970b21ec9d587ef05661bacb9d81e10b462e12a83c1cd26ae1a8418686c7050e541c37582bd145d541e3f7981f05f628baa7fc1cd061a1b1c143870f0a164aa4c2e87270e4a144c2fc868f0d424dfc3f2887b0bde1fbc42694ff153653f6a7e8a96a9ff11bc5548099154953f6ba48a308017002c0ea54f7905e2892a70c1191559536e17d8a3aa6ef10cc9bb488191025cf2a6bc4bf0a654dde27e94d7252949e622b9278852310d465441cd839a0a4417c94d9153d22069bb888126fd536636386a30489535e0b18536970b1b8454b8aab28aa5e7c54c41cd852207343548a3088fb10ecae141cd852228c417c830d050e1b1cc0f87ef0f42559414882bd2e760a742d181cd08fa4bfc54b9749153511f6a3f8a18852311f436386a705f20c34143982108de2e14148851f155917ae32094f685231a9c5c286c7050e0a4223ec47d01161b1c35384c105f20c34143981f0fde1b9c2d1982108de17acab28a0f28fe2e2ca5ac51f14652e2e2f584c1061a1b1c5c5887f0e8a28ec51784f9086e14ca5c5c91f260618dc5c5547f8c364efa5c2c6c7048911f617c85130a2a1a9c18686c7050e1c3c23e92f12fae17b4981887b0f4221342378b8488fb1efc3d0847d170b1b1c143941f30ca2e1223ec47d0f7d5106c03941f8d4e0a1ca5a4291b0ca2a3a122c287061a5cb49ef82450521502e8008fcd02ca05ec7d995691cb533ae36386a7050e0c34c288ceaa22b4dd41a14ceba22a1e7c67553fd8bf217fc33753c385f62b8a9bac06b00d20b3a9b8c16505b949e630e986283a7153c353887d10f621e49dc884d24f64c9ca8a847308e20b742d981bd03a608a400551e782de3a3a88ac51310e5093e1a1824f0679401622b86748b3b18f42ce437f8b821b7c31e837f0b31215eb66885699db0d0c19e8277064933ae8f38b9a989b153c1ad97b498030bec51e479f86321e7a2aacfbf02fe3fd2144c55505121d4a5cfc7a10f5d2e560ab818c95bb1a9cbf049cf85fe611c0ab941e90e7022c52542ad8c465cba150c6a70a9e4012148d72d2921091643385ed25324bc2045c245055a508c12282ad01160c1c148832125520be429082a114c20a1c11282d50f7e1fe49fe429185222aea435c4ef26d90ab6148808b055a0c7ca8347af8d4e49e2156c08b10d60c8418386e10a4213641568a610e1e08943d784bb1c4a4e623d7c6a719e20bfc3d79370855b0ab45a0486b8522022c18386a718a6622468a47afa6ee21ccc2346ef844a48c2122c2910116091418f8aba848b091404586a70dde0c9415087af18962e7c1438ced30dd1ebe04583070d4e153c3d7870f050e4e64290886a8f5f0a44363808b060e61c415e82810a421ebc62042a181160c1c3538b0315ba0a1c150486b972a33b4c3547af82320ad43d787fd2a811bbe148808b060e1a9c1908c53050e2e9c150c2bd020e1bba122c29101161a9c150831f04891bbe17d97072e790ab62828b03311e2cc2150c08b05420c8429082ad0a0a022c19083070d4e298417f815710d633aca938b3088fb1fe4aa042ad81160c1c6838c51168233c42a7870f27310a86148808b060e1a9c6298d0928823452148c6ef05420c0c95482ad0522022c183847c85230ab4045830705022e8c5cf8291123d204e2ac940a855b204c150808b063a1b1c4e782ad1439273e37782a106064d5c34592a901160c7436383070d4e21ec9d587ef146a0af4b9d82b30b4607849e186c718022ac2409c28114690a8637782a11026273c95482f90bd628d24e7c2870e561a9c62689cf19db0af417d8cec939f1cac04583072e7a3132150c8130dde022c1838c4f123e21f49dc82a10d4e187c3118c4b184616c499342a181160c1c4098c4f123e21ec3f787a10dde1a9c5b782bd05025d24b9d8107054252ec62548138dde186c395808b064a4efc2d1830710261a9c43d87ef2e7628d2377c6ef139e2ae2701d44909d23e2a4e7c08b060e1a9c28294a91569214e28294a68ddf1bbc88a885290bb18f436f85bb0b31214e045872b060e1a9cc1646ef9572022c377831d1c06214c37786c726ea0ab443d87f927fa1b1c15688790e82022c353947f10ba535c2ab869b0c0a273c4e8975b05e9217636382ad10f21d0435386410a0a) (ReplayFast.packedGroup 6 0x4dee30c85c92d3a4fc42ba866d26f61c029e4c40921194e661dc96a4a71f4a7c2da53718d964d12993c6c10e594b4e14086b51095431e2d18856a0df0ee4a2b4e2ba5a6092e10781c5049607b2712c7e3082537d6275869e9a57049408f86d92b45347635b87209a0344fc8a984871f9933e614682f68ec71d8c0844ceb813a027cbb0978f2a9a0074034810d1fe132b61df844b07f5321604e9761046a0bd2641c01d2a51040630e8100977f4bfc106859a973b155cc364b8b82ea34aa5c0c6212b792ce630c8b8a95bb1b2cc2d4231a7ca08c253fc6b12a29248e356983c90b31874bfe48578d624c9a416c1c32c311f7630e866e8eef169c68e43db86b6618c9df84310b460f6c3ee93268e7b2cdc5a5837516411bb63f194d08d8f1854677429d8f421fbc14e94bb0dd917b61438cad124d16d61db84628aef089497c951a89031b6cbfa447d88ae10041fe958307825accaf942898366055c41787772555040622b86728117040424080990202022c38782870d8e4dc4144847d057a145c2818b8088fb12ec23786a70dc211f2144c101051212022a9c5050a06320a144c5171245022e144808b09f2040223ed0c710b2212c6fa8e2502a25de416742898a2e0404240892309760404144850510ad0a2649184bb19d60404279946f124612ec23786a701321b1c143870f190a11f42a7927905122b92240c4f901150b6e13e8342854355b42bb41018202022c26086e126e21364150925e857f07140fa42a189d2055c878428986124e62080c5170201056636d94972fe90406353906f01324dc4080846f27923404260848110e62e7428582bd3021040615086510d4e026436382870e1e2b742f6935914fe611c43688670fa21fbc42694ed25320a24be2848f09161bac37385ef0aa60e8415f85b5105a24d417f810105b6056439e45ed95ba02642f68add26e21b8459c8e251c56142c26c4b398d4e026436382870e1e1d4c3ce941f147d2b7615093710d4e026436382870e1e12ec56e8d0126b2611c17f8cf510da5564a76830919f2614c59c4add898221cc04c937109762e7415e81070a16604242bc0990bdb33ac5df42a1a6e20264150808b098217b4237938e8a7306cc29c47e582d23b722f6c6a70d8e0a1c38787e5109a17b443698468fcb0a8404584c10dc24dc426c8e248bdb0a8404584c10d4e026436382870e1e212c42c86eb057a2efc150808b09821a9c363870f050e213440793cb2fe6026456e85ed10ae1aec30f87e490af325442b8d1c95bb0a1c353870f0d8e1d4c3f5884b10b24f2c150808b0c464fa435d8adca7d3130435386c710b21bac15e8099050e1c3c23e53cb8542022c26093c9a6e202649c7cceb17391f9626086a710961f92150c2a108de248e04c9371061651045ce42a18d4e02649c782a11246219c94c8ced85fe33b2150d38f26e2026436382870e1e0a8425d93c91c5614ec71253c98e1e0a1c363809926e24e3c15084bb0d4e212cbf988590bda431c15e8bbf0a163216a378bae8543340467f8c850a160a84a378cf4a71f1a9c36382870e1e14249e4938f308d4f262848e2b279212ec35380990d8e0a1c387884b10b2431c15e8bbf0a1251bc23e53c98a124dc435380990d8e0a1c3878e2b173a1d4c3ce941e85bb0a1c185818f05b94e3e4368e2b10994dc62909370a6ff187cbf74cef86b633ba9bbc48320314dc604c8513011613046758a3ea52b01a4231506f85fe611c433929919d933be21983da99db0a1c18594ac99d71a9c36382bd283e576c3754bab8c5a10dc32b4b978c52195a1b7c6450b365fd40f0836f049210445c8d37d0f1d2e1689981951ee529fe36382bd05fa54d43754927850e4f22491c7132852183c64e47e58ea621643f597d1279517b635385b1189a327223ecbbd175e153caad888087bb089416a41cd8c8210ba04cd37f1246073404c887924f6055ca7b42c18876184432e4099a6fe248c49381cd061a1b1c143887b0fde0f74160847d04462a7c04c93cb159e169c3218ac90ab24b2223ec2c107861c3c143887b07ba153c36386a5109a11b443f87450fde248c49381cd061a1f942798a9f098202649e58533159e168c218864304ee57e2160c28710f60f74363830d27562e143f78923124e07341608acf147a1a9436382bd2e760acc37594550b46078425f8ac92f3e2ab21eec87b0fde248c49381cd0d8e0f749e58a9e87bb21e493d8923039a168c1ee864304ee11f430e867108962eac4918927039a0c3414382dd25e22a7c547817302ca549a23ec3dd1246249c0e6847d172217b223ec87924f6248c0e68c0125e10f7643c927b124607341868287159e16b41ee83c302ae0b741118b9715850f760e68923159e16b42d1887f0e8a249c186828707ba17a453f8ac909fa10ec23e8a8f070e535c55643dd839a248c43c927b159e249c186828725e22a7c260887f0e8a21e493d887d0fb629fc5c883dc98c718ac32b4bab84464b242ab8ac2972f155c31096c915912e4653f84f5153d17b613b86430b4621fc3a2887b275621f43f18923124e073418686c7050e088c2f68ac314fe155c30c94010ce22a3c21893e90a660284372906e9313184453f447d89fa21f43ed9295086621fc3a2887924f64ddc29b817b05ad0b064918927039a0c34143847d013226241604b8b8c7a))))) (q (q (q (ReplayFast.packedGroup 6 0x15846e34d7d9bba160470b495b92b627f40f4890a9acb38bc70685611b9534a6358946093f7378c6f449098ab227ecc2c86fd0aae2424a2b83b920de0cd47be81110a9a13a46df8d7d02c2369a4fdd8590aae15644849457077241bc2fb868d0e46616c302869b05de0bd41978ec89213616437e85f70d1a2424ad689fb059a09ecc1e986c93f71a4c2fe86030d3215640248047009a27f421784b5133a4d944e64909b0b2174c83786fd0ab2157410f81f10bfa17dc33993d31a52594c48485590092256c4fe890b2c8207a44e68dd71b06126c6ea4909b0b2594c2e9906f0bfa17dc339845f0ab2157410f81f125ae4a9c4ac89fb121226e40f497d31ac9594e83785fd0bee6164339845f0ab2157410f81f10c0a1a349f98261059a0c9cc36506fa0de2aeaad6c5570ab256b2837d06f30d556b61dc9652a0df616437e85590aba087c0f885fd0c0a155c2fb868d059a41bc1968327065e4fcc13187232c6a03541dc95ad28ad41be2ac855d043e07c42fe86050aae0984c32827720dd61be11d8decb0db1c8cad6586ba9da15642ae821f03e2295c6ee81e9144d53b62ac8acaa743087c34985570ab21a34a2b93a129d96196c2c86fd0c0a1a6c2fb868d2c6a0cd439182ef30b74ebc70058598ab2155c10f85dd00e20b3ac29c1b30a162aeab4dd69b2579614646b88db2fa14f8e9f1984f82ea058c6af5847843e601ac22c21d2e0960f62fe85f7066619cab1dc5fd0bee4e329d7d3af15a953b62fe85f70ce5518630994ec9aff58ec6be46e9a8c21ba26a8cd7f1aa206546ca53e3a7c63582c1dc3bb2e09374e2ac855d04f209dc0f74dc18d261a343814db39b8215846e94da99b6636a25dbc5570ab22ebc2d28bb69bc735a42438de2b067372c6fb82991af960b6109926eb057155c2ac97cf80da01ac2ed55e388762aea694c5590ab6578a68cc5591a3134862ab85592f9d346668c85b10b4a34a268cc5570ab2346469058298caa37b2c12c6030aae17dc2ad83b1304310041b5581f8ab2155c2eb86930d1a0d0cc08c70307764fea9ffc20727fd59b6078966cb01b0eec2ed580bad325ff61db8468aee75ff455b4ce5aee63392c03c3b92e0960062fd86010cdd5ff64398cd2aff35fe485581711d1d5fe60b3817d1cf15fcebf98fcd02fa396abf9c1792fe54e2e1db938aafeb21cc55b57f383063a3a910d00b245e121c91057efa2ae497c2989258afd31bec25257e39a9635f40ba8dbeaf935f2476f57e1806e00d401c8fd51d2a05d488157dfa25a05f475d57dd8a5e14b492b57dbab721baabebc5d9104a216abe8c5d30baa01d2be4d15702ea058c815810b21e55eee42d8a64af6b016c02f84daaf5b3b64876816920454c9e31b93268e8721e43a08742af3f191436d97c6a86f1adca1b5795832a4514204914aaf23102478844178c8217e420b866caef316fcbe653df86024f7abb6c30129c65f74151535ba6b61c1a2c6c06f0b1952362c48a64831b041cb5288710ee606340498095031221b43e8886f27721ab430b835b29da29fca468493040a0e9c0e7847108e604ec826576b86b64052150c6b90b7a0a82bb3c24d10c95b9618d96e4ad970134b65576586320c6c57a575fa4023b0c0c0900a8d8f13d436357578d6213d4626574fa6ba5d7c1244877850e21daba6c1432a6548269048ffd090e4852ba4c10720295cee0ba8eb0a9d302bca3294e8ae67552c1a0573187560e32b97c6cb26054e5608c9394a5eb1b3c97a572ba532249a2f6c6d10bd95c1e433871885b3089416c57058ab2155c2ee55fd861a57f2b67d4270786143494353df8c1e4f7aaecc6cd2bb10d462d0859b06a25d32b66c21f059d08ce145823305ed5b267538163223d5b0683b81951edd4bd631992f4ad4f043cb288cfcad4b141c30b9472ad1f205c9369304ad0b01fc01442a18db6191424082a10b3554c608c9530a40f3fec2449206ac9b3cdc0d090528f5713e43d556198c76029cb9556079ece41cc0ca912497c3148c2908be0a69318fc9a455f98366454a918c2ff09fe48c2af9c1570a0e5082ae0c1192b81579e31e9614abc70ebc1c5453989f214e2aedc3c30c3a19cc1ff80818102502241ac70f1069575e28483c32386100c22c93bcab87187422b91c38786470aa30d4612d0957060538f14ab7f0c6c1898b0aaa4b1b04a928880ab7b13cca534beb987602645f555b9898221ca63cc09917b90a461488c788e8713fca5347338e861ccaad9c6132b65554625c955085b30c3c16c51c38a120fea8ced1c31ed608f48ce555f8a7e13c2aadc5050a0e31daaacc4871fe954f62d085dcaa6b11bca9a53cfa79e45caa9ac4b909154c8e99184a2aa4f0c64a5455158c561ccaa83c7152a7953fe23784b9299d504ea098870a9fb10dcad987152821533e387828702321b4ca674877823221daa7bc0e108c953b6280885710361c6a1c1c3832c29536613e8340848b1b3412254d78c864b22a5dc60f2b6552d630e8510a95b199c30454978a7e4c5aa41c61d26755156326873aa88314249454ce18e865582389c61d14ed161630785852bce1c4a66bc0d1015d326666b8ce10b4e336a639cc9918e5347e2d685a51a3d50e6038806f0bb61c1a9bdc6b926f550a62e48674a83f10cc1de9482a6f718fc36a937aa7d31adca1c53e58876119a9e5c1991f15) (ReplayFast.packedGroup 6 0x38346fd8d769a7738346bb85570ab635ac69d965d1a9134ee7068d771ad61a4c34687050fce41bc2ab855b06d60fd46a28d431a761b942988509156d35ae6b58d6d8fce38340ba81631af235b46d24d6b8fce38346cd817502c635ac6b68d989b37366c3f386930d1a1c147068d77202e49bc6b9963900e2042c0b18da0a4df38343728ab70aae156c284836a9b3f35c40858d9e9b371f9c7068d7720de366cb2a901782ea1f9a6cdc7e71c1a35dc837963900e2042c0b190169aef38346cd8d76a283087c9a64ec99a6e593c69d4d779c1a155c2ad85f71aee180cc104e05819603246e18b471bcd35de7068e052c7201b43f393bd1d92368c0b08d769d93059c0bc8d5e9c4338840bc8d729c0b3814085935e9c5f155c2ac85b10b5a2782702d6ef1c1937ce1d184432722131a6f8c49b0ea1375602280431ba9363e6c78e129b9304e46f94dc381963722665cccd0b4e332a5d9ce232cde385249acdcf126a37c25d4c55917522ecc3da85b117612ede1e6836a8fcf1f9c6df8e0d176e3834702853f1aba56842fb86031b852ece2ac8bb3175138166cd8e0c9bff38742048e149baf155c2ac8dd69bc30e64b8e4dd78cd64fea6e1c4011b85363e710849b1b1d32f623784908fcf383430186990fce37846eb8cbc9bf7155c2ad965c997b365401f80a10d2617f430185570ab61a3469a802d27c605c405d94891b7636e483783a92c5a45046db842f1b6a0dacb598daf0e0a10241e68dbd027a1b9465e4de18fce37826fbd63f159a37be71798291c3d3786706935f2c7201b403896809baf370c1fa84f09ba71c0c6e8c5fd0aae17dc2ac85d7308a19ca6e1c5570ab60daa6d5c1412a651f9e70687e71b370ec4b1c4d899ac236ec0c18d349b0f150406f8803829e06ea3f3ce0d1b7e1f9c1d4c3a91bc51f9e3f38803176f4cdcb1c48038a7e58e402f9825176e03c46c947e78c0617f4050842f0d261a642ab855b022658e41b5948900da01c41c99337079a12d4b4085291d92385c70f80c10812110c3f388031c4e04c424d8e2d098e14146584cc181ae06ea65ec5570ab2330465e85a50b5611126b6c0eb2cfe58e26b1c6930d32012402684b49aaf0ac44724d4f808e540a622ca65188a0dd461a4c178bee305a69ed643257934961f780089a430074acb4c178d1a1c825f9c5590ab65cc25dec0d103752ee626395b909952ede2ae855b006a5a125aac20f04a249ba5a9c25328c92d36057801d023d2d1e03e940892631acc3578ac2827f17f42fb8dd3027e60b4337413f827e17dc9df98631213084cc03413f8d261a34705813e8f6b169c2d28acc8ec31ed40c781911a9d04fe09f87008437011c025826881cb086c6fb8a5701ca0a9c2ac855d12120394183821b0ec238bc2fe86050aae156409f826104ee24c42eb49358562361a12dc50517e5039652b80e504b60ca470449318d26155c2ac868d30221c023bbc5590aba083c0f845a99a4236ba12dc5a90eee16a418e825b060a03923dacd810336354a3bbc7610bfa1814130813f1c091d8610d86930bee1a342d193bf0e021dda2d4cb47144d096e12d821b1bed096e70485f70d1a1c840728a3f057a0cac2ae855703ba086c349868d15a61c0c6329853050904fe2ac855d042607c2072cb4729da2d346fc80e50d36181417a821b1bde04fc15e86930ab21574346944f03ea2d4c3818dd12afa305a09fc69b289e2b92072c13f04b636245728b551bc2039406480bf018a36c46ab8d3d2a96147cab340e5843637bc09f8ae504b636245aa8de1040e2dd4072879704d9039610d8def15ca2d546f08207254235b409a89351262155c3da87610b524edc1648dff07261b840459705021201bc072811e96ab155c5d7821b066209dcc0f92d7177916a64988baf0b524eda12dc13f043637bc2ab85590aba0104155812f1ba207c40fa825b257207dc1098d571bc237fc05f8931175e2edc2d49442827f086c2ac855d027e37440f881f504b64aec0378d571b862ee46c4819b0216366a09fc21b1bde155c2ae82ab1b122d5408f806f027e076c6b14b55843637bc2ab85590aba156c0748d632c7a076c6ff80730b02375c6fd4b4d968e1a6c5a68b55289e4eba5aacb5506022b92690d62f1b55305e1558d88969b17dcb2c4b4784722d1c0f494ec968f15642ae890884871aac121490983ea3772121c6132461086e4848e2f121217f42fb8d21169a4f4c6908b470572181434d855904d60cb4177821b1a4a305c62e86d10c6a0c24121421b84364d940a882cf168e1a342fb8723121217f43368057076e236c9c353d39a424f4c10d936502a20b3c568868d0bee2d1c3919365121217f433693bf04f6015c1db890b254d4f4e69085f7121217f45a6c66f15a12d1e4848e2f1c1651841938333121258ec5a38ddd30de38225a3c5570ab22d345a885a5168d4d9648486930d1a1bfc9e99364a8c317f43028333064e09829e9c9090bee17f4337869b2c76181419682ef0d1a4d5cc2d53658eee38ba96bc5a51bfd3b262ab855b0d1a143c1b54d199d9236d23bbcd190aae156456687771a49384670883a7074a3862708ce111c4541be2ab855b2c653b266d585811b7935f66be8e2e9c1715642ae961e9bc715642ad8dd7871a147c1c54dcb9b96334c2828d149b9713fc27c8ce89b8f126cab74d839c16)) (q (ReplayFast.packedGroup 6 0xe47ea438591a635541c2892d0d6e0c0c3918623063a4a449ab88af11460d6c6ac88ca870b0e1444e4d3790fa20cc6314385912e354c19188af125a234c6aa88cb28fe34e42d188c50c620e1440b88571a6d354e6a988af125a234c6aa86b70e461c9431188a306b6356628588a30ca2018401d8067117211ac21d92409aa7354c6aacbf311a5354e6a988a319e6234a6a9c3230c560c344698385102e354c448438586460c3436683849aa724b4457835b006e00ec42b85a30b4a041c46290030dae0c9ca034d4f807200ec310857c9a9b00d401d88a311960ff42188c629a93183432c4d418c36347269fc92d007622fc98d88ca9a77058c0b08e5a9a7316fca3f4c7f919643dc462492d915e24b446688910a0a538c43687a10f5e225a496c92d18fe34de4518cf38c46143401a803b0786100a63fc92d18fe2334457835b00c600dc01c803b00ca225c045889d06060b3c44882bd1fd645ac14d91dc98ff24b45f9c935117d26e601b803b117e0d6cba4492d936e26e40328063059e2fcc4964bfd863a0d025f9c037020e3fca5aac26525be097a504c5ad13bd1ba6351829b05321ba24e3c6190af926c62a793a893473f1c7458169214d265e307871892d3427c798904a86470c8c95988d692b3183ca7e493fa27a5edc7e44323864624fc4ac49539c963ef40b18fa4929f04e47f7493f864624fc007800d02bd24fe191893f12c2145c4d1806300ce138c4a1830b129e50944cf494f80c6003c08f8943136212fc08c832120f524fe49f894f0a2e2ada4a7c93f00c6019c439851b09be254c045894e92a7018c0078123006e00d449b8963097604647cc8e6302d240f24a7c037006a251c25d87e5a1e21f94813493f80c6004c033852909c6254c2918997092a0e244b4808b127e271ca3c894e938f13044e3496980ce004c24a83890982257c190938112d2271e1ba924e932f265ca128962932f022c290894692a7254c0318061001e004c032806706424ab49c086dd256e27cc1c68123138e12e4291899706ea46b484182b1244d25c61ba92e892df2554045896e8647235c032864d064608bc008897104d24e040f849b992aa24b415e8a0492e301840068523016125664ac89b91412022c4b849fb8d6250ba49ac6bb26fd1f9e069983e8b5301ac0378d3c809f013c2d4800901721c1695e85fd2ded16a65aa804f01721f9c2d4870507520d542fb95052386574a3f3c0b907520d5430186990bee0fecab484f08b532d54027954d07520d542fb91c316aa02e40dd85a90eee013c5aa80b90bfa18142fb807100de053c5a383310fce09a4336827c8b5324d402786990d3616a402884e901f524d65aa959701d602e430181470d32557c0dd4705867216a66e28d550182379a028c0350aba156c6a7404f9a9603140278c7f00a234dc5f985a91bca36140628de9093601f46d680b91a62031405d8d5501720ea41aa8d6913f605a404a8d970faa101ca1945a980a231fc69b8bf300fa0ea41aa85570ab235142d48777067236046dc8dbd1a3236d424d8cf32c9e36a22d4c05118fe01f42d487770d26351434687051a6e2fccb32963f0aae15646058c1117fa357c5d945a98eee16a449a8d930556377249ac777066224d269bc6930d3234dc25a405180a2352a63fc04f0172200c5aac07d1b7d013e6a5804f0a8201460638e1e809f352c06386930d32013c25a85191a9a387a027cd4b00fa34e469d805116aa013c2a28d8096ab15146dc405187520d5430185f7080615246df404f8a52031405d807d009e01441d485570ab215146a98dad1b6a35145aa8347093634641bd8c7f19e61f4c1ad87ff098d34ee69c8d4b018e01f41d483550c0617dc1ff8db71b16383c70c849b0a7e38641d48e1b07ae120c6364d399a9602ec06385590ab62fcc1c8842b1ab134de1d596409a63051c0dd4d2d828e5a0203ec0c3017a01f4b2f8d2d1a6e34c4b90818f1a6534de061807d1a76597c6a28d49017a34b45aa8d391ad635042c08d37008e59b469f4d378752155c2ac803913be158469b4d3f818601f469d80bd1a5a597c69981931a7e094cb9b407d9c0a02f403e8d5c9ad7107c6a6407dae4201f26afc3a906aa360c2c08db280fb01f430186992cc613c26a6c5590ab6562a6a2c3b91bad0dde1a383769a7703246f64bb7872e4d2a1d4ce0d291238342ab855b2d660ea23f3c6930d1a374a1d4c3a90fce34ea0ffc5570aba37acab181fe96a7034c5a947e78fce155c2ae95631c1637aa3f3ce0b03fd0ea669d87e707522edc0a4810b1b42063c9508d8c976f0ea47068d770aae156c6b9836b07ea405c6a243a9875238342ab855b176e0dac7068d7720de1f9c29883f5202e350a5dbc7e7075214c469d8e0d1aee41bc2ab855b2caa59740a48d9f02c6350a1d4ce0d0aae156c5db8e0d1aee41bc3f38d6d1aee38348378e111a7635ac1d48d9b1af21f9c09d82b91b4a370c6cc8d4b00aa1fa40b18d4d1ade4b2c6ce4d4da0de35340a4810b1b4d35362038d711abe112420486551a9a50d46b44dc39bf638326d2cd771c1a155c2ad90172cba352a6cdcd790fce04ec15c8e0d20de155c2ad963906d601c41fa965f1b3201543f484431a86058c0ba8d9e9b3300c40168ec89af3382c6ea4d6d8172370cb2f807d2d5d0ea61d48e0c9ad735ac6b68d489ad7) (q (ReplayFast.packedGroup 6 0x15c28d8387079e019c009838b0f0600ac002806511da23ac47d88f11a9e0dd408c88f90bb6421a1c3c3cf00ce004c1c5809705021e0c136838714ca26ac4bf89f713821c3ca8d846f1a9e1b4c3df89b113bd0e1e0068061000a0f3c059826d070e26644e480a706ea0464785438783d21b44317809705020f3c38586af070e257c4b0896308de5faa3cac759063e1e4c04b826d000a255447083a5126d00d603080350076019cba885f50bfe5404201853d08d11bbe17e86ee8f2700ac4654783879e22a4002888b0eb200ac3c187930866145c4ea47938056018403383cf079a1194006800501665b523c1c06100ce00ac1e783cd08ca003400280b3007210d43c180a71e851e0e01b9023012e0a648fa80970536484c01a83351db205d48a6477f8c0e0ffa205c6af27bd0f3e2918758874b183cc2143878c1e0e161849740837b06640d09044812f06f404b89330a4600340028061015e2464015892511ba019c23496d9122506f600288dd012e24cc030800d0022019428e80b31226015c0f78921014e24340f48f5680af0014008801300ce06f2015c92d04da015c2fa802b012e0e1c182402b8056224413680570bea0e144698097273e22741c3d5e111ad0e1644b826d11a60a040328005002207b487b826d00ae17d401d931b0072194404b870b11ae222c63f88bf2bc207a4205915b0ac2466a015c8cd112201940318759059e019c1c2851b09be0e1c01582bd074900ae01b8943128e00acc3343a5801e018c09180371fce41b408389430232267a1c3c26d0602234a1c2c06500c60b3c1c2806500c60b3c03384e323c60af44a195b9242d09b6448826d00c600e40328387074a0f3c8bb8299059e478a1e7c387079d0e961c3826d00c600dc03283a520010e1e3ac94b7001e1b5413686b70e461c942fb8011051e524a1c2c387070912960ba81611cd108c61188a0884db0be43ac826d000a018401b8035001e00340088065296e1dfc35b86d50f060c9c194832b015e057c381870103da0a3c2d184a511ba24643c9890e894b22740328005002207b40068061015e09b449a8063006e00d403384a511f24e5c3c9c1b302ae252484c823d212d1296141870f096e1d64002854f0d66102c44b85592582129423694cf11651e0e3ac86d50d6e52dc136893500c6003c008806500ce4fac9c0873b0bb617f437f828f094a136a3bfc759296e22743bf8929122e022c486477f8eb252dc007800d02ae057c01b8035007242bc7d98e79053205d4864833521551d6604b88d687db186c9f4426d812e145c46b42318b62169c4f7422b8c3618fc33741bd8c8a1b6c28d83892c29025e3ac8097037a18e45f988cd045609b4181823084db1adc01d87232416188c451835b115d08ae1f680970eb2233435b81bd04da2fcc465860d112218e401b803500760be414d87231cb640643118561114608ac1e9930887db00dc01a80391faa3a541f6818122ed0fb604b83ed11211d6604b8935112e22fc13681bd0d4a232cba188908eaf05a485f4097812e234a2dbc3d523990fb61818039006e3f540de97e1065645fc188810712c10f3e0318065074b0e1c1678384870f00dc01c8295052e3f521c2c037007245c414d8ff286470a0cab2426d812e09b4469889130ba22bc0318061006e33cc28581bb020e502a136c09711a6186c17c81bd0c722244181889d0622089414188432aca1f0436086c925c623349ee88c48463227411287c5112d025e04b860f0c5600144458897115e224436683170d5a0c04a48422b800a222c9978896812f025c45741d58c7a5de204bc897000a025c47e81d5159a4cbc43d87a10f5e24920eac005012e23f499788790e82248c4298982812f025c0dec0051115025e99788790e82248c0de8097265e21e43a0892310fe1d1401a803b122224a41e1861d2b860ffc11897f52b7210c42798532812f4cbc04b932f10f21d0449181bd837a1c4402b41bd8c3a228a04bc8cd173e21ea03dc281136101e62fd83fe8057041c4864005800a22bc0838890800b001416888af070a1ab4191850505fe00ac3c0886724da57f444b402b915e0e14388892d006e00ec69f88cb00ae1874451835b060a3fda002c8af070a1ab4388892d006e00d4015803b0a0a220c4488301000a34fc465855f0c26015ca3985f90c3a21b445187d106b626e40c684911c9e14440aa816308da557c7e040059a72227411788af070a1414356832300c200d401d80670ca218ac30781bd0f020014451886f078620cc03c840307fe142421884690cae50042b083a880f30e1445786ad0a0a1e0443687d11a7206f44518005006e00ec03c85a30ac2169480a8cbd118a14241f688b3070e22e48098437115101e61c288af0d5a0c8c282878110da1f4443788331a7206f4451860f0ca2353463185091172554421b88b30a3e22a2002c3851a7e183c1918d39115e1ab449686e1047200dc01a878110de219c4198e5b24da18ac386822b0cb219741d28205018e001404b87590f924d8c2db4005840a001403c807b03aa5be4418878284570804062826d0f2e1e543bf875703aa001404b41bd86460e1431588af0d5a1c3411c8037006a00ec28086170f0221bc4198e5b203235ec1e783d31072197403c81bd04560804062879304d9260e4f189831a9f1ae46a74d39806e) (ReplayFast.packedGroup 6 0x26341fd86470c82028c68e89cd13fa280c4ee805b00ba017c505927309c216b425f925c8147028c3c985ff008e013414e8743007a26341fd864713fa190450189dd00b6016402e805f0a5614bc0528a0b24e613842d681bb22a102960268047053a1d0c68e40a38f2617fc023804d053a1d0c01e898d07f619043238d1d139a27f450189dd00b6017402f8a0b24e613842d684bf24a900f614e87930c8e27f43208a030c9e242c44489dd0876147c4e684fd009a012c01e80470092422c8d892491f06045408b81e703ca0dc41b980a501451e4e023804d28060a723a1c5f50bf210ba375c64330c609dc2fd93f2853b0a744ee899d0dd6283402d8059037606cc27f87928dd70a744ce89dd0e86280c21b88390dd613f44c646eb80b2005431186ea8e870a7402c80150c361d0c375898c8e870a744ce89dd086613f441c429d8e86013442988a3053a20c420491469063011c79e4793808e20c214ec7930e86214c14e8437111621641e188a3112e006c02f852f032e4cd443c8741113a1874a89489d9402529c4f34897912e14bc44e48a380b601640dd489d809a011c0248eff0812413a44bc04d008e0124bc890849117222c3c9874300b6016402381bb036625d427c883190623ce2448c19903424142429c89100b6016402481bb10a64232448c0471f09222e3c98743053a006c02f83cd06ce10cc41c83cd2cb63b641eb924090bb1a2c34784b49073011c41c4743853a1e4c00d805f132a1d0c4cd885906ce2172441c0470092422c7c181950a6d21764b9805b00b206ecb2d81b309fa3a348a583d32279216600d805f07861ebe31195128e871d0c42c429d8f260a743d7891510b221e43a0898f0602558242cd52112811ebe14e879309fe1ebc3c9829d008e149c41c8893086e013442c898510ba26040f1936290b311d431097e5251602440aa83010366527ca7148399f0620c60269259081249423d7c29d0f2613ec02d8059009a011c024843321163e0c0dd97948dd74af4bf246a9809a0124375429d853a1ebc4958a070d721e4c35485570032017441c8831140120e600b8019008e012421b908d1f0a149c05381a108ea1b64483922d0d3e0c7414747af8f260a74354946f140e20e43d78a0090a706548a6483980320174418c1d700551ebe0238049086e42347c2819503424534195922c8dd711d43ca46a9a8de266a14ec6eb13362454495829d2b72263a14ec2f912821aa430f86c12a420af4140829d10f51bae3c9932710f61fbc9d586c10dc2016c026804900ba51bc49786a90a4e11d43d784b50dbe255c16789f906320af448f82810dd60acc2c091ef0a5647c23d7c6a9096e1bac15e89568f27264c3c989a48f2b1b6425a47938036017cbfa87950f261ebc1b486210f925f92412c1072de51f2602c801525791ebe02c80152da11e4e00d80470092017c4bc83650f5e2764280879306b6274498d89d7086a3e0c0ca908a8f5f006c02f836512f2016c02c805d0f5d1e56bfa805b00b2006c02e805f0f2a57ac4bc83650f5f51bc9cb835b0a061e4a3cac05b00b20134023804913b214140dd8f392f2a41523c9c04d008e48fc7bd8409247517ae2f5844b077e19042ad855907525ac41aa842f2b4221623c1c42d084e18223acc4ab298d1bbe0a1811f024a12ccad146e98dd23b541cc8ecc8dd30e5c1d18ece8d874a8c21696fe802318740ea90f70ab24f44afd801104964b54b01457b8b864b922bcc005254d124e20c80b5016211a423180870c865c22246c00527310d7e1a3839506bd0f3e01680bb0e7d0e1638f926a84db160c412840c8463001434a86ff2df6087ca5041ef9c665452059c005302a56d204bc6c5097e2202033c3bd0c5a1032032c23f047a4692031cf5f1ea608ec7ba4061a00205d475d4057887610d4617403b8d6e168c2d286ff0dae299201cc4930cf6123201bc00500ea4e2410e8700806b1924bc6820d2f0100ae30c85c92e45004e00280492769004630e863d08aa003e2e0866c801b5534bc7833e800b1e0c3ac809704da001401b80390f26003c9c0802b0022004c006890511d623ec307803512021b0c81686e92319004601c803b0af65d142bc400d8056004403280050eb2003c9c081ef00ae0032015c759001e4e0401580110076019403385db0bbe5d442fa97d480af48dc12091b880271d6400793810f261e0c0158231002600d44f985a513d100d60078759079e00ac01a401392fe16944bd400d801e00340308005079e02cc7bb801100ca00143ac800f270207bc0068061079e02cc04b803700723d547a28ef904760a6c14c8f611eda0ccc7b2400f8eb209b418f8013001e28144b789b6801f003c03280630eb2004c1678795063e00340308005079e02cc04b805712be4b9c4b640578f26183c0078795070a025a007c06500c61d6400982cf012e1e54140800f023e0c7c1838793001a018400283cf016609b4482890115c2239c30782bd05fa52147b3819b20e5004e04b879505021d64031800f023e0c7c1838793001a018400283cf016600ac136806700ae11a4009890511da23d447386af0c1e10dc17e908d290a066c7c24013802614843ac43878d5e1bba009c067079e1d643ca8063001e047c18f83070f260014008801307125cd41c340578f2a1d64031800f023e0c7c1838793079e)))) (q (q (ReplayFast.packedGroup 6 0x46428b8ab10da61ec450f84bf09421fec3f185d90e264efa3d8c99d0f622af24cfd54b21011ec652681e90da218d42908523154a2a2408c92f506ea4c8c41586870f62220a4cec239149a4e0418f8a63044a0a1c4cf85230a4226745448aa503c2029c08c97af075e0e240108025016e049c78a499f949a298c14382250c8a1b6c2d081e1133b293418a85230a422a24552863b014e5d3a4ccc06b03d92656a3c8abc93274acc56047158a6e1c5438c498d8b06148456245838b0613e49b3880b24da1b9ea908a4c8b0710dc28f8a88892f1b1497b87ef2a32160c24b86e68d4f1a9cbed496195a2578c540492b9f7e05ec726485f90be07b2468c9610675217e10882130e011b1e39287270d224c7a275c3032615039618180e530ba24ac4c694b7055a1c9439386b70bf65a9c5508a8115a22b145698503020e0d6c2d890292b9e4052072d4b715420394a5b94231589039628694b715020d6c4c681070abe142c27994b706062aec07295f115a656e401c87f10fa24ee43ed880f10ae1b1c2d18a9111a210c429c40e5a96e142c55d898d020e1434072830315a210ec42f86b709d61a5c1459285095207747fb90131fa2002414a8e4f1fd605ec7e080df2ba513aea5b83030a162aec4c680e50d6e1c8c2fd82f514ae13ac34f86bf0db22abc08c8cc6931b52dc51f485f95422b14568885f15a5262e18182ac930b5e5c43e498380e252ba4bfc61108762e5a4bdd26d26e125e6be389f4869f0ed41a7836892eb00b4062934a8faf03443eb496f82620e6424d8bb892db155c35c869e89bb046426e496b845e0c7413249658dae16f435c8700883f0eac20f970c92c709d42bc89618d6e501c38184e10679257eaf8861b0dae16fc9e88333280d123e3f5879d0d6a041c3d595c9091d2576181930c91a3190430d866c915b186c339446b877211aa299c533285a195a44dccdd2a9a39521e0c3c106a5225604e8c83013d223e3108609046a2e04014481b863e4faa3b8c77111a200c4017888f0d5e2254140976c8ee30be418188ad1136223c35a881b005e00b43b88b9492b746348c1858122bd255636a87029293399476e849b1da5251e03f815e903700c4017881a8acf184c2b388be92871ac4add493790b64c4c987493582324cac952493381b209f2497c2b90e0d24b631892a491eb0b3416588f51226153240dc7d10f425f1434382a28acf206c01880330d56159a494c50d30b90016002938a924b00149d04921800a5f4248fc0052d95246e002937a8cef001433b4919800a525a48bc0052fed21ae002886a922b0014bbe4913800a4ac2488c005267d243e002975a921b0014bac4905800a4eb2480c005273923fe00295fe91fb0014aca48fb800a57ba47cc0052be919fe002867e91ef0014a1848f5800a5162478c00526d9023e002808e91db00149d948eb800a416a473c00527452386002931491bb001493348d7800a4e1a469c005262d23360029318919700149884029800a00a203ac00500e923160988df08b6f23142db91d507a6473a2dbc3d70b6d23167508e9f07a23a7245fc6ab25d922e60f994bf04261c1a459c54f0d660a0442548af8d321a5434789ea915300141db9378913b503c0d0819920b1225e098849b081237ca43bc30b10ed222e30095da91131ab44e74373808a0dca441c3152a150e1e141838690b301146f0485390e62faa406c6ab1019079627c81e480cf10d40334851828206ea427c1412d010d462ff83508b0b1a8c2c245ed861217b23d5c6b50f550dde1ca83768fcf09443f347138c321c4a1b7c6db06dd0f6e35883da90731ac46264831811a4b3a23ec61d08f9203638593588f9317eca3647bd892a55e23d5c28329011e4e35a87bc800304c4000467d80665a4233cc4f71019138600283bb043a4e8a1b9c0cb176d0dc60b7817b0302437c89c9657201d0c8e10a833a85b30034763429d956e079e4398a9483cb1ad4aa94117800a60549af403d808e013414e8743007a07941e3842f2e3e190432381e713ae23fc4e28ac70636213c43d88790fa24eac3f7927b0e820c8c500811705f20b64181896a85b3055c16c4117822e24ac4d789ff30aa279a191c31b09fe0c8c33e950b14a10c8ea15898507f60d54a9a89ae83cf0a7401e81e5009a011c1e3842f0c8e5c7c1b881e711ee274c42888790e820c8c4ec87810a0a2692191c9bb10a221f49b986cb06e62744495891b05f20c8c181896486e75cfc4a541e783ce00f40f2837326c621fc3a284e112ee1eac4ba4373807a0a74026804703ca0f1c217864713860dcc9b84371853a00f40268047078e10bc323867906e2274c9a2837390fe1d140f384e113010dc633e829d007a07940268047078e5c7c1b889bb11ee214418d887b2756542c4a543718cf200f40f2934510fe1d141b881e709c225da1b8c679009a011c14e803d268a21fc3a283c7085e189c3a1805b00b2079c0dd837106e6138621d84fd11050dce33e86790d42262c39482f92c560c0c4ae4371809a01240d984ff228a415424d853483cf0a740268047078e1d0c3e4840083cb147c14e41178d6e1ca208ad0931f1606548ab40a5a126066c7c540a383223c4201ec29d0a3e277401e8a0d09fe277414e87930c9e06cc323805b00b2012c0dd895b221d00f60268047053a1e4c2ff8743007a) (ReplayFast.packedGroup 6 0x157cbf88c65053e1b844af84f30ee2001c9df866f280e4ad413c833706521b640ef809301fe22f48be915d22d245e474883a10416010c06192650556531c82e40ffa23e43f414c8fbe8127024c00395f10c82186c3378329066e230cc188c65102a0a7c518855f06b65fc475e900302ea44ba003c61b089a12dc40a85b9053e350427995f105f2168c2ea86f111fe10c4228854701fe185400382850d62215c1ad89fb102e207c3438102850b06cc54a41cf8d660a0c30a885706b6205c40f8103a53217c416a40ff918620542a785b90e1e3504279895f0d6e024c14186b3114e29e403a84d314e229cc23786cf012b1d4c2474093918628b2003c00711fe11442ea861b089a57c4632829f01260cac0a789011fd224847cb804b11320aac7ec4093800e31947e640079a8223fc33586f1102a157cae885a30c3657c44618641306231942dc829f0dc2257c279877105f21adc2c1832b000e1df414286b3050618541e3860904460b543e087bf25324ee43d0872f10ae158c14c81cf03a222c41ab835901fe024c04a810320991df62d184b71462215c4fd88170d0e4a640b482d6800f39fc73d813504060a6416487b30ebe1df44878109000e569a487c55f06b660dc74245838c2a114433586f10b4619041a0814f1242011cc438899111a232444982870b1253c414c858291ff186caf888c30c8260c4632829f0ce60cdc19492fc919700840138236918714346a048c1804a009c147487580e601bc26d481583c6172440a802a8cf7350428586b7284e57c436a93eb0c7e1484291832706521c0c9c788ac8b7316e42e481e32be20c0c4af8a65118216e42d1867b053e1adca138a5910ae21d440b48c18cf657c41818a6d0a2e57ac290852314c2296452f941f14b516e630d93bf2be20c0c4af8a65102a16e452081e9142522f645e856123c922f6806829923d1218e33a866f0c8216d240ac61b0d6e1cc49468d410a163f6c0ef807300d601bc16588ff09b61b64a0345b98c361adc33d8731251a509c9df829f0dc257c44af8d4109e61dc418186510f3e5e3c199833706524ad48ca915d2212469c74c91a10416030c09c85610742259c2dc479f8e621adca138d410a16186c9df829f0dc257c44af84f30ee2194433a866f0c821e7c231806b00d202e406a80df03e604443d88327280e5b1c38347b1a2ba44248d391a11fb23d2c1028561074204cc01f85b88f3f01c403983b7022207cc3838327234646842438fd88e631adca138d410a16186caf8873125fe5fc41b6870707620ccc33a47318e620ccc95f8707004e5eaa398c6750cde0ec4320836508c6009c03581d68e272f041408b668dcf2f3c1408b748d4f0a04520467babe20c0c52e4583902a1cba26ec31b15fd11c618d8ad8853f0a7c18995f10606290418c829f860e4facaf8830314da0c1c9f5830b14ad091652b8309144d089e188830d1421078e26e8ac3053e0914531847105c60bb40f18ab11186056c0ae88cb146e0c041138a770786144c2848aa50d4e21e43a0840b157e243cae1970b290618f4bb892771512287c7b48abc844f13745618a37053e0c1c3168ac5044e5a9226eca37053e0914531847105c60bb40f18ab112ba293454b8a770a165a9c28981070a062a9499981191f3511c60f18ab1048a298c46184711586142c18188d288e32a5c0f18ab1048a298c14f83070c5a2b1446186ad08e20be446984f30a12144c53b8aa50c2e1b2ca844471952e0a7c183862d158a1414a5c822790ce49b499a8a890a3e2a94365873083c72a5c11381e31585089e27c824514c60a7c3168ac5063a287c526863903661b34952928310f62b043fc822709ba2afc4c68aa4848b2a5c3168ac5149a1b3414f8307048a2ac42388abf2a2a21ec3fc84dd0b062a92238c62d158a19ec526822708e22b0a353c62d0dce2b12238c62d158a091493f8ab0848b18b45628a3708e22b0c49882fd048a2932238c62d158a11c435b867a88e3575455f847110f249ec14f83072e7a28da33dcac101322932238c29f060e18b4a8a8ac486e30c0c46842d9ae763fd2151c31324e90a7e526862d158a11c45318a97053e2b0c35682ff04890a7e15186b7149a18b4562847114c60c3414f82f906e2506c16c429f88e2298c3168ac5149a0a8c1138abf2bfa2a5c1868e07117a230414f4471854611c456186b706061c8c94885fb09e619ec1794471952e11c455881e3946e293427b862d158a078ca90467b949a18b4562831908e713a491a4471952e29343168ac511860c64a90887911f6144c3a08aa51246046453b908126665102151ca9705462b04526862d158a1b34a90887b0fde557435342a3949a18b45628ac1152e1e7c2898aa4853f28dc35a8107001508a60dc81b70452248426a854b0ced08a60dc81b711fe248422e9600844f18b456286cd117a23044af95f1157a28dc17c83030aa218c4531830d152e041c35a930300170a04366870d10f621e43d0884d24f60a7c151847108e64bc415d82270452002a316c62d0dba1ec49568a1e8c5b1ec450f8aa50a2e148c5588a890e262afc3168993158212fc95686db157a0dd4a3585ad0cf6218a4c9c7b12566287a389c7b1143e26545528a4d0a462a2428b8ab10da61c4c2d1885b10521ff426e8a968e272a943d88a1f1326148c5448375149a)) (q (ReplayFast.packedGroup 6 0x3b842b081e28a6f1adc37f86d714ca4aa4530853703c6299c2d2817b24350f6e21f867b06720c1c35b941b001a16e421f830706e209d435b8723043619ec2bc8339059a09cc1358323283617d4ba885f725521c9400385830de20f6c37a97f1123e16643a184e914ca09448d5895b1a561aa42b08c4b184a10ec62a46a9a2b243d40c7909487b7001c35b87230bea0c1cba8843f04d619ec1b88275043615e437892a90dfe29b435f86d714ca078c3188307087e09ac35b87230bea5d4430580070e5a21f435485a507b51bc635b87230c16168c2e28a6d14ca18c4364872d10fa1aa6419865914cd19ee21f830706e209cc35b872304364aa4003833d11a21b5c33d8707266e4fea33dd33711cd0dc635b83070e4617d4ba885fb048a0bbc34b867b00ba0b2c1b8467b800e10fc13e80dd000e1adca0d87230bea0c1cba8800d087e167c12280e5039e1aa418b8a230cf62872354ca4b14a219ee21d85b99db2484c0bd914c848b0914536458780da161a2cfd60b2b1a161e039827c8a6f1adc39284f32552506c29b8811101620cc936936318ba30ac62c803b12fd10fe35b872509d20c1c35b87230bf60bcc21f458380ae309c627405780ae308c21b8c1c887f10fc18386b70e4617d4ba88a6d0632290221fc6b70e4a142c21f4547a17e43b4226c65521e910fe183833b067e1adc391843f106e0344ae9443f860e1adc39185f52ea2089a191c3072552077c165832287db300c1868d0e87bb291c550830d187a18ac18686cd1876307c9a2843b13090f6e52883190616039462e435998120c2c629421b8bf617d410d435786320c6c56b424594260c5c5204227844e09121a4c033006200b474942d585aa314c604830916850b5616a8b03062e2f2216ac311061a2bba159c6b72836073a14fc315061e0c6c5e741e1961a0c6457341cf81fe2964521831901c903fe521830d061203fa049c09310f22ddc0e782811485073e049887d26e621ec0038a7514f6296407283030e1a4aa452181e30d9a1acc4d881cf0d2e1b5ca278a792e7e28520e7c46d01ca290c36686b706061c8c30585f70bea4aa40038a7b03c618ac43d93ab10fa20cc9b993b90d3e0a7c15c82b5039e0784159859b14f21694b9f9237063a2852159c1e3114229ec45285a32ae6158c32c8657069207ec066843f056611fc0989470856748cc175832f21e2063c8a9429f8d6e0c0c391860b0e4a13cc0038a7b01ca18ac43f874510fa20cc3819407096e168c32c826b06860a160d6853483a31b5c35b861f0b7a167a0e7c6cd0565070e0e1857c82071b5c2de8bbe8127001c53a8a7b01262964a8a80e481270a0c17d809281ff2a049598a148127001c53d809314de03fca8a8a8081ff4acc50a83dd0f861de40ab81b32555024e04985231501024e9b8851f14e5001e35b895f2be20a7c4618007012603fc53c8a81264a024c461829f0b722df451640ff8daa4fac19387028127024c1f685b9053e57c417c861b12be224c51c8a29146a1b4407f82b9064e0ccc14285ed27d628bc5078a3f077a10cc321947f310e028439a40ff8126001c514895f14721b4440a829f0d6e1c1c38185a30daa28fc318930310fa4ee442b8a308127001c40a854f0b721c3c14f8d4109e657c417c861b0d6e0a0c359810303a2024c19387070e06168c35f8857039e205c21892990ea6618c421846f1435024e40a810306b60ea4af882f9053e16e400382830c3603fc32083c70c12088c16a9299012503fe40a810306b60a7c00388c30abe03fc38395cf244903fe40a810306b657c417c829f0b72001c1f688c30abe3504279833506ae168cae780ff039e44bc90f853111750d5e40a855f0596077caf88333066a3504003829f09e61dc4328879f0e62010c911912f243e471c8bc8205074e04ecb2240ff902a157c16581df2be20ccc19a82cd02060d6c17c829f0b72001c461895f1a8213cc3b886510b46573c49081cf01fe44bc90f91c722f202e41d1813b040209c20e8c81502060d6c1d48d412be2230c17c829f0b72001c2af895f09e61dc430d86510d6e1b6435495b50dfe1c0c942882d0b460cd41938333050a44bc90f9179039e03fc8e3813b03a25922142c44d06661d242bc4103853e16e44af8a990cf62a845be93248127205c3ce88570f56168c49740078206024c2d1861b1a82205446180070a9e16e42798a2d145e1854518885707b6205c41a8a0e82070d5c14287c12772040c43c80930b46205400388c325660d6442b8a83154253e4523435994de2a04a7c8a4286af0a143e081031046257c2dc88151186001c04985a306ae29e450a858914850d5e9dc870f0c2a215c5418a1915320ef411297b2850b0a7cb9e85b882070a7c5bb85b881ff011402188ab118e229431985871046206442b88b08127230c04988150abe09e40ef95f12f1e0ca419b829f2fe2319407f917e8127257caf8861b1a820a7c40a88c30126501c36c86750a8e4a7c43140938abe5fc463286e109e61dc432882cb2ad60cd4193833303be4efc33a94bf0012151c43180b901aa1ec404980ff820603fc89b8561225d040e8068561200503fe07f856102ea3af207fc1751d89024e021917d21fa3f3c8b091791e820e841048133047a510a003c61b2be21904003956b2719001e30d95f111861904c188d41102a) (q (ReplayFast.packedGroup 6 0x8dc147c01d051d0f7601a95eb16f10f6e0ef95d10596501a109c04b042601d216cd62d0e05070e08386b50d6e501c37f82b9096e5ef201ac2d9006a041c0e186d90d6e0b6ea1381e30d6e4a1410d835b075219ea16cc1c303c600d436c800d06060be435b850f2782133c94285a30e060ae4193962d0a360b645208a590502215c40e879285b3041c2a786b50e1e0a0c3d587a30f3a4ee442b8a81148603fc3669009200611fc3a941c38db2003418186b70aae187c2ba942703850a4e186951e8437073c04941c3ab6a0396460978706ca070a01ac6d9001a0c0c35b8a2b0e1e00d451a850f2782133c5168a290b461c0c14383272c5a146c51f830d0d9a50ec0f192850a9e1ac41ad88572006487cbd08816806b00341818a2b05f203940f18035147e4acc2928a0f145e06cca7d4035801a0c0c515800714760be43158035141e08943e28a28806b001c0068a3b0c561b642ab830314560be435b803514721b24ada827f2c55039600386b701ca0566a138a2c81cb157c36c83cd250a28ec21d835b079a14a4920851f08c1003600386b70e4a1c8ca0d92a90bee142c0f183db001a28d45188a3b06b610ec07286d9250a12a480c9241241600240c08eca81cb1adc392850b07b64aa40f1800d14620d6c3588007147628d410d84f3146612e42379535145227ec3f586d30b46169493687f514724c140ac8a3e801b159435b87250a160f6c10d87230c1613cc0038293153610ec0068521154203942d18c63107a49b498286cd148d039636c86ff096e0f72006c2930d06159435b87250a160f6c0038a9b08764aa40f186b30a9e086c2798a93148e003416c80e515422974959852314320a2454142d98da61c3498283dd10f612dc9d5884d0e0e1264a87400d8d6e1c9414986830aca142c003821b0e4617dc954941b2ba2291c54981b302320b6cc34800d133e0b6216dca930232168c54d85c714320b6cad7832f17322a6436b87028b8f4acc18e8aa114ba18ac0ab877a85b72a4c08c85a3143256bc54c86d70b8e12a416d87032bd2410c824829b1f210b6e37e929f05b51a0e1408a468527159495481e30d661adc392850b07b6086c39185f709e6506c003835b020e1cbc39a86f10d0e1a0c14084910fe21fac9dc926d14fe0a4c35486d514ae4c1452847358d6e1c9428583db2552078c386870f01ca1cd2378c72f020e1adc392850b07b64aa40f1835b0d66086c39185f709e6506c00387430de2153c35f86d70b3e2a9c554968f12851d0e39781070d6e1c9428583db2552078c1ad85650d66153c39185f709e6506c072873505f61aa435f86d50b3e2aba39aca5f14da507c398c52314b51cbe08386b70e4a142c1ed92a903c60d6c39185f728361b64378d2850cf712a480c4565a552078c359854f0d6e1c9428583db04361c8c2fd85f709e6506c0038a95156a0d6c08386f114c20394b53870d14960a04366867b250a400c7fb859f154656d4175851f0aca3ea42308a872a9a05bc21a8e528de32a5408381e30d66153c387828305f619ec354d28509523fda33dc6bf0db2167c55145b9a4165fec909459f88de1e1465e4565a50a12a47fb8fa902ca3f0229bc43b07b910fe254962d02221b5ca1c43ed83be5744165870687bb119ca8a43db84361adca0d8385812628b21bcc6b10d6a2eba16cc2d91d06449c0c08fbe85b30b640bb892a86b32cfc21a8b1a86471ac42b242d186260d62159ca47061a297210dc6b70e4a142c21f8323060e1adca0d87230bea5d44954800704360acc16894db03c60de41ed80ff07ba0e148c343dd8d6e0c1ca0d800d0e4617d4ba892a9000e03fc1c292412fe21c1c19c914d02f63b621edc00724b603fc1c2c96108760c345254379887e1adc39185f5060e5d44159821b05a2001c191941b001a4aa44c1958d076e0ec4383833906f245640bd8ee086f3078c16983791d9605ec89f43798ac24624857810b1faa121c29b42d1856610fc19183070d6e506c006800722ee3aec90d8031040a0b44ac684610b3e0edc1d583b10726101c11c8707242e483c9058339008a44b4061813b2af601543ae87d901520de47b78251233d0b46159921b060e1adca0d800d1d760c8c8bb821b087e1c8c2fa97512552001c909838524165fc437f82d10dae2ad41f685a503c50e161e98561192a0c345ea42d18d6e1c8c392870706720e12159c21b087e1adc39185f5060e5d449548007043a0acc2ed86d72f8e258c11342b3860e0acc379933706790ace1da83b904361adc39185f70e4a0acc168869d1bea0b4c18386b72836003473c90e321da0f4c07f42d187760ee41da843f00be0c1c468833905661adc39185f700e20444003821b04d6506c00685f52ea2182c34f83db003e008c16842b3860e1adca0d800d24263aec90583d305650b4635b87230bea0c1cba8843f04d6086ca0d82d10c16001c169815f07b914de550830d148d0f768718fb321e2121c1ee43db876a0eec168828f01ee0f74680806105a60dc60bd8e78843710fc18386b70e4617ec2fc837104360f6cb0b82ef0d2e1a7414689630b720ebc1da83530a6d16e6b0b86ff21c214deb07802887b710fc183837104ea09cc35b872304360c8ca0d800d0bea5d44003867b059a0ce42bc83db086211ac45483b10a6e45dc74a817b220514de95485371d96) (ReplayFast.packedGroup 6 0x28a4143850b28de078c2a786b110721d5425b93b9218e1c1a0acc093006a070c51f81590a0628d421d8a330972119c9b841e589724f949b841598d6e05620e1ca31012600d40068303154218ac52e8a9305665cf493e972e8207319421f40958a0627ea049c093000e2942049c00d0606001c53380071476001c01a8aa9000e2b443698007001a0be401d830329922a6c23786b5061a600c43c8093125a2b1a049c6d30d6a11bc38786b70dae2594a0385a303c6153c3a99427102e215c53d403b806a003417c800705720c9c049871f007602540e181e50526040c51d4293800e025454d41038f561e7455486b5050e11bc369810283cb2fbc5fd8b5f0f561e943f981e50a1630120e1d2b327022944a7981c319b62d245d887ab2c96249a0e1c2870e1e15442f68b2b16662b7c3d5846f0d6a530204ac03b0e1e0034049871f09e658b419382b9006a0be435b81c307ba1ad4141829325661b549c080951492293c3d5846f2f810256376846f0da60254510972b091d025614186b50e1e154404a42938526295c52487ab12f61e72149c44d05262aba226c2830d6a11bc36981030f3a1eaa081c70f25321d4c2a785ef0aa2078c978810315950f760e1803b012613cc0068327057200d418182f90d6e28a451983dd147e0c342859427146a0e1425c853687bb4acc9c086b286f311bc36994f4851f0dd442587f725d1070e01d800d064e0ae417c81c3148e2a849599381143217b454c41c3806a070c364862b0076003418182f914621a9cb1541c380760c4c0e141d19f4e427c0ba8e6e83870b2c006803501261c7c08181df0dae00ec1938303000e1adc285942708e613d2081c6b7020500ee006830300762972081c5bd0206522c946864725b900ee04984f3001a58b419382b9006a0c0c17c803b25661b54ba89381297e189c3258a2b14be041c35a8a6508de1b3c0e18a410d4e296c0f483751ace5a4a0e1c46f15ce2bf4140879303861e8c2d197b88077003404984f3006a0c0c003828f00762dd45b68b7112f6202c2858b6f08764a3a01dc28f079a00ec15c8035001a0c0c17c80070d6a0f74386837918aa2f2c62194c903a21b342378793292a29921eec093057200d4006830305f2312437387930f4a1fcc0f2850b18a50de615c8035001a0c0c17c8379178e0a043c9879d24da4cc21bcc00d2c5a0ae418182f90d4e0de2147c00d060600d414782b905f20f7462486e718561e4cb7e87a518a61fcc0f243dd806a003418186b707ba509c61043dd801a58b415c830305f21adc1bc94270e250de6365846f0e1a041c35a87930f3a35ec3a9428f8d6e509c5b3403b800e00341818035012600ec35b942714b100ee2798a6d14be299c5208a2b0e1a11bc36582810d62153c41c8753096e205c01d885681270a3c00686b70e42188c181879f07ba0a3ca3786b70e42188c0499683001a0c9c2fa975106060de4536856105650de61ee946f0d6e1c8431180932d061a54236800d064e17d4ba8962d006a1134550943d06f21cbc3878baf19ea303c083848f0da635d43a9444d87ba0a3ca3786b70e42188c0499683089a1586a1e81e2889b003418182b287bb0a3c00683270d6e1c842fa975106060f74281877c87bb003435b87210c460c0c52c86b70e42188c07f828f85960034a3781df2c5a1adc390862301265a0c19383351f6e5d840048ceb039e078c1ee850309fa1e1437e8561051e5d4a1eec007001a0c0ca3786b70e42188c01a832706660cd4b1682cb03be17d4049846d0d2a5a0c7db8ceb2a0a20dcbb081cf03c6027400f885f00120ae41c2854d0dfa166c2b08a590e1e0a3c63a952317b22c5464b94f32f310a3e22681672585073e89a900b02c24372049c00d0d6e1c8418185f701261bd42fc869f048a073cb6d4245803e0a3a113c2270489073e07c84f08127003435b87210c460c0c3ae81cf01260f743cfc0ff14b10f7604986b7001a0c9c39085f52ea258b4181877d0a06609a049c6b7001a0c9c39086232c5a0cd404983dd1f6e1e16004854d15290f76281922081271adc3908623001a58b419a8327012615340048fb68127024c5bd41cf8eba003419381cf07ba13e491a43dd8a52003419386b70e4217d4ba882cb28de077c3118303000e2a8427a8a5d15360f740f144f581262de20e7c6b70e42188c0e7875d2c5a13d400683270d6e1c842fa975106061df61598aa089eb13d4c13475d801a1adc390862328de0c0cb4a836a8e87044c434818f032a3c9239acf35221608f488b472f85060a1c5b24561a45645ec2b0921c8e470aac00046c98d9a1b243658bf88de314c487646ed954e17b450d46b3941e28e451485ed14551a9e14186a68d5305a40b18fbe8d07034c03a467b9f9a3ecc0c78f9c8b8f43b42bac161204514ce89291f70a6247d2239ca95079a4a1454d81e305660f769dd95c5107a49b4afe8a46806b00d4006830314ba14cc1ee803508e6144c54a447382ae13f42908aa1062611cc86f453387ba00d436c800d06061adc18383270e06133c2998a5d14622a54550973d256614943e08a190dda2a0a299c6d90d6e00341938703099e12dca0385a307ba00d40038a9b152a1844315843b09fa14ca1eec51307ba57ac01a800d0606024c60f83130a4231ea2b2c0d101a60d0224cc3bf08ff191c21741c98392)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x321a458d6d1013522ae45a88ab1162390c0c38fc8916b22d40bd817702fe395a45ad79b02f205f472548b1830a2e2c74648ab9d022e2c7de47c58b6216b4647479f8f3e1f12453c3ad071d22960ba81791c79022604480b69103060c73e46a58c1a1a94aef8880810f007c04396249143301c21b8be8913b2f3460c8b6130862bd2246c48d156d213644e884d1ff20a648ba485f90be3f1244ec84d052e0a547e948918c1e2622431cd1f1a4e345a42fd121053243fa426d16d1fda0a6c8ef47ad8f5a213242bc197032a3dc2389c0450e251f163e28f91025e3eea0e9c651170e10dc0e947ad81921eb2426c7ad019a0314744484b805e00c40168e44908b0aa414c8a28908716942d88c10905b3cec416905690730eb4a0b4835877e10ba416c1a1226d11367c88fbf03423b9a21fc44d087d207e10381fb220d207688d865522a92056020881490333c7c0ca9038902f3c3444890788f3b03243ce464d8c9a08b221fc969087e3c5c0d0902e879f0f3c7e2474d8e9a1e723cfc1330f3d1d6e100820721f51d36066874c879f3ee432a8fca81530f3c3ad80a8902b010c01f8f0090233d8c85f819b20d5202e88e8f63032a41aa3fad11d031e41aa3e0c89d1ef244e40ca90808ea71f043a947f3818e02ec7c247f1812a253a3f6d03d032e436a35fc6bf156d1fae956873b0bea1b0a3ecce711d7e067c71d47c5826a04cc09590468d07011c34147c18f8206440c78ee28f833e440cd8ee6889b10fc2268199032e3bf23d9c30b15f11ec615582c48f5b1eb406180cb1d3d1eb673e80c7222d1e4e3c98f2b017639f23d5c7ab0f621eb23d1c7a31e691ec606380c11c691eb674480bb1e691eae06180cb017a38ea3d2d0ab1e7a066c82c47a3912244c23d0cf85032a42323cfc139025a3e523ced5552a923d7235fc5ad30911a9e35f86a71dc51e4e06180bd1c6d1b2636493028f0b4fbc35595568efb3f147d581911de51d760978f9c8eaf43b48a6818f211918962b586248ea73b947cf81951f1d0d663288b0f06b22c423a6c0bf1e690fae1f5961a8e5f065481d4713807e3c2a386c0bf018a38d237ac0e702351bb602088c48dcf42540ca8f8c8d7f06540cc8f968d6b065c78946b3832a066483f46b187261d32353c1971de118b611d823f1dd1187e25881268bdf187465645bd8d724a322cfc03328e1166e2fb860307fd15c6021803f1e5115862b091bd040245ba2b0c203040e458a29bd19703f646fa27ac2032d7d083e10781ec85875a7c16144918d9624d2247c46702f62112246cacd087610dc63344738dbe12d2236cf2f213a066c824446b82d605bc7214467a79a254a226d037213e065478e443f887e067c0c9819d1dfd10fe4b48191031e3c1a12cc25929490f7671b8eeb02d23c621edc3db07a63b7c1e88eca87a70f4c1ea924487b7490476c83d724b10e1671f84091da50b6e77d8409203d0ae6101820722c90ace3ab8ea2826f07a41ba8136852721045d5421ba2ae061c74741d9a2ae05b47e641c9829a037c24641c3a53249b4143830d2bb104de053863b26ba5d3c3d685f11c490016023800481ff07040eb4095826e04ec09e8fba8127180c2fe842e807715c40ec4035829e136a006c70b2b6d002e52882bd1599001e35b800d060600ec00586d528c6001c2ab861f28de509c0729492800f1adc003800d060600d400592b30daa00ec381940728c6024c0e18307012a3194a138517250a4a7c26d809f137a191407f8385104e18b20e1d7a70a2e148c1c484db1efa26f407c8645289658520acc54f08de533a081cf192132065481840958206002c01d86d528c6501c35b8703256600d40068303000e025407f41038016145c35b8093060e002c36a946f0e420f6c311803b0e063194a038035000e4a7c27a846b152a13f454d843b204246148f98299146103fe36a86b70e3e14ec26d8f7d09ca139c34f81c90c1102560058739012700ec00586d528c61adc38192b3006a001cba885f51a3a14ec94f84db00de053ca6c400b801a0c0c0058a6d2bd6070c005800d0606024c2818a588127001c00683030386056400595eb0126296408380fe8127002c00683030126070c0ac86b5020e02541498a60812b0034181800b006a297a005c6b70016143c0ac81c3020e00d40068303000e0254539850301ff1adc287850b2d2a1c84a37836b0bee078c081976a812b002c04a943b03c5025604a86cb038611bc005815905061c3c08386b5136221ec10d86b70a1e145453780ff15b9086e2a7850306b6167a04ac6b70016143c0ac82830e1e070c08386b5012600ec01a8aaf150211bc30885032876078c2a7835b0b3e124435f87f1280e4ee49d2400b806a002c55781c308de002c0ac82830e1e041c35a803b0d6e2aec27c84b92aa21faca13821b05661afc36794071596168c4b2809503c50ace3a997570aa2078c4b28aca80170564141870f0386041c35a8093007618ac005846f0d960a4c15c884d10f60aca15cc54f0aa2078c4b28ab285674a94525429389f24dc43f6955080170034149946f09e600ec4b287710abe05640e181070d6a024c01a82f9116a2a9c2a88a49001657f2149c0930c5605640e18107001a0be435b82db05061afcb1541598d6e05642878a2d006a28cc0068303145600ec0e18a3f0d9611bc28181590e1a) (ReplayFast.packedGroup 6 0x29bc37b8a3a905b20b453786fd0682001c269928103760344544d235212606847c54a6f94de2474003928093c712ac4d5482d86561b6423a8c6513c61bdcad58a89105a2752544c9692b4227524f1c32b14de278a3f8c1790d4d04ce09987f08f0b184c3c244f5826a13d22b6c6670ad92a0e0a08bbc94ff03b4a284a7b82565672501c0d71405056607b81588deb04ac37a4567828e330210bc21703ad06362b3818c86df18ec1b7426d8c6609b248bc6df122d29e665d8435191929be28f8a6e94ef3e2c8ab819121e529d6171834094df13443289587143e298a536d11120ca06547ab49d7aede0b8cbf489d694c731944ea41bd9eb606f478181971e5529360b381631a8d20b634f80f902b11ad641686b30d6928ee2698d2a8fab451c3ea913e946f188c3044a318d7217443804a21a03a439c0b48ed0943f0edc50dc0df08d1214e55b88532ee5281606a97fc93d739740c18f90917738d40c18ee68eb71d6c87c82032225123e45d848e8f8b1f14502492d9d520f541eb91ec91cf17d42fd8260903b24b4473881c91fb5c6c45543f187e222f6b4592bc910323f46de448f9ca205f480e43cf910227ac32a83cf117a05d40bc8ed6879f22044f58655091e0f3c0c18e88927700bc49d4a199dee38f40b48f24942b007c95e4a0da9460bca505d7f91413455c76f816321e5281e74783d7227d28165d68c929407591cacb4a018776584c2eb49e9ab4227a24f1c96312f605e448e49df93be278c7e649df82f2277a4ffc99512f6060c48e49fd818a031c8eb406180c244b24ddd3d91a7626ec7d949dd93ba46ba3c9c00706090326064879293f705ec0bb8e5a93ef0c141a14869a1e640ac0b48ede80af015cb06886893e75b0489640ff81fe18224f7c6212fc91b9e373915880af145c02b84d893d75fcc93140578a2e015a4f4c9630dce202c32a89d893c705fc80049df830a44b202bc0570ca24a7c29197fc93bb0aac84449d79b0e0d0202bc86900ae4a7c9de405790d213a402b83bb006a2756bf9980e8f43031c06680c11c6d1cae145802880af21a427487a10e560c7c94f80570daa21a449a894713ba1ae407c47a1a53e015cab488688e574a7cbda805717321b54434873b09d2275cbbf83b30af20db6b8d834080af1b5443484e900ae2754bf283fd063e18843954057a566148c434957d253e519427484ed17321b5425b836d13be0c7c4f186a10d72015c19488aa80af258c48e80570f41278e36a8701065a37bc07c89e30d3d277e959852310d255f45cc89de93c70c7ca2649dfa8921f0209bc315026d277603f88b10e575e9c9b4415980fe0b940af405780ae0f6c395852f02b231f24ecc7a12299275e94f956893ab1cec274958293a72f745f48bf1181a507c5ff49d197c6029c57749bda24a416415591108c9b4e0432641d9937a076481581671f6521a628b8868939f07140f649cd82c205dc86949af825604d4839486997321364a6392b3253e148c05a8968894b12949f0406592c6151c032816110d1023e346869b0d32023a3b0c7611aa11c367168dbf02ce369a064c0c90e19257e0ec895f135d26f60ec816102f243ca0ecc1d9215519ee33d89bd27ad27260b4816b1d7527067d881811ced26f633d8161137705d473c479da12a41ac32a908c8e9b1e743a649b985620aac8f5492ba102419415390728e5f24ac4dc81910e5d26e6790818f1e190db61d9836d09b61ae49cd49b79f0a43b40cd908c814b029487949b184a64a8a40ece89030e44a23a1c74310392316462821b225926be90c816521e5230e46288c3225500de06c80369357258c2a3818f0eae1fd432a9094933b264c8559059033a44e24cacea31dc2195476c49939326437c0cb90409327064ca3d497b92f63f924c6c4272ecd25ee81686552045247e0c88f7882b32f4c0ac8c6e923b49648ed865524c5206648e88190322063c78447438e86247c7e249698f4a25a44bd49898ca215642ab980d1bdd261600385108e871d0c40e497f8432523a4bdcf27032a41024b4c191031e3c52081c10312d206440c78f0292d33cac0cd904488d75fcc235492ba0a23cd40cd90a490d33f9432a902c8feb1fd485f481da1d640840b0914a8e8705e40b38faa8b8f171c8a6457592d24472051c81d0e86028c434446b88d6455a032c5470aea258a031c06500c624ac8e449699fca058485f4967a0423b5c0b490ea92c74b0c88e49619ed60594792495f82f205fc0b38fa492b741540d08f3892a744c4828819d21491dfe2fd877e929f5224a734935a91224c2463c265106e1dfa462c8c5118e3adc0b190ce918b05940bf88c491cf05fc0be8eb29103220449a817d02f2391a252c8e7094a058c7234943a1a23ffc0b48eb8914b229477b49359d4205d47f149318bee180c1fd492f8bee180c20148e1846a00a203cc2f111c201e4179492da29648440bd8ed6925709048c8491f82da4292487cb6708762dba389c0410e2523fe02f805b09bd2126036806909bd20763a1903e891f20748a5446b90923ebc0b18e5688cf123c233846b1cce3e7a473c4a51f4123469f18d35309e34bc0b08d32918f05f40b38e6c918b05ec73a48c39d1a05bc854406580ca018a460d637012522f6729817d204122ee0ba81791da1220688d88811f7122d6bd4865c8e571cac659872b086a)) (q (ReplayFast.packedGroup 6 0x124a30bd089212a16048324539833e068481f44c3a0663c6c0ca909a891734543c28d0887430e840cb81951ee90e8683e81991e21063678a823d20c904fe1dd83b70ce9004e1d483a1072a3852002c0070916134400996390c061a3426986d909861c042ea813f103612ac28f8005022e016401e969b2ce900162fe86050d3617dc27482f706520cac33980050ec104fe24586d900261a3426187010baa04fc2fe86050bee134c2688521031a19cc002826328320c941a044c38dfa58ea245c305002617f4af0848b022e147c02c97fd0079122e02881a5060910beb80842e850b0ca421f42738c8220d20c6c3370652235c02480470f81004e00984d309a20cdc194818d04e623dc34180490f8106360098337065212ac28f92a30f8100e627f94e28057185c27d84330e29004e290800709861e4c0098511031a19d49fe847513ae13c2009c7930986063433a93fd0a72130c0c687dd0c4e19d430e93bf00561e4c009803927a21e3426986d909e611d4a0c941d05f20a1435086fb0e2e0d04433830724da4c9498186cd17d90a16a868d2b12d106363c986f70dfa134c36c84752b6a543469582df0682200c06883fe8073001c54f401389861e4c01c867527fa14e426180390fba189c33a845b086218749df818d27a21e343c9802b0db2134c26882f9096e13cc1f3847526365064a0e882510ce49b4142848b06821bec16580132a1a10fa245c307264a4c0c3668c02850b0be4413403985f21e4c0c684c30b922094433926d10da1f4425b86d900561bdc37e861d0a0a0a14356878d078656d4a4182df30360d0440194c506aa00e424581070d020d5c98148258a0a22fc0f142858a0a0be4ab088710e8a56d416f8284831b001c0c68ab88a73275c537418d89a6130c01587930f1a18749e88825277e19d421886d918ca001c25b84752832507446c86fb06820c1c17184ab031a4c9443f87450a7106360c68bb491b31c04a868d2b064e10fa412c7930dee1bf4261878d00561b646328007078656d4a4182df0682200c0688a3d144a20945474285850a0d02413d4152ac10636083875280571b642618c65000e134417c8dcb15aa242c288894d0cea002401597f115422a0451f88d903c606340aa882680571ae430c802b2cee28c24a6caa10b92168c502490b9542130c3c6861d18ca242c33a93bf09a65064a0e8abb147e2a4408381b31dce029c513490b89a6130c3c986fd129a2a4c490880317fa242a549c61d08b6618c513494d8986134cc28823909861e4c3c686fd0dee172430e93d10db2319422d867315264b649b4834f004256a405b82df147e2a4452b8107062a2532549c5ff298a0d0416f95b494f3184c0f14685803e1a1251dd54d1dbd130e02882f914761e4c6328a79156a2a6c261956094f3001c0288d111776338c27c810714f20cac549831918292a4e0d2900a94f3001c67181071a2213e40d981a51f9128ee0288ad0943f0c6c5834a05950234a40f1402b80561ae498d948f293928062e497151241278e62e830f16a1264e6be89e0905b4da4bbf46bfa7ea09322cdc6bf08761f1212ac255254505464f18a79086e31aa059c2a91fe5014628f805106520cdc19980b30aca12aca1993612ace0074b3c899315324f5455240b38956014419483370f81023e185831703c1014641684e9095619440a880511bde281428f8a1f0ec10146328815129121a342fb8559140258a4349869b000e0144059830480a31944416815129121a342fb85591402001c288865102a252241dd8f7d305658a403a80511a7a28ec2cd4051905a0544a4486513056200c25586990d3603ec047859b00a21d82047c3bb2c521a4cac48a05011d278e21d8a78929f491c11d823f1ead054641684e902a11e968078ec702d2437a159c2b31fc91b7e86c8ebf02d2401a0a8c7a502a2053cb948ab3095619ee19583ff87fe19ec0ce819f1e2919ee79381a120810ffe7bc90810336437a0a8c9e30f4a054433d9729028a2b021f0cab710e631ba0a8c7a50cf60eecb9481452d320ffc0a883650a3e008412ec0b112d105463d283bb105a19ec32883ff23c215acb948151068201bc2ef81452d3225a41f086df04b202d412e894e8dbf4c84549878287ff2a5c3d2867b2e5219441dd806f0bbe1b7c8f0882d07fe144438e871f156215f21ffc62107860ffa54bc67b152d2b0e8f7901b053246021bdc347072a0dea549c257139d28ee28f957e8cf71e9437b8a3b0f4a1b6437b867b15262b06ad08968952701fc549467b905a19ec27489688cf71b643d286f718ca19ec0428a929563523cada4a9381f2057c17295b48f4b194455887a515252afe0b485468f4b134c3d2941915631e9455f8ab113292afe4168c6512f605a427485469567134c5de47a589561e944f1c4e910591e9632889e312c628143d249e38ca2278c559818f032a28147934ab38ca241040c88a051e2920b64168c1713d34a04716482d905a27a455983bb2d792af676c818320452ace559882d157a5a649de4abd93d220b4b94814b03b12ace4f4882d2e52052c4ea4ab181ae200a553d2a113a92a9673c8e65033a3b1a54cd00f1f6606747ce4a05884628124f4c82d2d32200c2558a9913d22a6441696991006265448e817d12c52a664168a978ca22a4e28f980a94df11d4945482d905a) (q (ReplayFast.packedGroup 6 0xe5c9264b7f805e00c47da417582ea39540b18fac82eb05d40b08e7296ef07ec858413387460e7489d40958266025464e4b7396e6319c5bf4ad382762dda50fcad32b722a82426c84d05f610ec52c48c7aa02231a0e9ca1f03a532768918135826a04e47e344d387320e7c91c44438746110c9c88b8689a3134c2688074992b449c86581611fe91abe35794a89927433475a81691ff5323617d8a409917599c6d84a1f85f6287a52dc23f1e91287e5308b35086e296a0a8c151143d2c9655b887316492e1e1d184ca83a7074c5c34c879d2e3d620e9c52903a6544245ec0d9117931fe0b48ffc982b3fcc86481691d5d086660a90d281ff574410c862101fd30564e490009143228460a4c7d89fe13e45f84c7b89fe13f45ee4c79a2a6337463a4c7782d240924b8c6cf12e10a4e97b85e7052531b627e84f918d931d692f90271dba13a40b490f098df3a2c0c18fc698d7041c7f04c49a04a453c0ba8eda88f75944087847b25152e4e9b788be96ff0bfc51541e5959a2e4c5bf84f903c92a5e54b830105fe2b62600d54d112a0762556cc4915592dce6338c0116e5319e17d830114d528fe56a8301147d317666e886898b3027404f80092f1e60c4010801f00da01ac33a863d2f0e1772627c46b05c63eda626c6d300f531261808a328803115c30e8400987b397c7584c3bae261c1a324c64904c930be2d197ba8d4b16c43524c2baca25d844ea4c27a25a3aec0b190d2984b4a844dd4c239dbe48640c0902a98433b1c91a8183201d218e4318d1a86fb191c1be85c52f99050e0a195a497d701d446b857a96d31ae437f41eb8c9207ac2d0449786020bfc5b442a5af860a9424b4ba397d62e8a60fc6970e0509b61ba826c926f168c49b4c1188de55c2006c6af0019303e36b86b92b990236046906887ef027c95e8b792b360fdc30e8c0581060fea5fec48f22892e5eb308db096c34004896816121a51c26384911c8d533aec5cb921883a307443548e8302c239324efc9df16c248625fcc3c32ce52fce06c969a92cb34344b28d06932b151c4b1816313292fbe01f80a897db17e42ff866c97d70a046024bd98d2e1c025e7c65524a52f3634786950e012f2e8658ff502d23ac25e3c83726812efe7528fe702d243021dbc3b700692ef604f88bd87f222f255fc97b157e26525ddc5f90bfe0f0cbc94bb783fa081c8c94aa3976e3efa4adc8fb09e1130655184c088d301c4034846892a7256c4a944c198da130464045398a723dd483e819b21b914e629c8f25033a3c425dbcee7033e3e7a5dacd2329d11fb63f690a7226606748294bb197622ed483d819b1ee52ed60ce819f1e1d1bc637890aa975f2ebc87845cda79e078a2e5c5cd0b9601d2394c72922661ca4853819f1e6d0ba6acc82e9046a03ec0144bb19e46436c0d0903c975f485c0b59026975b06640cf90a89757031405f8e388f671eccb264945928a04644d04b9584ee5c62379c6f90de61a7a5c0c5fb0c0219c2551c4bf097231da518d0ab1e7a067c89c495b92b6064c0c7907892b743640cb903a8fdb53743f647298e52436c0c88f728e53064c0cc8f228547114434685f70e524d7c08b895b05462e3c5c58dfc854705541d483550d1a17dc394892f258e2e2c46182a292b72a4c22848c397024822228c4511186001c14e48c392b628c45ca95a1118528c64ad8b95146211ec09380a292b74ccc228895b172a149c2158ba5242a41d4906849b15452e96c268ab892b74ccc5ca811487430e844ad97fe973f1abca934b95972a11445c7928b08f6234c429895f2df60b340864b95972a086cbef4b9782fa44b2168c2d118a60c645e44b95a77a57944ef4b8fada6322c2818cd0971728d49d88ab89703481c24184851fed0a8e6688c3b0546334a5bec489204d0fc607083f096f70aa40004b7782622dda5bcc0db07e12dde09e9046825b04e4096907087e30fc40044af9a4be424c24d925088a32be45bb8451129a2cb4278868f0e492dde4a68af908a22cb4278868f0d2a257ca23807100d2260c234842116ce5ba44614b67adee4af210dc21b02f605fc76f4b6193be455c0bb902a96bf5d343e04b518c465f9259ad4db14cd2be64a6977715891d3e3a78af8965b0f0c1e38460962b0bec61b4b0f89fe13e45974b0d9a6e5452219c0db2ad105460a8843295f353ac52849e3a9c2295241ac83513c52b86311836908050e1e27b83868f67065c0cc8f0e83c31ecc0f04add825e414a563cac7098212e459a4ac7965a12fc5914a918d5a1aac3578b8e88a3253456384511522234a565c22f063a5b8a228c94d08a22b1e225852688a3149c22883c709e211ec087895e88a3149c22895690c8222ac96580eb068619a4c2f4ac5aca222aa559cc2918f2327a131c26306492ac6351952a953f0bf45164a97a7862c2a549ce2d1c4e14b46df4a91aca25d844554a3189e20f1c2934a1f82a2344a4a6c94d2fdd281649086fe9403116c22a807493af01c494a494dafba454c295914c9217174c50048f78bf217fc339442f8c82112c217878c914b229479c48e1aaee19ca46cd00b21ba05a47614433993a10cc66248358626287a413c641115918b63168fd9047a3bc2412c29914591f4660382bd17491c5631097628df703ec11988e105ed1a0e1d483d707a2350a340c5fd0bee3744336449381aa) (ReplayFast.packedGroup 6 0x396005836701d6097499b94bd035a032419d8173060e139c27280e51a1e035c42888032b4207bc6e885df08fe162ca51959b2a9907be40f897b0a8e05ac6a740e582e613cc218958904324ebc5c581ef2985002e1b380eb04ba03241958825060a002cb67954c8017100c99b94bd165a13cc286871f0e3a5eb460a8c75132a177c2f0800b10a6039421d8813098111fe239847f0a4d2cb665d946f0bc2265412b4ae181ae2144ad083fe932b2afc56686e51dc243d40b4902c904b4cdca5e89011436108c33d436784ba5b5c1b3481f959a530cc1c44218842286a1b3c4e901920d9c4d143dfaee60c4c530436784ba52f434280c907be075c27497a7266e0c14a378b5106ce100c6a183db04ae0f84389902b104a462a389c52b1579100eb4c880287bf13a427797a701d6097499b80c92e22268c182946f15c1095e92f8edd0306409a075c25d080603ac12b83df2a9a1874389833a89333bd411e8fdc87bf035c42895a10cf5095e06b933707be3494b6f844b013d03ae201825d266e52f4596861b01d66174944935706764aa4273868b0d1a095c24c88ac84af52f499b941901be275c68e86410836564c2ee85a104ae07142bd40eb965a186c201825d266e0cac40f882711ee1a04c3185272dbe551c38e80eb02822652075d86301d5207e596840304ba4cdca5e89012832207c286970f07fd207eb4a982f28de1a3c40f84f1078e275a596c305080603246874471a50231fa188c3112b7e0c042384ab393ae5062201c25d2dae100a4fbcab31941100e20184e90192268a201c4e92f4e097499b94bd06560c14a37861b06d2100c4a3c673093319d4247c63d0bb9100e27784e908064cdca5e89012e42037c6c396750a3e214c54484fd09f231b426087bd17a111469408a8884bb09744fb84e901922752133cbfd091e3f0c0c18e8684bb27dc27497a704ba147c4a38023002e11449de97772b425d84036806b04ce075c15183050c464d3cb1c83690d764bfcbb480f90b1e1262228c947002e13a428f8641165a4ef4bbb8267115a0c142284b2d89d20ea41aa85ef2ad210cca82806d1bc6024a4fbc0c913ee26ea56ecd671d0d27de12e89f708422b4e06d8b67001127de4fb80c906860c1456981d893ef09744fb844b001127de12e8641115a27da3d7c30512bd0976064825d09d21ebc4ea481fb0122fe23d7c25d2eee097427484ef2f4e0d0c9de83052ec201b4a3787ae84bb03244dd881f0a4e11d412e8b2d08c20fbc278425d903e0d0c2938475019227dc12e8ad38e3e143438e809d013e008400f806d00d65a64bc385e100ca2b3465685c71a4e51123eacd0128ee1f5240fc0c9103e26ea4cac4b32c41207e293881f01b6027c6928a6e903f0d0c293847511ee13c4182861b0a1a1c7462c4713b0c60c9226ecaa1062613721a4cb391ae9097653798348193594466e80c881d70c941ff40c99af203ac950834315a6043c0888c65004a008c00e80ef00e201bc1b281d70192260c081851f078e13c438e871f2f0e5ec44ca8acd155232b4a22953719b5040e08892a1021e0074034825c819304a4034806f00e20d04328861b1a3a604c2ee863d0ce65c3c4eb80c91ae2106c11b823904ae214c08181b30e260d2440f8d7b28852b4e6bc80eb0a22282a096cad3025a2b748914d7b90320e541cf91428403081c10091669af3337423d83431aef14341824d758d7a204a236c1b308d935c62ac83c72a8903ae075856725422b026b7c4950a4d03ae07589468b37086400597ad0b3627026b6c05100ad35ae06e8d30984f3b848ac816321e9119e198832908cd0dc61b88c269ad32afc59a82188017305400587a49acf05a47e14d5f9abe39cc0be90a69abf059c0b88e8a9abb0cfc4af873926ea528c04f959b0d1a2e5ca0d8b729ab3528c3ee970507ed34ee3398d3a99a7035cae9414982920b3a5dfccd3177d20d641a8b350b992eb65d68f38990f10845bc400b801629441858b7094b7296c6434d379a6e495a6aac3a327262e1a6a9c4090885354611387a49a9f484c8e28655243526be0eb98128ebb26bc3ae4d4d8562465a1b8c37123ce42aa1b8c16506e1351e89290c902c63aba1d7c6750ce60ebc31e838a9a8747e47f981831d5d308eb2b89a39846351c0c3c187030a396a0b9cd43134605cc0c28fb29a8f3aec0c190009a87434c800816d243134feb8b89fa9a772e74c198ba8939b27340b590aa93f701844fd8e8f03023f3269cc1651f6534de32a9260934740ac879816b243105d60ba89a29a5f34940ec4d278a6261848784d239fca44740bc91da9a3f05b478b4d1d8cea19bc32084629a37253c8e5919304823d8a68bc4e913a9344636c96fb0969343e5b982189a1348d48db91f923b60a9c11d8a108af715ec0f64d078bf64f1267ac6730cea18f4c3b457b8af607d2679c1631db533ae82081631cc9338e1cc839f2479336e87881631db9334e669816f03023e8a669ce4902d639aa4e0c9c102d605bc72c4cd1a6a24802667c111021e331e03496b8998b05f40bc8e3099833e547eb82b11fd1296e11d8a5a96ef081c5bb41f9a5a244140fc90f8997b08fca214b158c062eea24bc497162a28ba23bc477051a03ea63fceb718fe433a65dcead197605c40b68e48997739ac0c18fa2995b21cc6674c9da13e05b47df4c678746)))) (q (q (ReplayFast.packedGroup 6 0x2c171834998462b12054c4e90151095e5478301145d093606f92c483d740840c08ed681d752f49a1833a815302a461180a90193086c35440a989d2032419b800b05c602a4b76842d2c0a0b9c130820d080e03444018a830fae5c8419a9657060630846a1825705724a0476f909324b249440638b7a815303ac0648335066e52f499b965700160b8c18180a92702177c0f5824d250224745668d4304ae1b94931424da66e148c50d41eba66e1484ac040a981920cd419b94bd266e595c00582e3060630846a1840304ae07ac940813d095a40ac76f91db1f16496401787f3040e08fc1d1934b015232f44028407086e35bc5dc41eb92021142075c4e901920cdca5e933700160b8c18181eb2bee18fc9c086dd2a9608dcac0972125024d1c0f980ea83d7032419a8337297a4cdcb2b800b05c60b94173830305f20d24023972101a21f5c54196052dda021421684270f0608dc33a88030376098430586190afe16440f585a30252002c276815b0a3e244401486a1068a0d4c1aa83df04ae1c4c126848b19e25d2c5fa43df9842350c12b90932056496492880e70552319c24d876e8693002c565865101920cd419b94bd266e595c171830309da4a0420183490c82149c23f843b0cea0f7c2b7846c87bf158442585271842350c12b84ad1512380c8ed9259027a12c406083de88ff13b417186bd08db54342598a888693100c27784ed297a4cdc00582e305ca601430c86bd2a1a11b411b86750692163c6d5847e88db52f499b843b92022a221efcc67197909364a48183203e126c7ce41e583ca3edc0cc81a113d60e820f2c8a5198a22ea0efc6f121e102368d489b92101002e04681df03ca333c0058d6b06e1079604692a100160ccc1948337199e077c1828111021e3194038806f00d2009401181d703ca09f41ef83651306282c6a3982309ce1c7cc0997b1184e1b9455b9635049a10fa1efc50d08f5079600e8069066e0ca413b80af087d077eb28808c83a73ddc3599136811b002c0e9808d01ba214423695a106620ffa0e9c46d011a002c06e8803066e0ce419894bd266e214c0e985232702286c2ef8d0f25524a242cd41d3977e52f499b8d0f25524a242f081df2e221c744d1821909e627043d28c752f5a0f7c3728a1f03a610ec28f884d03ca3202429c00b011a0cdc236833110a65d546874853801609dc046846d06623542236c00b2e3611b2412d219242e14ac909446d89d2002c046833713450236046846d103f2d844e68d391f9911b6046831189d2277a046c00b060a0234b8d94092f1e020c40f408d9a2e26ea005c00b011a334cb16808d00160c449ba95a1013e4af400e945d104a4a245b98d5d08da214a412c3c31049250e0388073059d2186943872088e344e4807816121bd0c46046800b03df4dd49de41c1a75e0c4454b40e5ac5a26ea046c00b2962002cb1689bb00164b2c274808d066a268a046c00b2596345a005c1c108e2159c072800b0a424cdcac0808d0a465aa4aa68021003e020c1c481ef06762096182881f8a1a4a1ca1341efa66e286ca5e832b06420ab4b9a85df03dd11c623884f30016148c0e0933701ca286c2909581297a023440f93810bbe337455f894318e9207e005852303824cdc0728a1b297a0234195881f255233742f08d68903f2dcc66e821888e3002c29181c1266e039450d85212b0252f4046847106764e0418285df19ba207c55f873b255a250c2ff95472dd62ec240fc68b0d2a21843904471801614840e093370a465a541c480e514365604046832b08e251bc66e947d19762afc38e447196e6337423840e583824cdca5e800b0c7e039406b8d59013d039600581c1011a148c07288250676207ca0c8d7713ad2096005808d0382148499b80e50c7e148c19588251a0e22b434092c90a21209699b95812832051c4eb82ad16e6324c555829c81cb148c072833b2022207c34a94192516275a072c32b0e6e61745b98471028e0394a0c88f683830d041a181c11aee002c1a187390a4607044129567011a1484182809f013a1c7c034968b024a1d824a1cacd19f632b2412c08d0016148c1a083211376204e24687afa54225a2246c0b7190602d20e0c08d26be070400585230a420d0439c87371416559c2468bbb00d204944b4448da6be2de427880e509b21a3c3d78743129a509c0f3848c8457357c8778cf3229d07060058343038208ac18241c180160d0c40f83410e6e0c8431f808d0a4614841dc881309ce07041f7962290274d7c5bc8812903f18fc4568304838319944dd9785038201bc08841c19c820ee41c483432e0a18244e7881f0b4207042ee98130609207e1dc834307123904b0a85dd135e0c12409c46b01ca0f0c47b89d7022103969af84f10d1e12a2046c0e5011a595c1b3c4e904bb5b5c4d142378cea5644339408d8016148429180e5266e5bb4b2b94bd09d213bc1959381011a177cb6b9337143656044ff8acd155232b425f8256811b52f4195864d0d0a4e040fa8dab266e560431f808d250203ae0318b25158e48bc7c381a1211d03961a1868509d213bc00580c900fe0d0439c8321060a027411b8c17146d023630d8c1701190326b288d168017097406480eb06ce002c26080e48e3b2b3459a8c930dca250a260d33725125c4420194bd035a4aa42f0954d02e613cc5df899518f1) (ReplayFast.packedGroup 6 0x155c2ac8e01173a2ea4180886282930ea41aa97612eee24c2032c03d0002181434d800b00ca0bdc1938329199e15742ab81dd0bfa17dc9af8d251a750196171971b2dae0ae49de403d801600040548065007a1b1c0a4869128360e020a4cc8505ea180411a94a3117a5aa488a4065807a0c0c005403d8002333c03280a900164cf4acc803d0002568413883f507de0f9440f94bd01ae21440dd8237294626dc17a86910e2a5ec40a443e580020194054800b07ca03645068331103d0f9601e800104e20fe41f783f500ca02a40058d0711c219d417a863d12fe1a442be881f266e52f42ee43df976e14da1c0d54d013e5e3c88a42718a2200f20a4c1a51022151c4bd865502d6486a032c271007a0004005831f00ca159c44a85a907ca0fe4c0b83df126605241a040658152002c138831f00025684228800b000209c418f80a907020f7c01e93811a4a0fcc1a0894328a601940d243f380160004138831f01520e041ef95432b4250242c6801d023e10fa138c0010152568413883f308a3035c42883fe87e709c40008ccf01520004ad08471077f28c40cc81931e4d09c6005800104e20cac170832907e6333c01e800107de02a400581a500ca02a400095a112d200f41fc83ef07ea0f3414e83bf0a4e04946b8807100de177a1f9c03d04e200041fc83ef07ea0f3405495a104c2333c14e83bf892a25a40d9875909621f52138c00101525684aa6809f013a01a400e811f12d100f601e80a9001609c41f9803d0152000400580fb077e114406c94a324d11146054803d000205cc2b3962d06850fce00080a9007a002cb2d88d2807b002c01e831f01520004aa1838107be0fcca0483370b1a007408681d887e7002c000803d063e02a4ad083f301ae214494080a487e70d049ba92bd003a51440ec43df8c7e18745bc97830ce50e06aa6809f2f1e0ae69ba8340807b002c00080a9180203ec643803d077e256c19582b3999e076207dca6f0a4d02a600096d700025684054836d28be1f02054c00b05c65944188400180021a6c054800b0c0a0bd417b832b01d7352c6df81631b4d000607d8cdd000202a41b8400181f64a8404380a90016000418f843f063e550c246864b084610ac39d869705ee1f249ba85648003002c95080a9141606944ce80a925423194c1197f912d2002c18182f9060e0c741938329091a351c3848407084610ac10387ad13560864a3a80eb036641648a389bd0001086600f80232a5202ba07dc0a9001603ec10c8271863e54fa10cc451297a02a400580fb267a52c40438219067608de06e827c843352f4054800b2b324cf40f694b1266e06b418383310982002c4d181a5134613cc0548219147e2e94315951520c221fc21884370e8a2afc12b85350bbe4c8455540fb80161144a5e80a9065608cc0eb8335010e30543d280fb045e0bdc14694ab15322a940b49041108a42ba07dc3350152002c60a94bd065608cc0eb833705724cdc0f680fb1a12069413894ab046e0a34a9642718f4a0ffc54c8aa501a2551c211842b02d227f44018407208243c45bd90e8846f2404aa584b309622afcb0a85de81f7002c1819280816f0fcc31240898c121e0c0444087810e18fc054800b296e57dc18f868b0d2e1a5436e86db2a7e550c11982f70bf6181c11a80b704e24cdca5e83372a9608dc261866f01f650642ee805b111e4a04288853884e3002c04380a92a860c7cafb869705ee17ec11a80b708a24a8421f40b7816e1b0c3a480ae830f2bd457684bf15dd03ae55b86e30fa21c5c433926d2a760f7c6044087810e02a4005847f01d635ac0a3810d28320a3468382f481d715bc00580a9010e566423f94bd03ae4cf4a589337035a2efc0c382f105e603ac34886970d3a0a343008607046a09ec9ab891710a2200c0dd84b500b600a41c0834b2dbe271c27985dd04321e9463c8a3f13821b94bb24187801602a4acc94bd266e0cc41388477030e100ca1193570d22217417a9339122a1774c004271920205046838cfd023d061e054800b267a0cc4acc94bd03ae07b43288403060e212ca588bbf035a147c2b09547043220540c38a3f04ae2edc1598baf0eba18dc83087a1074609c22b7c47f19ba021c054800b08fe4cdcac0933d02e613cc2b782f10d224d5c2b0821918ea1e945568a3f097e5d922b7c0a9010e002c23f8527266e5664a5e933d03da0cc42b786412846209c9ab861b08361a2ca9e866e8adf149c23f83310f1a02a4043851102e515865d2821888ff02a4043837088e704bc09e905284c34cb429340e5ad92430a043c0a9001611fc11980e5266e52f419b833503ae1584261884b182a0ae41ff804701a259f4401856f2a8e610424985270c8608bc13080870cea23ec239456f808e02a4159800b0466194432084230856341cbd6823705ee033434b95e70472256c13784f30f2e31d442c83a32e4a4222261c147021a506414684c28ac324040a08d0719f2047a239d6b508e50f7e15e8ba681cb02a407283de8987341c17b43df88fe0d0413b80a900160c0c1ef84c3296a1b0a261c9bb09174a843e0447f80160c0c054831d06560ca41ef8451254211fc246896888ff1e34288446d898611b4796819b208d11b60c8818f1e09114605489ba87bf282c054c3df01521a6c302800b05de0c0c27489e88877589c6c443df89d2)) (q (ReplayFast.packedGroup 6 0x14da019c03301d62202019c0eb002600dc1d483550aae15642ad85d700660f3449884550bde3514c23890907162a4c0a481fb156e21cc6668ca31c2e0d1c33e837500fa5adc6dc403381d6004c60b8a93171e130a009c43b0126150401b84d3009a012429480eb0752155c3468d630a6a004c22b853d029e2ecc019850106b660bc4f64033802e005401b8557121a26d42d389a8802714d401b84d3009a012c02483a90d2617f42c881ff0026045c7178483101225e2009c013009e0ea40198e231b2215bc70a45359ac600dc269804d0096012407585591c5237647098d8f0a69024e21d80eb07520d5449884c3012615c4b2d86828ae300dc2ab8559130e26042d3897c8a7b0134024803709a6358c0a78bb3009615644c3898109ba12ec4044093808e013404980eb07520d54498803709a638746ad83d11bfe25ca21dc0eb182e10ea224c0370a7a2e7221dc43b0a82112229ec0370ab2155c3e28c910f6a325a21dc44901d60ea41aa8931006e4d7c28988492c1a10ea26ec0370aae156463842698752130c2b8803704d1130e0758e2c889303ac224853d01d6153422b845f01d64d7c21dd5690875112622484c301d61374965935e8a7b59449af44dd81d600dc2ab85590bae38b4b1f84dc898703ac30185570bee156c26197a489bb556c64f850319cd03ae2be853d006e03ac269853b00be1a042c88def009a012cb3284dc8b23358c01b84d3009a01242ab8559138a279c4f887b5176503ae075857d806e00022b2c2f7060907ee0fd8dcd040e373a23fc4232d4503ae29e853b01d5112601b83a906aa35fc134cb9d022f00dc2ab855918e609a2075c50b0a7e03aa080c335066e045a075c4e9020203ac2b242d993622672080c0eb02024b1c6df8e0102ca369a080c4e9020109a601b85570ab23262080c57d01d713a407580370bfa1814080962d022e2d1c06c8d3d0eee01c4037868112660ca41344117806e17f42ab85f70ab219cc2eb8df68203164427486050d3611fc1e68101022e14a401b83a906aa17f42ab85f70ab219cc2eb8def159a58fcb278e0b03fe0b6402189e51b66376a16cc0370ab2155c2fe85f70ce6175c6f782d9075200cc02a87e90892387a2c8c0370bfa155c2fb85592f1e541433984e90a26175c6f78acd2c7e57a43b0458f87a2387a2b8c4831c4d15be24186ec876f0edc1d444dd87520d542ab85591aca264a261d2c726bd0016267800488ff0c1419482f683f707f40fd8dde876f120c2448d72873b12c409242d980fa36dc0668dac829f0ea42ab897713420d6c4df414985b237246dc411787520e741cf8e18820359ac66a4037820211fc01b814f283211fc01b814f0202545c08b85fd0bee19cc01b847f02020ea41aa86930c0a1a6c2ab85590aba1a340ee94bd100660344c480d10e020cbc11682ef2ea220d208bc47f006e040400283b70bfa00dc2fb83370ce600dc23f81010d26155c2ac868d297a0cd4c068700806f11fc6328149022e3494261847f020200dc00283110af900debf186930d1a00dc380847f02020ea41aa84dd00fe13a494f88b089bb15f4ad088c10d2617f426e8526806f00dc261cc6508fd00debf1847f2c6e040434c84c30956001441d857d006e13a449a403788fe0eec34985fd0bee1a34b2d9505006e19ccc159569013600749758760898711fc08083a906aa17f42ab85f70ab221d4c068673098624c4bb0935e89871a4c2fe978f0bd6149c274873b065215f223fcdc12c5a1a4c346870308fe130c036805901be24949fb44c382021a4c34695d30e0511fe23f8149887605249af447f88fe349408b447f89d215f4b1a868d0d261c0c37f81010c0a1a6c2618521064e0bdc23f44c38afa234434985fd09861376193873a898715642ad96b10202149cad0809285b304f409d8dae84cb38846dc410184ca040416c411789d22342080c4c307520d54080853b0a8224c4b2d81168203040430284c30d360bd434686930e060c9c17b410184ca040403f96630d1a1a4c37f85fd0bee5c6c339982b2779130e346856f0d2614ec381962d0d1a15bc349853b0e061374132857d06661374132857d0d261a342b7853b0dfe14f426185fd0bee19cc182982b0ae115f65cb96611b2a05ac6b04571adfa027a2b7c4dd04ca1c3226ec4c309d20522080c6930bfa155c2ac868d0dfe153438183b91a8a10cc08094568987099416cc4dd098614ec16c4565acce322c69a816f1b290b66468868d0d260b62261c4c31a6a36ec0b88d9489bb0994274843b0d261a34b0692cb0e0509962a1868d0d261c0c2b7853f066a159428a85172dda0ce4b2b8c1707520d542fe8605065e2dcc6fc8265118613722b7c6050d360cd419782ee8acb180c34c955e8ac3148c1c44537956e21cc66544c1802e130229ac5811385134e02f805d2e09130e5268da302fa34ca260c05b021911fe1688e0888ef13a46104473aa960ffa238c63f0c3a109ca52808888a323dc0e64427884e190421197010ce50fe6916853124650fce021803f0ae23d3c2988f5087df1984a5643e592560aa46a64381862a0c3c5e442b98746134a138c13908e508de00e812680cb1edc3cc826e807b13a44dd400b9db631dc8774001800200f434d86050016019417a97770bfa17dcb8d85590aae4ef4035806d0bba19c4642868d2836) (q (ReplayFast.packedGroup 6 0x1fdc419874129762c2c62b862f1a91075627b883e838f0384045832d06520c84198827b04f2071c475803d0c1223b20e3c08b01c20c7c198832106520cb40e38a65257209e413d8007049e1c1c2e98247254207542928d112536079c1c541d583aa2b645b78b6d16d607a408c84b920c5091e13d80e101160cb438389210daa1c0c19893c70c7e091a152d3330461093e00384d11456075614086d10aa2284c5358a5f14ba220c385846f25a61ea20e3c27904f618fc2df978b03aa5bd412783ad09a2009c2b040e1865a0ca4190831f066203840e38a65055a148429182a4855b093c2908023024e148c3428102854b1b6c31f97af0b420d442e0838903cf232c1f741c78a2e0c7c53485210afe4ae41968321063e071c0f49197057a28aa0e3cb03160212fc26c868281c3148418f81e706620c84194832d038e4ae42c38517255e163409280e116a659a41b840e194ca0a9407082ac854b29b44de89d903d22c245818b07160214bc15242ad94ca0ab428d851d0a82000c15b8a651612311461a81e9014e3d3215bd6070dce1b9494b42ada58a581c53686e70b0227720e3c331063e0c84194832d0c8a1b6c15b81c709025ebc12780230c3e1a144b441c786620c7c1908329065a079c36d8645056e161c2c69713038e0ab4127824b0046047c2c88968855b1b6c32287110b420e7428b883913e6581c53689bd13b22e2c15585312121071eb9386db0c8a1c4431085690ada071c2d0839d0559071e36d824f038e008c261811f09da25a2156c51713e6581c53689d90556417c14a853c83cf1cdc0f387392542091e1188521266508c6194833112be119c2f0978e83cf0ca4190831f0662079c62f82dd0a42137c00041e786620c7c1908329048e0f8429084df055a148c2c18461046213a426c894d03cd14f64878b7089bf147401e930d0b0e163426f94f70a990f8662d85210a2e015c6238c5102324fe2123c331063e0c84194824714ca191415b8a1305ba14842918c472b8230da16ed85d007a000215bd2a301a602bc215801f2c29091e190831f142607a42bf92b906420cc4135830707c202845a992a3048e168c21591110c2e063c85a408b86420c7c1988049008e012cbcf808b14ca23a41f0893881170cb4194832106620c1c35988992f3e1af416e82b71206022c47742dd93ea022c4d642b7844a0a1c36881e90c6a14f43c58789275649ec15b92e10096011c16e46bd850e5e7c0258047000e0bfc4fc89070da207a431a82250a7a1e2c3c493ab24f60adc97082dd85ba066c79446b380920cc4194804713e514f619e8343060e4f6a225c30330b910be225853d0c3a0f0cafd842f1116147c93b46a9a566000234fc5510a9e259234dc03d0a99157656598630832157234cc17f27dd1a56003800083875cb40e197068d27241446b86728d1b15443678c1110b5092641595af0e8e066c1244687844a1b3c0f493948d07046484887bd0a464ccc090915321e206447c44681929e472a338c3132a4919be1438ad68cdb1a8caf6462984225dd2312c33d16a60d0a14fc6752d5a0d0a0f0c29f03c116162c287028c1330ec1a146058506041c66c46039a7e207a136c6cf04d917f6a2f84268bef0cb419982ee884f29d41a140138026109a1f7c01307dd021e009808684c3004c1304471802611c2044c013011117be00997ec81ff004c07f45eb802660122f0c0131179050e00981428bbf004c5de43f780260fda2eec0130de516d600994d687e3004c1f8442f802610ba2d6c01330bd16a6009898c8b37004c3f5459180264b322c7c0132f25161600986ee8afb004c3c1457b8026520a249c013092515c600997828adf004c69544a9802612a22aec0132675156e00996fe8ab3004ca00455780264b2229ec0132e1514de009968a81f3004c07c45358026566a296c0132b51138e009886489bb004c41844d380261822261c0130d3d00f6284803c88ab029c112887686f30de4979885a88930c54a69443b902634041fa89ba884313a485543e183d229b21e8c5fb0c0219b2058c127024a007403480b083ff54140ff40eb8d0e03aa1dfd3330f8107fe0ff843e854b1a8c3c0886d0fde1c2c31485ad054a16121dbc62b0e66265a1d4c5a518190b66951801301a61afa134c2e30f8108c639789b112a5040e16c8968807b00f428a84e9020500f6118803c84cb1a4460f42318a2613a4a82896903ff0494bdf812683f7004c37c86ee829f0c1c1df4149841e15ea09ac545084100ce0978032822f04f409a41018a1a2d42075c6cf2645024e347823080fb030444b404f87321bb201bc8fd12bd00ce0fe87b0802703ac2618013182e4a02009c033002603ac1d483551262152c22b82688067130c00983a90bfa17dc01b854b006619b42c78448806f03ac009860326be5b84b5585450202268a019c0370ab2155c2eb80130a960eec3404013806e0ea41aa85570ab21574019805d0096013426980131a3236f44f081db1b51004e01984c10066016c02f801301d600dc2718535076e099429689a4806700cc07583a906aa24c449780db0e0900ce00984c3006600dc2ab85590a6e13f40274033898600cc009803709b25a64a6a807d1b7a024c70e851f0b69024e01b83a907a214bc1f0407d806e60ea027c4f909b900ce0758013006e15642ab80331526) (ReplayFast.packedGroup 6 0x49ec9704347914e561437f43238a16000216eca630a990b0e3d18857102d0a7e327896a852b0fe489c4281a272247c86f427381a234c20bdc5eb0b59025e2828a94806710bc293401980663dbc00c8f3d02ee130477d401980323d9c0258f5700923c5419c832f01d23de412f894f1aad00ce00c8f67066a3cf401980191ece012478a801728a23bec0cb81611ef220847934033806600647b38049012e0c9c3e0409780663cf471f817b1edd00ce71f80191ece005c01994511df500ce00c8f67066a06047b740198032130477d80491e2a00cc02580970dea04bc7ab81fd0585006600c805d050209ca019c05b002e165c019801900ba0a64139c1d71e8d00ce0248f15009a3e0424d8f89092a012c7ab829504e61edc01986e111fd09ce0268f811f0a0e5c0258049012e221478a849b1f123d5c0fe812f095a0dcc9a58f3d0a86252c21c8441087a25044a8827312790a560248f15009a3e0424d8f89092a016c02f854109b50a0602d80170f9d0676ad0837081d30a5488e80e920d60a0416e8811217e06748e580d1065634c414f91c485bb13a48ed82812502001c05442c1803a59fa15bc58b08525612156c68f25150a96211849281d3050414081bb01d20cac8e596f1217e03440cf8f6281d34714b7890bf01d20a7e0b58fe481d303a4acb4281853e41ac14082b523b605b485f82ad05490ad629f803c853f0a9429f8545055a476c2a191d9056a3f9415b82dd23a2475c85f829f064629cc16083e32dc10c8e1e683d514063a8a16ed1d7026242fc089876b068e20448e996c505810ade85f82b7058305c475142b78936474c08996c5102101ce03981f707120d142cf42b5855a42fc0b691da855b595c7f2853f23b6060cb6b8ea2854b0a5488e429f853e0a5488e96570226204428c8d2130810a7e950906a852b06b414f87f510165684751817d05290a7e0d692a11a4613a42ba429589d2476a140d2a11fc9093e073957505321d8a123c431282108560dc81b700e9079e335854c838f028c1719788830f33a49928cde82b35e141c541038c3a19042b8878c81b3142430e845701b2470c0c3854d01ae040c0db890a81b3061c08185c908ae187426784d70786470c284834f12165824278852d01b2056414f41b5809225a2045c6d5011640420c3c1030b92142423e4103820608a4802845717da1424200805b00ba017c5f94103a00a115c5f685090802153426b84d5020601745f94103a00a115c284854d09aa2fb4200861d07f6036447582152e460da40109408812f3d5c1558f148117145c39c8521038e14840c380e10a46001c04b807b065a0c84198830701161c1c4d98103036a33c2081c6d50a46148438186a10d72040c38389b3050e1c3c13586d3036a2a545a0869f08de0894a6f87470d1106d60da894c820732a465c8cb1197e153ca7f408b8a42061c0708523000e025c03d870f01160c84135830700ae040c0aa81e7049e20bc12387bf195232e465887f92999093e59b8b2f16822d3c36994cd08de246c3fb88b31689091e11292f9105d040e29183310205079e5c68ae308aa2e6a0eac8af09e1071e95082a4836b13a4081418780f60cb4194832106620bfc29081b5038e05543128186838f148c08141b58a42049c092801d00d202bc896975d030f434c99989f282730bf45074097812e1c4403d832d06520c8418f8331060e1cdc28b85210a464a8c0da8a510c1e015c0e381d5113a04e417e83a5030e485a09ccb5b027250120eac9d105fe3dba0e3c26b0e061c1c35085a31366071c5778be30aee2d720e3c94d24d613cc17e883f0c5e2b5a0dac3210a2e025c03d808b060e038448d8a79149628a45088387148d04e656b80a716b1038628b8000812f0ca404b863f04f6295400385170c3624a42c78086812f01ec196832104d60c1c5288097000e2bdc112862f0daa148c5f480a729be1e3c3a3937d108e145c450840f0bce196c2d1870106de1ae41d48c12812f145c14e8a5100f60cb41948321066209ac18380970bd2182c2f185e70c221834070852502722bdc5f488a1014e537c5c8840e82734aa4393850d17a90386528830706620c84194832d00f6025c306805701c24aa40da8c0b17ca2bc45fb92a3014e5012070ca5100ae0cc460c813917fd025e13580970a4603820dac52500ae4aa46058bf7027312fcafc40e194a203849548be515e218ec0538437116903865288af717d22284112862f29be4c1c32e409794a209ac0708af71832089431785b10cb2210441e87ef0f0e025ca6f8bff0a4a2fa2070ca5101c22bd4317826b0272196432e82c10b46210c21b8bdb2f5e2f9c3118e2a82732bd4112826b107a1e1ca6f852317cd03862af8a510b62038446f88e30a422bb40c380570d8a485c930915323ee1a94b938139036a0a5410186b081c316c4135862f0cb2210441e87ef0f0e09ac04b822529be2f8203dc31f14820cb41948321063e0cc418380e1000e071c03d803d03ce075453341e78c12153203dca670a421b54135807a83ab133c02b407b80ae1c0c38386a10d72168c03d85a304d630fc57f8a950c5e20fc279894d0a4626ca03dc07b1602311c620862f03a901ee369811908de079c6288b6f18961c2c30782810a9e01ec459875510da1ea43fb93b9056a0c8c2b1829528ce127a0f3d4cd0ff6))))) (q (q (q (ReplayFast.packedGroup 6 0x32ec633823f033e1024103813d17de39d2082c521092a14441e687e5152a0ae4082813d1f463bb40cf8fe8857302e415c83dd2f3a067c85c8d5321750ae605c87a505a21f6415c84cb073243940cf8f7e857300b405c88070f720e1410382c705920ae41cc84af15850e1686281691fd90b1e40387b9100a081c163934b0632276a168c3a3170e110c4028385095a3054103897480f300040039337297a148454a928100f214e428884d101ae0af41fa8a0d17621354168955923f5134629084d12ba6200c26a8bcb05a2099417844d5800e2e92268c007297a148406e8ba517960b44179933d139e296c5a1831915dd01e6000800725024cdca5e852110a2240406b80dd09aa14442688079118e2e2c16a8bca89ab5d7c50c8c7f033e39d40c08fae89a34cdc0a080010ade1ae41b484cf804a52aa22ec15d005103ae09b811906ea03aa0cace651c7e0654747436f8a9200f2135c523256630dc62d863f1426133c61480d918a214842ab8c47044630fc31d86d520220c1c25c846f04d6168c2df95c714c909ae053863f0fba4d24135843129be0dbc3c5845d14c9133e2908c5b045a315c28b8c47186e3144a0f8c3e898713f428b829c89831a8c25f948680f71b84000401189822c1c1168b0509861ce428b8b030a462bf4290807b15fe2b9c580941f299a2bec3fd80110fba4dcc61744c18a42145c581852309822bf2261c52315fa145c58193eb160e1484260cb01000e2c2c4ac8afe896b52ec27b950680e34a846328111021e12d4038945a851f11bc2a886cf051d073e0e793551939119e84f816b1f7d0e0e323838288bb1fe44b844558a4229ca209c51314e51046053863506ea216c20884130b4610c42f894e50ce9003e007863d08aa01ac233400f8c7a1174007449f845219d42a6827b04f2016a240cd070392600223ec2f705e20cdc683447584f609a21cec14505b5005600a839c842b005410a4467802a1a4a0e4c0150391118600a84d088ab00545f542e9802a0ba221ec0150b9510d600a895a87f3005450242a3802a0a8a1f7c01514010f8e00a86fa80f3005403c4229802a08a21f0c01522810c8600a88f48127005404942db802a22a215ec0152d750ab600a84e084d300544904267802a19da116c0151235073600a8918836b0054435417f802a244a0afc0151209021e00a968680fb005447d4075802a23e202fc0150cfd017600a88f080b700544754059802a2372027c01511ad013600a88d2809300544664029802a00a2023c01500e9006e00a85788033424482c85312119005e30189de802b016c02c805d00be5a6c02d8059003206ec00b80470092005421f84e9021a006a00ac04d0032016400a805b037613a4025c2e30191005602d8059003206ec00b8015008e0124025404d80b6016400c81bb036900660278017002a011c02480190097057c4b44019803214ec02780470092012c4b4960d13bd012e0278047009209a403e401b802e0054235804b02bd006600d804f009a005c00a8047009225a4a3480190f82057c274819505c604540bf90768037013c023804912d2013c00d843c80fb013c0da401b8036144c4e585051341012e023804908d622ac17181e4803713cc00d804b009e016c02c805d00be1304b4d846a8097013c0258059002e0054023804902be144c28a8991138a01f404d8977086a0b0c171881c80fb005c00a895d02bd006e279804b00b2006c02f946f0a2a119403e862306d2575a03ec04b00b2017c23282ad0a1d013e2a2853f0a86144c28a88b7009e0fe403e8505131e25141f1407d9336255c08c83e2809f130402c80150036017ca378369257a0404026804700920fe41ed8949157a25cc0c182da80970af4133804d0096011c024807d065e0cc42a1853f0a8a006407483df017e013c92c925f236e494484991f908121c8a027c07d04ce0cc4025832f07be03a4023804d057a151447b81cd0dd6150c29480870a0a23bc0238019017e01340258049014e063411e8887235e013c8da407d86420af413385450a7e150c116831b057a14a4043804d008e012400c8a89246648b484092290a0a141c03e432184ce08b41f08321035a011c02488f307fe0554b7388e487c3144c15ec8a304cf06d427482bd08aa14540438505131e06d422a84e90a2a144c133845707c1099e0438507002e0054116805b00b2013404d8a7312e61b2c31b872d10f21d041f7898106ea043413343ef810e141c11681b502aa0fbc49e897d0d321dea22ac08708aa13fc04b4455836a10f627482bd808e012408a422d91b6016c02c80470092145c0dd89690a2e016c02c81bb00024fac00b801502be0b8c27492bd098222aa04cc63f09a5021e02c801501322354003844b257a142c04340998132001c46a4099845a223404c889f1132233c449979f05f60af42f688c8845b08b404cc8db11aa226400380988873142c430440fa0ca46bc24d91b48133227c04c88ce87df013402583ee880313dc92643f9809a012457c43ef8b7616721f1c0470032013402493c921110f86023804d28ee006402489d9032a102484443218096011cc2b41b5808e06d2116c63f2f3e011c02e8277064208b21d4c5dd2d990e9623a86d912d90e7607b872b02bd0e1e2dd97ae86e70a0c33743518c7e155a1a7c6392e5d0c3ea68830f0fbe) (ReplayFast.packedGroup 6 0x268a039c337002d014ead0805280c3052cb9c405390d2014c50540558db20014381405381a234c428a93f52dc1005e00b803b017a44b201dc01700763dbc06080bb017e484c75d91c50a8a014c56993370269014e33183f08077568400b8ebb018e484c2118545266e124a00bc18f00a6005c41280551ede059483b819b02dd005e02a816513e6014c2948061025200ec90783ab031e485c0b2907701de4004073812b0082037c1268463079a005c24a84bd25ba0e24001842524160d1431e80730b3e0d7402387c7029a1d948f1810904164f9c07f921a802f014c294803b241e093406f8129031e485c0b2907701de40040958041002e030cae991e3040e082c8e2866b243500ee030805500a614a40c7921702ca41dc0779001025601041cc849b0252030c08d80df0076482c55983cd2b1e1f344008126825310c40c7921701de4004c0c8485090e48641f381310b71018602a8f6f031e485c0b2907701de40040cd90d300c212140c8406180aa05940c7921720ee106c907849b080e03bc800806113e6037c029852902560104061803b24160ddc3e987ff024f01ec26440c3805e01eca9c4061831e485c1cc841b241d00ee1d8803a80ab014c0c780c3241e015441284e921a656840308eba807707dc01d814d008d01560c7921702ca41dc29480ef0846559c1528ebb07620ee4c0c80548187014c0c7816520ee04a4896926b2e42030a030c0ef02d24002029c18f242e03bc0b2907700a6126c907812700c204a607790012d8a1f5c0bb412782ca046c7b7907701de066c1b390d2823705944f9405382ca41dc029811b1ede27cc0d08198823703bc0cf95a101a2268c29f95d280a7005c0c7921702ca41dc0779001025600bc02080530ea255bc24295b9056a4862029d1e3031e485c0b2907701de4004095803b2416606426387ff10021d9c3af86f50576567a00bc18f242e059483b80ef2002039c095805307460e7c1d383990252484c905921b241e005c0e491e3024e046c3b687690f721d7c0d793e714f6131416241afac360fac1f389a2824f059483b82ab024e467a0ccc32f2409063e0c7854303310186ad08060833305940cc89f3033f03bcad089fa8333059483b8803080603440038f6f2502066c0b79218832313a490c40ef831e059483b819121a603bc068819b1edd03be0778d2d031d03be0778ebb243206440b890d281df06440c785671406565c077944083271524a0c4191acae063e0c7816509d20324ad089f2831f434c8968165031e41da061c18f21a502f606180bd1d7505de4e490d282cb05dcb78816482ef0594950900121a605cc4e480d7109d00ee8f18203007645da0b7c4e921a5059695081638622207a098d2a90a210156098849b2416486c1cd802d0082058c8e2816f06be15cc3e587c70fa60dec1bb857f0b0216bc203919f02ca01520b7c0412436482c24d813102c6471425b839b005a05bc3e987ff099260e42d9873f01860ce4896416f82c647141cd802d06f60ddc2bf85810b4e16ac203919f2a720596b3880bb1edd058e1cd802d018a08243a5873f2a721f343e9835f0b4e0dea05ec0bd2b423dba01dd1e303fa082c8cf803b243505861d68543094e00d2094c399073e483c1a5920a824f0d2c20e83e92d6a164c0e2841509a5041627885ff078e5d4429340e58aaa05e40c29126819b0944b8c403faca2002e01f8cdd019a039481b803f266e52f414e86e11f4e0414ad080d719a60af48618bb100162c5409390d712de126c4038bf50f720aac27a90b3215a55b40df8ad32e3e5a82093c0d72b42002c99b94bd057a334c58a87072df60adc2ef84f0820b033407290371f4e04ac0178041007e4cdc14e86e11cde06040c190cb21ba0cd419b90c3216e081c062810501a2200c86d8707024e435c09490b305564b6c1d1839f21b243541f3841e82535ad42c9802708560e2a093c12b005e01041cc8dc6820b0ffc072c03f266e52f4950954b028206ec0438104807f033414e86e1213e06c40d780e525423e9c0e881cf005e568478e803f00161d640ff95e9024a049c39483f500de01a4011801d21aa177ca048487073e4b7c85b8b770999039684f81af03621b8421f90372b4239bc0e8802d2c5a03940b0812907260a94632895307461fb20b0c20303fa42b410690b28253010496d81192ade31943f640cd819a05840e892a12272063c0b18e60819b058414e80cd2542552c0a081bb020b034408240cda66e1b841ff80d11a6206ecae9880302520a9436f8165008205bc7268ea71d8200bc0b583a317960cdc74d8207019a05dc49d416f808200b40b78169018e2f2c8048fe9066e0e8c7ef940d040e05de08c956e82cb3e5c0b48e6082c32b84ad08161087e002c0928cc7024d05869508567087d002e005843f09561ca4082800102c2001c0b2819303323b940bc8f25152a144424383f51e3d0596003843f09561ca45518a95090e12145d6851107ea42840cf8f3282c3002c89c816502c2064477841658016073c0008105087e12ac39484b31f4e059435b858482cb2a54288848707ea435209ec46702ca05dc7d34105801626ea03cc07906320c545a1407995de0c6c604400ba97a4cdc00086e10db2001c03c8005066a0cdc38186b925020ffc25888511202035c08288d9217a2864510800b12ce)) (q (ReplayFast.packedGroup 6 0x2a546948cf100762d040918d0c824b04c40958129256614842918517003608b49f580310cea5cdc4eb81252ff604f40368a9502760d6cab48818827b588c09dc9d7271e1c1c193811113f504d623c835282634acc29085230a2e006c31f80310b7e5f3487b867507560e242318027133104ae02e81290c2a153c04592b3000e289402e81290c2a153c04592b30a421aac27d871b10de219c3ed87e3253233bc09585d9164504ae02e92b319da2bca094c22d03c5022e1de870f044a534431d85f280bb08b40f1808b1036001c5b9805c8117206c9598a130a42148c28b801b27d60c1c0188bc1183a29cc04585bf00b62994414882b03d20dd49be87472c31022e5e08a730232284c60e80a70cea5cdc4eb81251e29017640d80070ca209ac29085230a2e01742d185bf1a52299454a8c2d2fae30e202ec81b000e194413592b30a42148c28b801b045a4fac01886752e6e5fec4eb8125271e1c1c1938a5d0a020d6cbc484e91031016e2d185bf2919006e018863f0c3a19cc22d87dd0ba6006c40d8793068500c604580308093011402191ae80671a445ec403180620174011827b04f2012402d898480630124018802304f609e402d8032824f04bc1274123862a1a1a08ec0d508fd03de09e8c9481cb039466840f3989e22aa046c2e10119032e029896080f310b403c40c3804e0e0a05fc0d11a5902f62a2824c81530cec011833c811b0bb4174407981a616a202ec07918ca02340118049067a02a413c803104f6016c13b8079298e02f4046802300920cf4054803104f609e402d8079298e1e7c32880330a4e027c2038641082e013402e86250cd218643d586e72c0e12b40ca89d92fe2082c01683d329dd02f6330866709c625a41768260815302a4046c079006209e40038329011a0e74b44814508ea048c1e880f30ac9023605e864100460ca43e0832904f609e4011804900b600c413b94650ab6199c04640bd84f609e4011804900b600c42934079804609ec13c804900b600c413b82a30e0e0ca4330866b0cce253403c82d50ae200fc7db407980460124383866b129a199c330827b04f2016c01882a3065209dc2b88079007e313a02dc05b007a079c383404984f6006c2e9804907a22fb4166832d066602f4b0b82ef05e61a4434b869d01ee0fe4870845c817b0ccc0544049859a0ccc0188279000e008c0af82db07de1444151403184f209ec00386d908c20124199832d00360b341fc869100620eac42e801716e6517c17840318db209ec13c846100920b341fc869104ee006c1bf92b50ba60cb419993f107da144c24a800700460f4417780bd0062077c14a926b275e03fc1698317142500c637082d5171647f489391ff22e64664901813b019600c410280432fb102f6274962d006d012613c827b08c21b649f8827700461c1cb7a86610cce02f405f833d0e0e61dc13283ed01860b9c2f581cb0091030e3c9833c817f09e413d84610e0e1984b7a96fb0db2046c28f802300e226ea05ec27904f61184383866704d2198405e811d09ba09ec13c84610e0e09a4b7d80bd10764a843308230817b09e413d84610e0e09a4b7a85d3004612c40a9851f02b102a600380ee811f18741fd403b93a6301a011c02301ba02f469883372e3613a44d14023804602f419880dd0376050401d868b017d00ee01180bd0672030c0004023866e00ec011808f015203fa084c31b024d02a619c80dd017a34c419b808f0076008c1988109147e030418d8127289e4cf409480a8824f2bdc1808356820b323451440ff94820bfc52a4023817a03746988022811b2f34082407387ca0232011c33706720cc40118073016600ec046824b05e65b5c06040b3ade203fa039c073011f001c05e800080e70cdc0774023866e037419c833100e6008c047801701665bc4a55801d01e602bc178919721923d9c1698241142502ce1988339066e01cc011808f0165030e36a812712a902ce6a69072811f083c95a96172702023c0f04023866e005c03980b30672030c14d9171041a4afc8cb8023056252ac839412984ca1a4434b8127855a1c02061c339066e049c83982b1232e09440d08f6680e7030c03980b3052e0cdc09382a902525b5c0c08e6482530cdc0598073052e030c09382a906720cc4495825107fd049eb78954b267a509418c830b16e9030e05980c3052e01ca061c2a705520cdc19880c32c2e0d5c107831515ca54fcb78906481870c2c18a8a12816702cc05e80dd10a102ce198900f1f3a0ce405940bd866e037419c8331035a06dc05e8111056a030cb0b94e926d6083c0e681552de2005c0988185024e33040948fd905563e5a094c2a9054e3e4a093c1850252145c28985150256049c18096f317d104c619880dd066e02f406194e9056a0734b788a888257096c60d412995ee141457540e7a40241d40d08f6a818702f419b833100e6039c06185170381039e28b8073066e0ad4094812b036e044405e833101cd04ae39387250bf21a3caaf412980e606dc08883312e360302093cb5b16ca2b5c5ac86cb2dc9046ea5183f68187030c1134109adae283207fc2f1051a52aa073c1c101cd03be5b9801681cf437c0b5900e81870ad4ba340c19d8e060480740bf8b360ffa05ec0bd0a1606dc19b80bd02224c34aa689a2817b0cdc0398b73267a5b5cb2b80bb856a) (q (ReplayFast.packedGroup 6 0x3c60188023025200dcb0688c4806304a413c8031004600042a6866908ae0024331815f0256008c01b846b0666054c07884ef02f504ae0118031000204a42a692a104ee5cdc22b80092ca20a1446241298062049e15a8000824700c41a0407f824601dc66e8a711346001c03f832b06063084c0e807714e213e414e851714b20c4c5404123aa9a5aa43118c04820304a4c134083a4be409c0c1816d1dba5b5c878407f800e000415a854500ee01fcb6b8101145901fe0038001056a337403f854302465534b548623010610e2091c8690fca121472d81711f650246287868f09d6188ca37928b2bae5a54062809106d101d61ed8a70802b13cc00a85bf0062049409196f4802b00542798d4100ea049c28b8ce8824f14542798d41002a01d466f8513199232a449b84f3093e049c2798d410a26005403a8cc919be1b3c06c8a710862113c65483bd06ea18cc28b826d081a168c3f087e30e0e1fe497b887d096e4bd40c384a105622fc2093c4f3024901d606c8084802b13cc6a080d90a2608a409280750b4616fc00a854d089e049c2a941258452144c16682cb024a057cb56869a825312149bb41278a0a140c5ee8c6906f2326a092c2cd02be127a071cb8520f50216283850514e1005600a80310245005601884d704d2117c47b85bf0222144c2e480d92b9e14ec28a85432b0a04d40ec84ed2ec214b407180850029048e2a0867481ff0c3414386cd038503be122801481bf1b545b440dd836e06e4011843d0ce90246311806d08a64af401080910a6d0316bd383c32f490246a37882d011501fe03b8a7108f602444ea807714e2188c390868f25165ddc03b8a710c461c84347928b00fe0244a1b80010a26022c42492bc812301dc53894370c461c84347928b01fe5b5c080408b8a9a000203bc3cd001e06b403b800f035a275400781ad2ca2282a03bd761056500ee04f85131091003e1e6800f06060134bb08348801f024400384c3001e140ca378aa1007612dc54e81e314ba19c454d403ba8de024401d83cd2a9a140cb4a836b09fa037c54a403b8122140ca37969509fa2a541e680770a99003e0038091079a51bc30d844b01165a541b58a070122140c27e8a950a8a186c048850309fa60bc54a81b7001e3374a378007018a617419583350046112c1e6808b09861454550969506d60374350986311ee22b433a85b7075e24b4289803b01ea189c2d195d1044e2eac364887d277203bc1ec83d70ac6078a077ce4d0dd2553c0938e9081bb140c27e8a950a86281a048c0dd22ae03bc0488c5c81ff151400040efa2ae595c06e809101de0c0c4d140efa2ae51bc1e697a706d60374048869501bf15141ed40dd879a28ec8ab40c580da01ac06f80dd128d022e004978f013e60c433a806d00d6123a03bc0092c62281a031d5cf2ff619d202ecce324860e54927405b860a03ba01dc0b50c82138a01ac0072502018a00dc81b006a16fc00392b3045a4fac183801b0452168c01d805d14262904530805b10524df4a68873080bb017403b850705fe28440f18b9319d901de53c81e30d5657ca02eca2514aa055c143808b1a1a0c3c2918cc28077006c01a881b000e194401d826b2566284c11493eb065618fc018805d17821e34238861d178619cc05380df1a622f145ab810706023bba01ac63f00621f7401a405d903600ec9598a130b7e016c5328823105220ac31a81e90e824df43a38a591036001c328803b04d64acc509801b04524fac183863f045a00c43c6861d0ce610c4940805d18622dcc45f405d814e4bba01dc01b04524fac0d683070c7e206c01880070076017403b878d0c3a1f749e885a32502022c0ab882f0f861de49558497194a18145c4408b850e0894045407780ba00ec00d822927d60c1c1168007006a168c2df8076811718d40f4858904924e9a03bc287044a055c9d38c9b1912090c647405d8076006c11493eb060e08b4003805d17ba2f545e986ab0c26055c63d9420806b006c11493eb065e00c433a8707027e5a5c292803480bb006c11493eb065e06b4183863f045a00c4003878d0c3a19cc06f880312aa4a04350815700ba2fc45b182fb0c0901760ab82ff284253ec3098be4807700ec22a803b00ba0a1c00d822927d60cac19781ad060e18fc40d822d256600c400386510c3a1f7433993d10baa174cc3b890102ae4a0454b82d723761f0c3b987790316069c06280772ba20804b6e95dd04dd0176959852115d900ee00d822927d60c1c31f822d2566001c01d8ae915ee2bc4577861d07861aac30984d304460dcc918403b80361254aa5822927d60cac40d92b3000e04640ab9281152e40d42749074803708b495980070036145c290805d007629cc0458b1715d22c4c58886ab0a9e53fc538408b8116006c40d8521007629cc098805d000e048c07f8a9f050e04dc64d41238116017400d8521007629cc09886d50a2e4fac183822d000e048c5ee8bd517ae2f4c3678375024a22fc43687f9253a29c2092c03b0a2e006c5e9800718f5048e1128927024604643df8c9b191e572c30987ba807700ec045c08b0262017495985210a46285c5428a4502462a2a045c05d0a46001c51782fd151d00ee02e851710364acc00381290a9e185401d8b8b011604e49e1403b825204c402e92b30a42148c28b801b045a001c09581250b46) (ReplayFast.packedGroup 6 0x1d601d807481030204683413b838e0e8205cc0b9016a552207cc0f902f2347a051d41d2a8e1532029c053014504e6b9096ed0a9903e677381671dc9032eb908052818331bc0bc817d1ca9029602980a4806b00d47d981831cf100ae0038a5500561414523402b81f2032c0608a57005629449b88a488197001c52a802b14a221e43a0813b0f0100ae003802b1496030452b81390c6e29142278631149e178c0658a5504ee19d42d185bf0b82170c52982150d821a6c25b866c8273032c0158a4b027249e4521413981f22924060813914ad04ee3568a468273001c52a86cb148e4c0449140f98056144c52540cb8056292c28a80071422030452b802b1496144c52486cb2a3a21f49b987e325c60c6c52a8a450822293c065802304521e9c5298a791561032e0038a110182295c18d802b1496144c52486cb2a3a21f49b992e30fc629142088a4f014e21e43a08a55007a04e401880f90f4e032c0f182f9117d04e65088a45014e380a060c02b0a2e292a015c02b00731484060402b800e295452b802b24fe2902015c00714aa00ac43c8741007228a2015c0070276292452b8a5526a62844117851f148a28a409c8a5103660c042da802b148504ee24a813c8183030452885230275030606080071492295409f8a4309f6532c438874524e104fe09f8523148904fe52484bf028a293c09f84f3148e49c4a978970828b001c31f8a4914aa1b6c0a281e3148e612cad94145800e1b6c1a8863f149229542dd8387148e092c24e8b81101e091a09fc0071492295406084c11486187425f86e10a52293c42a8375148e1364200413d94ae2924523800714aa06cc33c4139800e04e209dc007148a04e621b8a55282628a4003840b14a904de9408007800e1a52080c94d15290316369953080cb019416440c38dae030a060c01b14a502463e094491339022e21b8b0c8107041c54a407f8076030203bc0db1092153201dc101304e2df49214007a876031409b850b012201dc003803b2ca229c404197f10a9601fa041c0830976104a01dc50b00ee144c5388cdd14e6150c08384bb1f5a40940b8889a800f142c03b8091000e29c4615851314e612ec01d846b18ca08aa01dc03b0012022a09bc0c50a1601dc51640c59316142c31183c310c2144ca1b943b018a5ddc9de96d710921a6a094c129127e44ec2428fc08263174410a412ba892014a094c93f090612247e3410da5421e92084c07314a103e60298f3881e3029c619409181e2262c0038623284e143434786bb2516000406296d7012103c60038323000e01dc53e40ef833a25a2076c2690ce9039e0a7828081830ff403a40bba5420762007c14d001d02ce436887b2931026e3288468810f14ac2428a94806b05c40b68e5a801f003cb6b800f2cae0cd404d8023006a1204043832f270a003cb2b83350cea02cc003822927d607ec05d8a3f021213a400392812ebd02ee114800709d24a0407340b3801e595c19a80ba8137064c4d14035821a003cb2b80230136026401a80b281331514a0c4035821a026c19a812b01da021c007965701320304af0864b0a2e001c19a832f004650642749583006a0d6494081eb2421030619a832f021a04ac04c800f01da001c04396570046005c0608d1b147e0c6450840bb81760002059d7a709d213b44ff80ef0751026e00796f1066a04ac0768007010e595c19780232966026c04c81a5026d026e34284e903da04da043c00f066a56840789604801f003cad0800f01ae026c1f0812b0392021c1978cd3016604c4aa6853f2efd02ce011832f0272097c00780d701660cd4506812901f104e600780d7013604ac0438a15059e1714b0f412983821a0454b410d82560b3a04dc0b3001e04a4095833519a6008c04d833501ae0cbc50680172c5a0432098d75112850436a61897b02d6151a04dc0d7032605fc04d801d021a05ca094c00f19a6008c09490052a9904a60078cd304525b32059c00f0272334a007c12901a20cd4007832f002e2dcc05983fe825303e40078335065e04a2095c131297a04ac09cc335001e4c34aa6413794a230f409b8a230c5a060c8ce4137a382419c158918e826301ac19a96d72cae5a044d1410986320422095c2cb26ea0cd4197801702532dcc0598bb507fd003e19a8023000e250c1679375297a084410f930d0222005c094800f157e073459a400fa552064c23286c70e4a003c345968c825361740c98266801f2dcc01181ad166a175c55f89c10326003c3e240f9866a005a076c0ed01e30cbc01180f1045e03e416781290132097a07cc06b0c5103c6bd3868500460cbc10b812b2ba64cdca5e941901a24dd4078864d04be2f1c00381f125be2dcc36b86490b5a03e435c86f906d24a043bf85cd0a2224743a7412bacae005c5b9850b134504a6011832f059e001c068812901da5dd4117805a82530b3c003809900b503c61978023059e239c41b809901a2011c07686852dda0df40f840ed859e001c99e805a8133008c197961703da07c4117933d0c925bb4068837d008d013e5c18bdf194e32a43578caa806f4b2ca2880ed05e100c60188c65006e04a401189d4806f09eca51978f257a0f1430e8099006e0ca4b8d8129004600c402781cf04ee10d4113404f829634f201bc031025209e401180370296013c16d83b307762fb4078808f2f1d)))) (q (q (ReplayFast.packedGroup 6 0x50c45c840e80331b5401285210e76192c28b89b3004600b414a80a90df2050ca3481970031009e38386d50dfe4e04012800d0e76192ca2a93eb059a0b2c45c802701d2346c01d804701a2035414a823b236a46cc2989110807701b405a40278d22192c30093810a2e00b42fb801714ca161c01189a7020a0c2414a4003804a003429086d50e76192c30094552702145c001967b072256141a380270e0e1a44bbd8d1b004600b42fb8295129a005c53282d303bd009629086d50e76192c2fa93eb2702145c01d817f1a161c2c0338391071e56141a381e7004a1a846818a9509e62e84237878110da313460140678a2e4e0401d800d012e019c91440978a42145c9c093eb0076342c02b86d50e76192c65a800d28aa029c03392331ef2126c090908080cf0c54601403b8a2e054c28b809700cd00961c888a724ee009438394510075019e00685210daa1cec325945527d64e0428b8067246a03342d180af06ea4944b3d8391114e3e2c013870704825dec8db40cda4c656149288375150d019e29086d50e76192ca2a93eb2702145c54a846f00ce168c0578375019a033c453929f245213a45cc80b5029d033e36793eb0a2e037c6828ba31019033628b86d50e76148454a80670b46003430080570dfe1a4427482f70702002a057c5a3196e015c2d280df1965019e356800d0daa1cec32593eb0a2e019c65b878110de4dcc2c48be280cf1ab4385885b10461d04a53868d0f0209fc68284e512d9003629086d50e76192ca2a93810a2e033402b800d02f62cf458d860f015e216c411874100ce56c454a40678a42033402b86d50a2e0034a2a873b0bea05ec9c08b3d0c962c6c057885b10461d041ba882926fa019c58886270c1e4bdc4208657086203d4ac292290ffa1b3c38584f32b062a54067846f0d5a1a347c084a3055e274207ac17b01be494c59d95bd10a902be2d185a501be2cea006c521019a015c36a94552702003407a80af0b46169406f813f12b22c9a07ac18712b22ca2057c43704da0a4c42d400d8daa51540578a13019a1cec3259381163a003456d40d3a87e48a2006c6cf0aa205dc307800d08de2c62057c0cd0a421b5439d864b0c0251549c080f5032205dc21b80af09d2067c06940f5819a1b5439d864b28aa13fc07a8437163206cc25a40f5819a1b5429080570e76192c2ff860128aa4fac9c0851701ea13a4057c2f7252602ba07ad25908d2000c07a8af8815f0704aa380ae81a749440019258819b148436a873b0c9651549f58517167e05bc0668a13034a0164a2484ff038a36ac54440cd8daa515439d864b27d62c7c9c08b490a2e2cfc595816f0e1612e4356828f05062b7a063d5e92e6502bea0e944912a501e60028335266e52f49ad805480e70c6418a8a2680b70074057404983d2053201fc6910682099402a8140805b00b408483330652008c01f805b0332012202dc0790bf6016c4ce82f70eb20994000405bab420334b9084e9154e298c039894d1811012607384e9038900fe000802d021206640118329021200b401f81570666048c17c8049036605f4689860f0e32219c94c8ced181101262109156807f05c462984ff0366455c274899d00b6039a016c1670062000408483330652008c069822f0dc200fc0d9912522720c64016800504ca06ec17b84e922ad00b629381c30856108c3f395a1228e01248a691111d1e0e5c06381fd005a24ec96d8fcd025e587482c403f807e0c64525403fa272002c01f971b25f501e603c82d881a7163406941098d520ca4084970304f6008c0e18b95015e08dc4ce410980020ca49c0833302e635b43ac92b5021106063e0957d01cd05ce4aa87070d720874be7827c82d705042a18005080505062a18b9880bf0cac02f40c382d6140c0c0408d84ba05ca045ca5905fe06fa02fc173001e008cacc94bd03ae0c7c074933d0002050418381ed266e017c28f8a1b039a00cc2d180172f5a06c40c5819d035e194c045405f80be057c18f933d297a4cdc5cc852704ca1c1c17a808d0186176c35c9610839b0bd40118d070c0252f499b817302be017c3bf808d06c60d2c2028abf0316005a0a0c1412de20734a55856f266e5064012828d0d720da417a877f02be05ca0e6d6f1039907ae054800f067d02ae13a80ab053d03fe17f80fe83cf173c1b085bc83c3280c1ed41df89d2077a072c33301c9076627e84f914e1073e24a8119133d034e06980e727da1f02069c58d2e32034c5a6899c83970ca4074412b82563e2a0e4c1cf2eee03ca0e3d45f19f251720e2d157279648d20e1c3bf01cd070623980e681d707a431a80ea80b756846124035806a55340ec4035806a21a201dc03b1529001e003805a809f001c02741bf800e27da05bc007016d06ee0038c7c8363001c51f41af800e095a0d3c00713c506860038b8e833f001c587419d800e2e920cdc007112106660038dca832b001c1484191800e1cf20c7c0070aa5062e00394b2830f001c5a54185800e2cda0c1c007193d06060038ce882ff001c686417d800e34520bdc007168105de0038b2082e3001c630416f800e2d3a0b5c007194105a60038ad482cf001c1824165800e28f20afc0070a2105660038a2482a7001c55c414d800e2b220a2c007159d04fe0038b44827b001c664405980b208cc21a82f707920f2c014c28d0051) (q (ReplayFast.packedGroup 6 0xd042898125059a01f402c82e5021605742ee80a316bd030618382b50117145402c96ed011502d618381ea802302dc00840b1807602c203cc22f001e008c01f82f702ba00ecc20814d0c92022c03c40b180560c640b440a3ab425b0c1e7408b856a016403a81b90115024e32386d72c29022e01a93bd2b06008c3c84075811601d4048c2e3000d01d62a282b5002e086c03a843281175c842a282b52eee122c4ea4075856a11649de80c88097001c289851500960374045831d056a028c05a80751091022e01885130a2a0d0415a80bb024a024c09c404b829a00c42898515006a012c0458340809700d428980910d360dbc0608031016204ac04f804b03aa25a2058c36f006a035406981b5017502460188541012202ca03ac035002a144c28a84d700ea559cbe44093909250ca048d4c72ad6109c4b4408b81225d340734075822a54cc53b40358a26145c28a85450a8614fc06e80352dda595c6d596ab011601d496e80930046066c4ff85a301622a2417189a28163030c0588abd010a0652058c62b031e2524365872d10fa21ec41987ef18c63aac1ea955b0305024e01a96ab2cae037429f85430a8a024c383833913fd024e2a285430a7e00d4b55965700ea573c1da8130811700d4b55965701ba14fc2a1854500ea008cbd38365076a27fa01ac1b9036e008c04580e30a7e150c2a285130a2e1454aa580350126003caaf82650e0e181c2ff93f50426062c13183fe8117037429f85430a8a144c28b851500da008c0bc80e92a9600d496e83b5123a1e7469b80b10936063c042813c806b552c01a82f902ee55349fa96e100e900d602680170116078401a41798a86003c13296fb2abe181c0c5800681c7526c1a6955e81bb03742a2853f006a5b84011814281bb150c2a2853f2cae5aac01880dd00c601d2043c0e3027605e404382c2817702ec5608a0a833b145c00d8000833326f40154065840e01920cbcf3f05363ba20c8c2f70bf6180411785ee83170bdc19582f4831356844dd41878832050a0c2c0270032109a0bfca33173e2aba0bec03b000d038e3d980e282f31a9c22640838366020a0b6d6f119f252aa07ed2cb2cae109a017c0fd005d025e79b910d047a4462021c655012d0106021804120c90566507830102b103e6ab580b2805f00bc0bc816d01f2111c851417b854a0b04b6141778cf6005a006c707001a5acc2678d1080f301e42934145a2ae424c0cb923481870214061408f828a057a02fc65100bd01e632880788007023c001406780ce000a040c0810005015e02b8002802b00540014125824a000a091c123000503b60768002809f1944027406380c6000a00dc01b0005037606e800282e75f9c001417188fa000a023c047000505be2ae80028207040c00140d981b2000a0abc42f000505562288002806300c400140bd8ca202f2009c013000502de32880b682a30984001414f99ea000a0a4c1490005046e08d8002829b2b2c00141458b6a000a0a1c8f7000504fe3289710826b19442c6412fa852000a095d3fd000504862bd800282136004001410584ce000a07fd863000503d6bd1800281e35a7400140eb8f1a000a070c5c90005037e2df800281ab199400140d38cbe000a068c6430005033e30e8002819b175400140c588ae000a060c45f000502ce33a800281632f3c925407380e600aa014c28b005102be0ec81a0812f1ad40e9405b80d2016a01dc03b01c101ee0608c4880cf00c49e84057845200f2023c031200900461e4813480072a6c008800315a10046023814524fe29445338003028a011c27b86ad0022015c36680b30ff253345544057828a011c27b8cff03660312008c003028a011c0c5801119ca011c00181b3028a13dc29486ad0e2e21c43a28773270606240aa851f034a03ec0a8401199c25482001c145008e1c2c02b8acd2566000c18f8a510a4614840338011188630cc23794cd0da603ac3fb8a65054231544598b7080cf0514023806725662ccc1448cae80cf13dc35694cd29fe1fdc2f287412b61015e023852900f5011e0338a23012e015c02380af15a22ad418e8a51063204640e790810a2a02c40e140af80ae2b440a28a510a0a03fc533406780ce089402b8ad1063622240a24067808e019c5544097808e2aa2033c05715a20c6c55a8515056a019c11c809700b2512498e8a8c812f015c568831b069e2ad428a82b500ce21ec3fc846f0c72294408c954109222b3425b8097014e2a3204bc87f0ef2015c568831b156a05140d581a902aa06b401283272df64a2cc1a85051411019e11c814501e2141409540578a2e2ad201cc0390685011e2898ab480770c7c0014039803202a2012c2b5009900661948023004a0dc400c87af103d009601183292e36005c274821a8033094cb34400d8b2a303c96c40038a2e4e049f586d528aa1484001800d00ae2ccc67b8bfb00761122006c6d528aa4e0400688b90006148439d864b0a2e031c04895471a3607040c28b3109d22a2427b8b22801b1b5401185210e76192c12a81c280070064001800d0daa51549c088b9089200e4012403b90ea07ca00cc5210031009e054802d0681000e29080030033050436a873b0c96515428b929f016a0602001c003001a148436a873b0c9651549c08027003203a445c8d1b2a8e0d0437c803b028608ec069403b8df2) (ReplayFast.packedGroup 6 0x314004403582fa00d4b0e8001002e014c2938157015d00d6950805314de02ba015c017005603d401a801702e500d600b819d01f500ae01580af25420292016c01701ba014a015c04b002f00ac01682b50076005c34d803513be2754ad08091030100d6015802d002e1a6cb06803a802f00ecb2b803b2dae00ac01d82b5005a003401197a713fe005c01a403b805600e615a8019017500b6015854500560dbc03a80ba8057000401c802b008600dc05d402b807200dc0038039005a010c01592a109e61b8401d800f0052319419382e10e0e04b401f8527199e25a408e842b085a022410c87ad012602dc0fa877100ba01041ef81990396608c6a3875727fe4d2c67581b3023220145c3403f98ca13943ca803f12d100ae02189bb1a4a00ac2e34045801e001a021c039000e0b8c007403f8856123201cc0190072006401f92a1259603ba01fc01902c500de00681668057057c013c02709d200646328759031225a2013c4e9003200ac2188019004e0004018812f02fa055c29380b309d2001cae8800f0db2125406780ff0172053c03386e109ca0f34279877100e20c9c04a80371a4e2a546aa807b2b42287451a8c6b146a041c24c4037812a125437083cd03f200dc6aa91011f8e01ec89191190532568404b8064806f0f3421889bb07ea5684099896907e612c4a3b8444804f13cc0be803705f2009c0038011007e2aea013c007086e11040d98037005a13a400c817d086200a4008800f05c20c9c0748533004e081c021804525420444087805b12d101161e689bb07ea14d4680913f085219f48a3404389e610ec027403f876e054a01bc4e900670064015c81f254203ba014c31d001d009e13892a1022d009606780fe80330034003401787fa27bcb59400d801a005c007832b2cae000415a808c802f003c195800d004a0002006c00f06560cbc00c831d004e5664014800d0e0e00cc5e6814103161b64300810912da07740b08599057e08842308c65006d00360148027001e0cbc66e800d006e200c02f82652946062a006c00f065e005c013851f06560134273802901c2057c067802b0eb2214400694c4805700ec008800f063a0cac013959928ea013427980170a3e551c66e80df01c203340ed8177035e06c4015830114f22a449948a38805705640538165032e01240154017801e0cac013804d0052006401d8527007e003c19580272b320cbc0a08265063a4ce466b803b2a9601342799475003203a400b818d005604640bf81a6802f056400b403781ae017a014c00f06560094013d657001e0cac1b3400f8016003cb6b802301fa004423b400f804e0cfc013800b0bfa002c17c8029001e004401b84e92ca203cc0e48087277a014494f40378016009c07e95a100224bf2014c00f0052009c00580110246517c965833f006e061c02195a10242057c0794043acd25124079803f81d6057a01bc2f909d2072404386fd0165009e007800b0022009c96584e901c900a6000800f801e0ad40058513266600a401880232e3204d4b8d810b03c900a60058513266601d415a8011005201a40dc810b01e65684bb082c3037a00dc0218046806f5d840dc806d06da4dd4ab583208053002c2899333001e0ad4a3293bd005203f40f2402980164ef415a80112cae3082007c2b50116002c15a8513266600440078069021603ccad083a10fe244e2007c00b056a00dc00893bd01fa3eda005c00b056a0162005c05900020114018800b001e52f499b80a9007e06440b8890107fd002e0228031000200440058029024603e414a404580220114011802d267a03dc09a8110808b000400880450052003ca5e93372832361c05e813f1202051cb7d826507ce0f041f140458022002c0d98001008a003c054803f05ee064411a83ff2d520432022c027052a55ac4b140299a4a0744950817b087d0046008803b00e50046008830700520ad402c803780465c6c03a82dc805300440118307005a009c99e83072e3600dc4fd4011845e0c1c051801102da00a4b2b827307fd00a618380b50022028c0008079016a0be4008816b001e028c01480010e0e168c1aa80b10f0a078c117856b0ab100a60518001016a00440078307045e05b4051803f05ee04dc01484e92e422a22014c0b5002208bc183800f007e0bdcb6b816b09d201fa008c0a3016a02c401d800101820044293800500520114068814d01e205bc0678063010a057c09480cb0201011601480b50146000401d80110a4e1b64002830700fa030417c80b1045e08e4055869105160a3417286ff00b225fc279809b015a044c0e384b1023e02543ad914900de2d544cb80a12b42219c3d684a50eea068c061804515b9030e5bf879a815b0c1c21f95a10191026e183809b023e2672055c0010076149c00282f9045e0bdc274815b01565c84bbb809b023e0792055c22f0156071c1a040ab810e568406140298146000401d80110a4e1b64183822f0052594417b40298d2212a2008c0c1016a028c000822f060e02ac14f842b084615f405695a1018e034c07e805905ee31940148a7f00225f2a069c07d00020326013896313760b942ee40c782460b3407640c3afe60512060c0a3007606cc060407b82ea13a403d40c180560c6455d40a3856a02d428980c1060e0d0406380a326ea145402c943301fa4ef40f240a3860e))) (q (ReplayFast.packedGroup 4 0x4940f74003808a00cc19580031376004c019800d006e56843708003002e00c400d8007001600a419382df002a4af404f801f019e0364081814902a203ec1d280051a4a009c0ee8095001100560198007002e003401b95a105f201b403480db020a005437b869b004202740af80af003a047c09d4021ab4200cc0068037002e006c03480db002a01b408286f70d36001c005832700060254035802901be07cc018812f2ba21b8408180fb004e00263be8021143a06cc42f800880431cd40d9808314690056019800700160c9c00b800d0036004c02a8015019e03640a84015801a01a400b856f0066001c005832700aa01b406d810501be006c01895a1013a00841c681550a4e015c00a802c801b003401b8032801b00cc001801700620034ad08023000214a4059869b024e1d0c7f885130eb21d4c21f8053064e11b43cf8207005e0adc03b811a804700340018d2e8027180400b801315a60202009c019001b26ec001c039001a4a844ce8003002e008c0098259011e1232009c003002e008c00980cf02bd008e9508969001b00340018147032602fc950801707fe067400b8325004a057a004c53301d21d340324003802e000c0a380230132050cb7040038056005c01a92a100a6144c00a8009002e00c40a1869b00c2000c44a4009802e) (q (ReplayFast.packedGroup 1 0x400b8003001e0bac1838005030a00c407e84e901e65ddc05984ed0bb9001601e80050006042c0a580750d3500160038003002e00c4008842701e6) (ReplayFast.packedGroup 0 0x38019000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35184 : (runProg 6 (evenMask 217) (s35184,get4 s35184 0) p35184).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h22 h64 h78 h86 h90 h91 h96 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s35184 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3726,(R (R Z7136 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R u4 Z982 4),Z4716,Z7737,(R u4 Z982 4)⟩,⟨Z1974,(R Z5488 u91 91),Z1974,Z1974⟩,⟨(R u117 Z2745 117),(R (R Z6566 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3886,(R (R Z7264 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u57 Z1239 57),(R (R Z5137 u22 22) u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2140,Z5677,Z2140,Z2140⟩,⟨(R u57 Z2921 57),Z6783,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u14 Z447 14),Z4242,Z7406,(R u14 Z447 14)⟩,⟨(R u14 Z1519 14),Z5226,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2365,Z5816,Z2365,Z2365⟩,⟨(R Z3100 u128 128),Z6904,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u14 Z669 14),Z4496,Z7546,(R u14 Z669 14)⟩,⟨Z1802,(R Z5362 u90 90),Z1802,Z1802⟩,⟨Z2623,Z6174,Z2623,Z2623⟩,⟨Z3495,(R (R Z7021 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3784,Z7159,(R u65 Z30 65)⟩,⟨Z1018,(R (R Z5068 u22 22) u86 86),Z7772,Z1018⟩,⟨(R u111 Z2011 111),Z5523,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u117 Z2785 117),Z6674,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z281,(R (R Z4141 u22 22) u86 86),Z7299,Z281⟩,⟨Z1312,(R (R (R Z5156 u22 22) u86 86) u106 106),Z1312,Z1312⟩,⟨(R Z2214 u47 47),Z5707,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z2946,Z6825,Z2946,Z2946⟩⟩,⟨⟨(R Z541 u79 79),(R Z4294 u90 90),Z7438,(R Z541 u79 79)⟩,⟨(R u96 Z1588 96),Z5266,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u111 (R u109 Z2439 109) 111),Z5861,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,⟨(R (R Z3205 u125 125) u128 128),Z6926,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4556 u106 106),Z7597,(R u15 Z722 15)⟩,⟨(R u4 Z1834 4),(R Z5398 u90 90),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2665,Z6274,Z2665,Z2665⟩,⟨Z3566,Z7056,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3828,(R (R Z7187 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1146,(R (R (R Z5088 u22 22) u86 86) u91 91),(R (R Z7807 u64 64) u128 128),Z1146⟩,⟨Z2050,Z5552,Z2050,Z2050⟩,⟨(R u117 Z2835 117),Z6732,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4167 u22 22) u86 86),Z7343,(R u4 Z341 4)⟩,⟨Z1404,(R (R Z5180 u22 22) u86 86),Z1404,Z1404⟩,⟨Z2254,Z5744,Z2254,Z2254⟩,⟨(R u57 Z3000 57),Z6851,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4328 u91 91),Z7468,(R u68 Z577 68)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5296,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u111 Z2485 111),Z6002,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3331,Z6950,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z843 65),Z4602,Z7643,(R u65 Z843 65)⟩,⟨(R u117 Z1903 117),(R Z5419 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2698,Z6350,Z2698,Z2698⟩,⟨Z3594,Z7074,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3864,Z7218,(R u68 Z164 68)⟩,⟨Z1177,(R (R Z5108 u22 22) u86 86),(R (R Z7848 u64 64) u128 128),Z1177⟩,⟨Z2077,Z5586,Z2077,Z2077⟩,⟨Z2892,Z6755,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z379 68),(R Z4194 u91 91),Z7373,(R u68 Z379 68)⟩,⟨Z1475,(R Z5205 u90 90),Z1475,Z1475⟩,⟨Z2293,(R Z5783 u106 106),Z2293,Z2293⟩,⟨Z3052,(R (R Z6883 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u14 Z653 14),(R Z4382 u106 106),Z7503,(R u14 Z653 14)⟩,⟨Z1741,(R (R Z5324 u90 90) u91 91),Z1741,Z1741⟩,⟨Z2576,Z6110,Z2576,Z2576⟩,⟨Z3415,Z6980,Z3415,Z3415⟩⟩,⟨⟨Z917,Z4676,Z7693,Z917⟩,⟨Z1955,(R Z5455 u91 91),Z1955,Z1955⟩,⟨Z2718,Z6454,Z2718,Z2718⟩,⟨Z3683,Z7113,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,Z7140,(R u1 Z16 1)⟩,⟨(R u4 Z989 4),Z4726,Z7744,(R u4 Z989 4)⟩,⟨Z1984,(R Z5493 u91 91),Z1984,Z1984⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z6598 u64 64) u128 128),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u65 Z214 65),Z3970,(R (R Z7277 u64 64) u128 128),(R u65 Z214 65)⟩,⟨(R u57 Z1250 57),(R (R Z5142 u22 22) u86 86),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2154,Z5688,Z2154,Z2154⟩,⟨(R u57 Z2929 57),Z6787,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z464,Z4250,Z7414,Z464⟩,⟨Z1564,Z5232,Z1564,Z1564⟩,⟨(R u109 Z2376 109),Z5842,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨(R Z3104 u128 128),Z6909,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u14 Z675 14),Z4505,(R (R Z7560 u64 64) u128 128),(R u14 Z675 14)⟩,⟨Z1813,(R Z5368 u90 90),Z1813,Z1813⟩,⟨Z2639,Z6194,Z2639,Z2639⟩,⟨Z3538,(R (R Z7030 u64 64) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3791,Z7168,(R u65 Z34 65)⟩,⟨(R u53 Z1043 53),(R (R (R (R Z5073 u22 22) u86 86) u90 90) u91 91),(R (R Z7781 u64 64) u128 128),(R u53 Z1043 53)⟩,⟨(R u111 Z2020 111),Z5530,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u53 Z2807 53),Z6694,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z304,(R (R Z4146 u22 22) u86 86),Z7303,Z304⟩,⟨Z1347,(R (R Z5161 u22 22) u86 86),Z1347,Z1347⟩,⟨(R u111 Z2221 111),(R Z5715 u106 106),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z2950 57),Z6831,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z546,(R Z4302 u90 90),Z7447,Z546⟩,⟨(R u96 Z1634 96),(R Z5272 u106 106),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2454,Z5867,Z2454,Z2454⟩,⟨(R Z3209 u125 125),Z6933,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R Z4568 u106 106),(R (R Z7604 u64 64) u128 128),(R (R u15 Z730 15) u47 47)⟩,⟨(R u68 Z1848 68),(R Z5403 u90 90),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2669,Z6294,Z2669,Z2669⟩,⟨Z3574,Z7060,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3833,Z7192,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1155,(R (R (R Z5093 u22 22) u86 86) u91 91),Z7819,Z1155⟩,⟨Z2056,Z5558,Z2056,Z2056⟩,⟨(R u117 Z2845 117),Z6737,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4172 u22 22) u86 86),(R (R Z7352 u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R Z1420 u32 32),(R (R Z5185 u22 22) u86 86),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2266,(R Z5759 u106 106),Z2266,Z2266⟩,⟨(R u57 Z3010 57),Z6859,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4342 u91 91),Z7474,(R u68 Z586 68)⟩,⟨(R u1 Z1668 1),Z5303,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2495,Z6022,Z2495,Z2495⟩,⟨Z3341,Z6961,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z854 65),Z4614,Z7656,(R u65 Z854 65)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5424 u91 91),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2703,Z6394,Z2703,Z2703⟩,⟨Z3620,Z7078,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3874,Z7229,(R u68 Z168 68)⟩,⟨Z1181,(R (R Z5112 u22 22) u86 86),Z1181,Z1181⟩,⟨Z2081,Z5661,Z2081,Z2081⟩,⟨Z2901,Z6767,Z2901,Z2901⟩⟩,⟨⟨(R u65 Z415 65),Z4200,(R (R Z7382 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1484,(R Z5210 u91 91),Z1484,Z1484⟩,⟨(R u111 (R u109 Z2325 109) 111),(R Z5788 u106 106),(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨(R Z3074 u64 64),Z6888,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u14 Z657 14),Z4402,Z7513,(R u14 Z657 14)⟩,⟨(R Z1762 u106 106),(R Z5329 u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2597,Z6122,Z2597,Z2597⟩,⟨Z3424,Z6994,Z3424,Z3424⟩⟩,⟨⟨Z935,Z4682,Z7703,Z935⟩,⟨Z1962,(R Z5462 u91 91),Z1962,Z1962⟩,⟨(R u53 Z2725 53),Z6474,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3696,Z7119,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,Z7145,(R u65 Z22 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z5058 u22 22) u86 86) u91 91),Z7755,(R u68 Z1004 68)⟩,⟨(R Z2002 u47 47),(R Z5500 u91 91),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2756 53),Z6634,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z228,(R (R (R Z4126 u22 22) u86 86) u90 90),(R (R Z7286 u64 64) u128 128),Z228⟩,⟨Z1290,(R (R Z5147 u22 22) u86 86),Z1290,Z1290⟩,⟨Z2161,Z5694,Z2161,Z2161⟩,⟨(R u121 Z2934 121),Z6797,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4266 u90 90),(R (R Z7422 u64 64) u128 128),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1568,Z5251,Z1568,Z1568⟩,⟨(R (R Z2400 u78 78) u106 106),Z5848,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3158,Z6913,Z3158,Z3158⟩⟩,⟨⟨(R u15 Z707 15),Z4520,Z7574,(R u15 Z707 15)⟩,⟨Z1817,(R (R Z5378 u90 90) u106 106),Z1817,Z1817⟩,⟨Z2648,Z6226,Z2648,Z2648⟩,⟨Z3543,Z7038,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3799,Z7176,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1065 117),(R (R (R (R Z5078 u22 22) u86 86) u90 90) u106 106),Z7789,(R u117 Z1065 117)⟩,⟨Z2030,Z5536,Z2030,Z2030⟩,⟨(R u53 Z2817 53),Z6713,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z329 u79 79),(R (R (R Z4151 u22 22) u86 86) u106 106),Z7321,(R Z329 u79 79)⟩,⟨Z1358,(R (R Z5172 u22 22) u86 86),Z1358,Z1358⟩,⟨(R u111 Z2233 111),Z5723,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z2954 57),Z6839,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4309 u90 90),Z7455,(R u4 Z555 4)⟩,⟨(R u96 Z1640 96),Z5278,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2472,Z5962,Z2472,Z2472⟩,⟨(R (R Z3234 u47 47) u64 64),Z6937,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R Z4578 u106 106),Z7619,(R u15 (R u14 Z760 14) 15)⟩,⟨(R u68 Z1857 68),(R Z5408 u90 90),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2677,Z6310,Z2677,Z2677⟩,⟨Z3579,Z7066,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3840,Z7196,(R u4 Z154 4)⟩,⟨Z1161,(R (R (R Z5098 u22 22) u86 86) u91 91),(R (R Z7829 u64 64) u128 128),Z1161⟩,⟨Z2066,Z5570,Z2066,Z2066⟩,⟨Z2859,Z6741,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4181 u22 22) u86 86),Z7360,(R u68 Z365 68)⟩,⟨Z1447,(R (R Z5189 u22 22) u86 86),Z1447,Z1447⟩,⟨Z2276,(R Z5772 u106 106),Z2276,Z2276⟩,⟨(R u57 Z3014 57),Z6865,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4356 u91 91),Z7481,(R u68 Z592 68)⟩,⟨(R u65 Z1698 65),Z5309,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6038,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3355,Z6966,Z3355,Z3355⟩⟩,⟨⟨Z879,Z4652,(R (R Z7666 u64 64) u128 128),Z879⟩,⟨Z1935,(R (R Z5444 u91 91) u106 106),Z1935,Z1935⟩,⟨Z2707,Z6410,Z2707,Z2707⟩,⟨Z3641,Z7087,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3878,Z7243,(R u68 Z172 68)⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R (R Z5128 u22 22) u86 86) u106 106),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u57 Z2091 57),(R Z5666 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2908,Z6773,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z424 65),Z4218,(R (R Z7391 u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R Z1496 u125 125),(R Z5216 u91 91),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R u109 Z2346 109) u125 125),Z5800,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3086,Z6892,Z3086,Z3086⟩⟩,⟨⟨(R u14 Z661 14),Z4418,(R (R Z7521 u64 64) u128 128),(R u14 Z661 14)⟩,⟨Z1773,(R Z5336 u90 90),Z1773,Z1773⟩,⟨Z2602,Z6146,Z2602,Z2602⟩,⟨Z3454,Z7003,Z3454,Z3454⟩⟩,⟨⟨(R Z967 u91 91),Z4696,Z7714,(R Z967 u91 91)⟩,⟨Z1966,(R (R Z5471 u91 91) u106 106),Z1966,Z1966⟩,⟨(R u53 Z2735 53),Z6498,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3712,Z7124,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3776,(R (R Z7151 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z5063 u22 22) u86 86) u106 106),(R (R Z7765 u64 64) u128 128),(R u68 Z1012 68)⟩,⟨Z2007,(R Z5506 u91 91),Z2007,Z2007⟩,⟨(R u117 Z2780 117),Z6654,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R (R Z4132 u22 22) u86 86) u91 91),Z7295,(R (R Z275 u78 78) u86 86)⟩,⟨Z1302,(R (R (R Z5152 u22 22) u86 86) u106 106),Z1302,Z1302⟩,⟨Z2193,Z5699,Z2193,Z2193⟩,⟨(R u121 Z2942 121),Z6809,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4286 u90 90),Z7429,(R u15 Z512 15)⟩,⟨(R u15 Z1572 15),(R Z5258 u106 106),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u111 Z2432 111),Z5856,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R Z3182 u64 64),Z6920,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u15 Z713 15),Z4546,Z7588,(R u15 Z713 15)⟩,⟨(R u4 Z1827 4),(R Z5386 u90 90),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2660,Z6250,Z2660,Z2660⟩,⟨Z3548,Z7048,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3806,Z7180,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1129,(R (R (R Z5083 u22 22) u86 86) u90 90),Z7797,Z1129⟩,⟨Z2039,(R Z5542 u106 106),Z2039,Z2039⟩,⟨(R u53 Z2821 53),Z6722,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z334,(R (R Z4162 u22 22) u86 86),Z7336,Z334⟩,⟨Z1394,(R (R Z5176 u22 22) u86 86),Z1394,Z1394⟩,⟨Z2243,Z5736,Z2243,Z2243⟩,⟨(R u121 Z2974 121),Z6846,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4316 u91 91),(R (R Z7460 u64 64) u128 128),(R u4 Z563 4)⟩,⟨(R u96 Z1649 96),Z5284,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2480 u64 64),Z5978,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨(R u111 Z3257 111),Z6942,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4586 u106 106),(R (R Z7632 u64 64) u128 128),(R u96 Z804 96)⟩,⟨(R u68 Z1863 68),(R Z5412 u90 90),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2692,Z6330,Z2692,Z2692⟩,⟨Z3586,Z7070,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3859,(R (R Z7201 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1169,(R (R Z5103 u22 22) u86 86),(R (R Z7839 u64 64) u128 128),Z1169⟩,⟨Z2071,Z5576,Z2071,Z2071⟩,⟨(R Z2881 u64 64),Z6746,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4187 u22 22) u86 86),Z7364,(R u68 Z372 68)⟩,⟨Z1471,(R Z5194 u90 90),Z1471,Z1471⟩,⟨(R Z2289 u106 106),(R Z5776 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z3028 121),(R (R Z6873 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u14 Z607 14),(R Z4366 u91 91),(R (R Z7488 u64 64) u128 128),(R u14 Z607 14)⟩,⟨Z1724,(R (R Z5316 u90 90) u91 91),Z1724,Z1724⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6078,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3375,Z6972,Z3375,Z3375⟩⟩,⟨⟨(R Z913 u86 86),Z4668,(R (R Z7681 u64 64) u128 128),(R Z913 u86 86)⟩,⟨Z1944,(R Z5450 u91 91),Z1944,Z1944⟩,⟨Z2714,Z6434,Z2714,Z2714⟩,⟨Z3651,Z7098,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3882,Z7259,(R u1 Z181 1)⟩,⟨(R u96 Z1226 96),(R (R Z5133 u22 22) u86 86),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5670 u106 106),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2914 57),(R (R Z6778 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4230,Z7399,(R u65 Z431 65)⟩,⟨Z1500,(R Z5221 u91 91),Z1500,Z1500⟩,⟨(R u14 Z2361 14),Z5810,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨Z3093,Z6899,Z3093,Z3093⟩⟩,⟨⟨(R u14 Z665 14),Z4488,Z7531,(R u14 Z665 14)⟩,⟨Z1788,(R (R Z5353 u90 90) u106 106),Z1788,Z1788⟩,⟨Z2609,Z6162,Z2609,Z2609⟩,⟨Z3465,(R (R Z7008 u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨(R u4 Z973 4),Z4704,(R (R Z7729 u64 64) u128 128),(R u4 Z973 4)⟩,⟨Z1970,(R Z5476 u91 91),Z1970,Z1970⟩,⟨(R u117 Z2740 117),Z6534,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3719,Z7131,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3727,Z7137,(R u1 Z7 1)⟩,⟨(R u4 Z984 4),Z4720,Z7739,(R u4 Z984 4)⟩,⟨Z1975,(R Z5489 u91 91),Z1975,Z1975⟩,⟨(R u117 Z2747 117),Z6581,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z3903 u22 22) u86 86),Z7273,(R u65 Z208 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5138 u22 22) u86 86) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2147,Z5678,Z2147,Z2147⟩,⟨(R u57 Z2922 57),Z6784,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u14 Z452 14),Z4244,(R (R Z7410 u64 64) u128 128),(R u14 Z452 14)⟩,⟨(R u96 Z1530 96),Z5228,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u14 Z2366 14),Z5838,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R Z3101 u128 128),Z6905,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u14 Z670 14),Z4498,(R (R Z7551 u64 64) u128 128),(R u14 Z670 14)⟩,⟨Z1803,(R (R Z5363 u90 90) u106 106),Z1803,Z1803⟩,⟨Z2634,Z6182,Z2634,Z2634⟩,⟨Z3496,Z7023,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3786,(R (R Z7162 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1023,(R (R Z5069 u22 22) u86 86),Z7774,Z1023⟩,⟨(R u111 Z2012 111),Z5525,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u117 Z2787 117),Z6682,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u15 Z289 15),(R (R Z4142 u22 22) u86 86),Z7300,(R u15 Z289 15)⟩,⟨Z1313,(R (R Z5158 u22 22) u86 86),Z1313,Z1313⟩,⟨(R Z2215 u47 47),(R Z5710 u106 106),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2947 57),(R (R Z6828 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4297 u90 90),Z7439,(R Z543 u91 91)⟩,⟨Z1594,(R Z5268 u106 106),Z1594,Z1594⟩,⟨(R u111 (R u109 Z2441 109) 111),Z5864,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,⟨(R (R Z3206 u125 125) u128 128),Z6927,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R (R u15 Z727 15) u47 47),(R Z4562 u106 106),Z7600,(R (R u15 Z727 15) u47 47)⟩,⟨(R u4 Z1836 4),(R Z5399 u90 90),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2666,Z6278,Z2666,Z2666⟩,⟨Z3568,Z7057,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3829,Z7188,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1151,(R (R (R Z5090 u22 22) u86 86) u91 91),(R (R Z7811 u64 64) u128 128),Z1151⟩,⟨Z2052,Z5555,Z2052,Z2052⟩,⟨(R u117 Z2836 117),Z6733,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4168 u22 22) u86 86),Z7344,(R u4 Z345 4)⟩,⟨(R Z1415 u32 32),(R (R Z5181 u22 22) u86 86),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2255,Z5745,Z2255,Z2255⟩,⟨(R u57 Z3001 57),Z6852,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4330 u91 91) u106 106),Z7469,(R u68 Z580 68)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5297,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u111 Z2487 111),Z6006,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3335,Z6953,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z845 65),Z4604,Z7648,(R u65 Z845 65)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5420 u91 91),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2699,Z6358,Z2699,Z2699⟩,⟨Z3595,Z7075,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3866,Z7222,(R u68 Z165 68)⟩,⟨Z1178,(R (R Z5109 u22 22) u86 86),(R (R Z7851 u64 64) u128 128),Z1178⟩,⟨Z2078,Z5657,Z2078,Z2078⟩,⟨Z2895,Z6759,Z2895,Z2895⟩⟩,⟨⟨Z384,(R Z4195 u91 91),(R (R Z7376 u64 64) u128 128),Z384⟩,⟨Z1476,(R Z5206 u90 90),Z1476,Z1476⟩,⟨(R Z2294 u106 106),(R Z5784 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3068,Z6884,Z3068,Z3068⟩⟩,⟨⟨(R u14 Z654 14),Z4386,Z7508,(R u14 Z654 14)⟩,⟨Z1744,(R (R Z5325 u90 90) u91 91),Z1744,Z1744⟩,⟨Z2581,Z6114,Z2581,Z2581⟩,⟨Z3417,(R (R Z6981 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨Z922,Z4678,(R (R Z7696 u64 64) u128 128),Z922⟩,⟨Z1957,(R Z5457 u91 91),Z1957,Z1957⟩,⟨(R u53 Z2721 53),Z6462,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3684,Z7114,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,Z7141,(R u1 Z18 1)⟩,⟨(R u4 Z990 4),Z4728,(R (R Z7747 u64 64) u128 128),(R u4 Z990 4)⟩,⟨Z1990,(R Z5496 u91 91),Z1990,Z1990⟩,⟨Z2753,Z6602,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4122 u22 22) u86 86),Z7279,(R u65 Z218 65)⟩,⟨(R u121 Z1279 121),(R (R Z5143 u22 22) u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2157,Z5691,Z2157,Z2157⟩,⟨(R u121 Z2930 121),Z6788,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4252,Z7417,(R (R Z487 u78 78) u90 90)⟩,⟨(R u15 Z1565 15),Z5233,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u109 Z2377 109),Z5843,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6910,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u14 Z676 14),Z4508,(R (R Z7563 u64 64) u128 128),(R u14 Z676 14)⟩,⟨Z1814,(R Z5369 u90 90),Z1814,Z1814⟩,⟨Z2645,Z6210,Z2645,Z2645⟩,⟨Z3539,(R (R Z7033 u64 64) u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z35,Z3792,(R (R Z7169 u64 64) u128 128),Z35⟩,⟨(R Z1044 u22 22),(R (R (R Z5074 u22 22) u86 86) u90 90),Z7785,(R Z1044 u22 22)⟩,⟨(R u111 Z2021 111),Z5531,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u53 Z2808 53),(R (R Z6697 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z317,(R (R Z4147 u22 22) u86 86),(R (R Z7306 u64 64) u128 128),Z317⟩,⟨Z1349,(R (R Z5162 u22 22) u86 86),Z1349,Z1349⟩,⟨(R u111 Z2222 111),(R Z5716 u106 106),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z2951 57),Z6833,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4303 u90 90),Z7449,(R u4 Z548 4)⟩,⟨(R u96 Z1635 96),(R Z5273 u106 106),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2465,Z5869,Z2465,Z2465⟩,⟨Z3211,Z6934,Z3211,Z3211⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z4570 u106 106),(R (R Z7611 u64 64) u128 128),(R (R u15 Z731 15) u47 47)⟩,⟨(R u68 Z1851 68),(R Z5404 u90 90),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2670,Z6298,Z2670,Z2670⟩,⟨Z3575,Z7062,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3835,Z7193,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1156,(R (R (R Z5095 u22 22) u86 86) u91 91),(R (R Z7822 u64 64) u128 128),Z1156⟩,⟨Z2059,Z5566,Z2059,Z2059⟩,⟨(R u117 Z2846 117),Z6738,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4174 u22 22) u86 86),Z7353,(R u4 Z352 4)⟩,⟨(R u96 Z1438 96),(R (R Z5186 u22 22) u86 86),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2267,(R Z5768 u106 106),Z2267,Z2267⟩,⟨(R u57 Z3011 57),(R (R Z6862 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4344 u91 91),Z7475,(R u68 Z587 68)⟩,⟨(R u65 Z1689 65),Z5305,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2498,(R (R Z6026 u64 64) u128 128),Z2498,Z2498⟩,⟨Z3351,Z6962,Z3351,Z3351⟩⟩,⟨⟨Z859,Z4616,(R (R Z7659 u64 64) u128 128),Z859⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5427 u91 91),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2704,(R (R Z6398 u64 64) u128 128),Z2704,Z2704⟩,⟨Z3632,Z7080,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3875,(R (R Z7237 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1182,(R (R Z5113 u22 22) u86 86),Z1182,Z1182⟩,⟨Z2082,Z5662,Z2082,Z2082⟩,⟨Z2904,Z6768,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z418 65),Z4206,Z7384,(R u65 Z418 65)⟩,⟨Z1485,(R (R Z5212 u91 91) u106 106),Z1485,Z1485⟩,⟨(R u109 Z2328 109),Z5796,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3075 u64 64),Z6889,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u14 Z658 14),Z4408,Z7514,(R u14 Z658 14)⟩,⟨(R Z1763 u106 106),(R (R Z5330 u90 90) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2598,Z6126,Z2598,Z2598⟩,⟨Z3427,Z6997,Z3427,Z3427⟩⟩,⟨⟨Z956,Z4683,(R (R Z7704 u64 64) u128 128),Z956⟩,⟨Z1963,(R (R Z5466 u91 91) u106 106),Z1963,Z1963⟩,⟨(R u53 Z2726 53),Z6486,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3707,Z7120,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,Z7146,(R u65 Z23 65)⟩,⟨(R u68 Z1006 68),(R (R Z5059 u22 22) u86 86),(R (R Z7758 u64 64) u128 128),(R u68 Z1006 68)⟩,⟨(R Z2003 u47 47),(R Z5501 u91 91),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2758 53),Z6638,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u14 Z237 14),(R (R (R Z4128 u22 22) u86 86) u90 90),(R (R Z7289 u64 64) u128 128),(R u14 Z237 14)⟩,⟨Z1293,(R (R (R Z5148 u22 22) u86 86) u106 106),Z1293,Z1293⟩,⟨Z2162,Z5695,Z2162,Z2162⟩,⟨(R u121 Z2936 121),Z6798,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z493,(R Z4270 u90 90),Z7423,Z493⟩,⟨(R u15 Z1569 15),Z5252,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u111 (R u109 Z2428 109) 111),Z5849,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,⟨(R Z3179 u64 64),Z6915,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u15 Z708 15),Z4528,(R (R Z7577 u64 64) u128 128),(R u15 Z708 15)⟩,⟨Z1818,(R (R Z5379 u90 90) u106 106),Z1818,Z1818⟩,⟨Z2649,(R (R Z6230 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3545,Z7040,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3800,Z7177,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z5079 u22 22) u86 86) u90 90),(R (R Z7790 u64 64) u128 128),(R u117 Z1067 117)⟩,⟨Z2032,Z5538,Z2032,Z2032⟩,⟨(R u53 Z2818 53),Z6715,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z330,(R (R Z4154 u22 22) u86 86),Z7323,Z330⟩,⟨Z1363,(R (R Z5173 u22 22) u86 86),Z1363,Z1363⟩,⟨(R u111 Z2234 111),Z5732,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u57 Z2955 57),Z6842,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4310 u90 90),Z7456,(R u4 Z557 4)⟩,⟨(R u96 Z1643 96),Z5281,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2475 u47 47) u64 64),Z5966,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6938,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z4579 u106 106),(R (R Z7622 u64 64) u128 128),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u68 Z1859 68),(R Z5409 u90 90),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2681,Z6318,Z2681,Z2681⟩,⟨Z3582,(R (R Z7067 u64 64) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3841,Z7197,(R u4 Z157 4)⟩,⟨Z1163,(R (R (R Z5099 u22 22) u86 86) u91 91),(R (R Z7832 u64 64) u128 128),Z1163⟩,⟨Z2067,Z5571,Z2067,Z2067⟩,⟨Z2875,Z6742,Z2875,Z2875⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4182 u22 22) u86 86),(R (R Z7361 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1450,(R (R Z5191 u22 22) u86 86),Z1450,Z1450⟩,⟨Z2278,(R Z5773 u106 106),Z2278,Z2278⟩,⟨(R u57 Z3015 57),(R (R Z6868 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z595,(R Z4358 u91 91),(R (R Z7482 u64 64) u128 128),Z595⟩,⟨Z1706,Z5311,Z1706,Z1706⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6042,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3357,Z6967,Z3357,Z3357⟩⟩,⟨⟨(R Z885 u22 22),Z4656,(R (R Z7672 u64 64) u128 128),(R Z885 u22 22)⟩,⟨Z1937,(R Z5447 u91 91),Z1937,Z1937⟩,⟨Z2709,Z6418,Z2709,Z2709⟩,⟨Z3642,Z7089,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3879,(R (R Z7247 u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R u96 Z1213 96),(R (R Z5129 u22 22) u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 Z2093 57),(R Z5667 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2909 u128 128),Z6774,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4220,(R (R Z7394 u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R Z1497 u125 125),(R Z5217 u91 91),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2348,Z5802,Z2348,Z2348⟩,⟨Z3087,Z6895,Z3087,Z3087⟩⟩,⟨⟨(R u14 Z662 14),Z4472,Z7522,(R u14 Z662 14)⟩,⟨Z1779,(R Z5338 u90 90),Z1779,Z1779⟩,⟨Z2606,Z6150,Z2606,Z2606⟩,⟨Z3456,Z7004,Z3456,Z3456⟩⟩,⟨⟨(R Z968 u91 91),Z4698,Z7719,(R Z968 u91 91)⟩,⟨Z1967,(R (R Z5472 u91 91) u106 106),Z1967,Z1967⟩,⟨(R u53 Z2736 53),Z6514,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3713,(R (R Z7127 u64 64) u128 128),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3778,Z7152,(R u65 Z27 65)⟩,⟨(R u68 Z1013 68),(R (R Z5064 u22 22) u86 86),(R (R Z7768 u64 64) u128 128),(R u68 Z1013 68)⟩,⟨(R u111 Z2008 111),(R Z5508 u91 91),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2781 117),Z6658,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4133 u22 22) u86 86),Z7296,(R Z277 u86 86)⟩,⟨Z1305,(R (R (R Z5153 u22 22) u86 86) u106 106),Z1305,Z1305⟩,⟨Z2198,Z5700,Z2198,Z2198⟩,⟨(R u121 Z2943 121),Z6820,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z517,(R Z4288 u90 90),Z7430,Z517⟩,⟨(R u15 Z1573 15),Z5261,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u111 Z2433 111),Z5858,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3183,Z6921,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z716 15),Z4548,Z7589,(R u15 Z716 15)⟩,⟨(R u4 Z1828 4),(R Z5388 u90 90),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2661,Z6254,Z2661,Z2661⟩,⟨Z3550,Z7049,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3823,Z7182,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1134,(R (R (R Z5084 u22 22) u86 86) u90 90),Z7799,Z1134⟩,⟨Z2044,(R Z5544 u106 106),Z2044,Z2044⟩,⟨(R u53 Z2822 53),Z6725,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4164 u22 22) u86 86),Z7337,(R u4 Z335 4)⟩,⟨Z1396,(R (R Z5177 u22 22) u86 86),Z1396,Z1396⟩,⟨Z2245,Z5737,Z2245,Z2245⟩,⟨(R u121 Z2977 121),(R (R Z6847 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4322 u91 91),Z7463,(R u4 Z564 4)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5292,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u111 Z2481 111),Z5986,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6944,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4596,Z7633,(R (R Z806 u78 78) u79 79)⟩,⟨(R u68 Z1864 68),(R Z5413 u90 90),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2693,Z6334,Z2693,Z2693⟩,⟨Z3589,Z7071,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3860,Z7202,(R u68 Z161 68)⟩,⟨Z1172,(R (R Z5104 u22 22) u86 86),(R (R Z7842 u64 64) u128 128),Z1172⟩,⟨Z2072,Z5582,Z2072,Z2072⟩,⟨Z2882,(R (R Z6747 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4188 u22 22) u86 86),Z7365,(R u68 Z373 68)⟩,⟨Z1472,(R Z5197 u90 90),Z1472,Z1472⟩,⟨(R Z2290 u106 106),(R Z5779 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3036 121),Z6874,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4368 u91 91),Z7491,(R u109 Z644 109)⟩,⟨Z1729,(R (R Z5318 u90 90) u91 91),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6094,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3382,Z6973,Z3382,Z3382⟩⟩,⟨⟨(R Z914 u90 90),Z4671,(R (R Z7684 u64 64) u128 128),(R Z914 u90 90)⟩,⟨Z1945,(R Z5451 u91 91),Z1945,Z1945⟩,⟨Z2715,Z6442,Z2715,Z2715⟩,⟨Z3675,Z7099,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3883,Z7260,(R u1 Z182 1)⟩,⟨(R u96 Z1228 96),(R (R Z5134 u22 22) u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5671 u106 106),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2917 57),Z6779,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z436,Z4234,Z7400,Z436⟩,⟨(R u14 Z1506 14),Z5223,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2362,Z5811,Z2362,Z2362⟩,⟨Z3094,(R (R Z6900 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u14 Z666 14),Z4490,Z7533,(R u14 Z666 14)⟩,⟨Z1789,(R Z5356 u90 90),Z1789,Z1789⟩,⟨Z2610,(R (R Z6165 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3467,Z7012,Z3467,Z3467⟩⟩,⟨⟨(R u4 Z976 4),Z4706,Z7733,(R u4 Z976 4)⟩,⟨Z1971,(R Z5477 u91 91),Z1971,Z1971⟩,⟨(R u117 Z2741 117),Z6542,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3721,Z7132,Z3721,Z3721⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3729,Z7138,(R u1 Z13 1)⟩,⟨(R u4 Z986 4),Z4722,(R (R Z7740 u64 64) u128 128),(R u4 Z986 4)⟩,⟨Z1976,(R Z5490 u91 91),Z1976,Z1976⟩,⟨(R u117 Z2748 117),Z6594,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z3914 u91 91),Z7274,(R u65 Z212 65)⟩,⟨(R u57 Z1245 57),(R (R Z5139 u22 22) u86 86),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2149,Z5679,Z2149,Z2149⟩,⟨(R u57 Z2927 57),Z6785,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u14 Z453 14),Z4246,Z7411,(R u14 Z453 14)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),Z5229,(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨(R u14 Z2367 14),Z5839,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨Z3102,Z6906,Z3102,Z3102⟩⟩,⟨⟨(R u14 Z671 14),Z4500,Z7553,(R u14 Z671 14)⟩,⟨Z1805,(R Z5364 u90 90),Z1805,Z1805⟩,⟨Z2635,Z6186,Z2635,Z2635⟩,⟨Z3517,(R (R Z7026 u64 64) u128 128),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3787,Z7163,(R u65 Z32 65)⟩,⟨(R u53 Z1038 53),(R (R Z5071 u22 22) u86 86),(R (R Z7775 u64 64) u128 128),(R u53 Z1038 53)⟩,⟨(R u111 Z2014 111),Z5526,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R Z2805 u86 86),(R (R Z6685 u64 64) u128 128),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u15 Z295 15),(R (R Z4143 u22 22) u86 86),Z7301,(R u15 Z295 15)⟩,⟨Z1343,(R (R Z5159 u22 22) u86 86),Z1343,Z1343⟩,⟨(R u111 Z2216 111),(R Z5712 u106 106),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z2948 57),Z6829,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4298 u90 90),(R (R Z7443 u64 64) u128 128),(R (R Z544 u79 79) u91 91)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5270 u106 106),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u111 Z2444 111),Z5865,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R (R Z3207 u125 125) u128 128),Z6928,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z4564 u106 106),Z7601,(R (R u15 Z728 15) u47 47)⟩,⟨(R u4 Z1837 4),(R Z5401 u90 90),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2667,Z6286,Z2667,Z2667⟩,⟨Z3569,Z7058,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3830,Z7190,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1153,(R (R (R Z5091 u22 22) u86 86) u91 91),(R (R Z7814 u64 64) u128 128),Z1153⟩,⟨Z2053,Z5556,Z2053,Z2053⟩,⟨(R u117 Z2843 117),Z6734,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4170 u22 22) u86 86),Z7347,(R u4 Z346 4)⟩,⟨Z1418,(R (R Z5182 u22 22) u86 86),Z1418,Z1418⟩,⟨Z2256,Z5749,Z2256,Z2256⟩,⟨(R u57 Z3002 57),Z6854,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4332 u91 91) u106 106),Z7470,(R u68 Z581 68)⟩,⟨Z1659,Z5301,Z1659,Z1659⟩,⟨(R u111 Z2489 111),Z6010,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3337,Z6957,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z849 65),Z4608,(R (R Z7651 u64 64) u128 128),(R u65 Z849 65)⟩,⟨(R u117 Z1907 117),(R (R Z5421 u91 91) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2700,Z6362,Z2700,Z2700⟩,⟨Z3596,Z7076,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3868,(R (R Z7226 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1179,(R (R Z5110 u22 22) u86 86),Z1179,Z1179⟩,⟨Z2079,Z5659,Z2079,Z2079⟩,⟨Z2897,(R (R Z6763 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨Z387,(R Z4196 u91 91),Z7377,Z387⟩,⟨Z1479,(R Z5207 u90 90),Z1479,Z1479⟩,⟨(R u111 (R u109 Z2322 109) 111),(R Z5785 u106 106),(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,⟨Z3072,Z6885,Z3072,Z3072⟩⟩,⟨⟨(R u14 Z655 14),Z4396,(R (R Z7511 u64 64) u128 128),(R u14 Z655 14)⟩,⟨(R Z1760 u106 106),(R (R Z5326 u90 90) u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2582,Z6118,Z2582,Z2582⟩,⟨Z3420,Z6990,Z3420,Z3420⟩⟩,⟨⟨Z924,Z4679,Z7697,Z924⟩,⟨Z1959,(R Z5458 u91 91),Z1959,Z1959⟩,⟨(R u53 Z2722 53),Z6466,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3686,(R (R Z7117 u64 64) u128 128),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,Z7143,(R u65 Z20 65)⟩,⟨(R u68 Z999 68),Z4732,Z7750,(R u68 Z999 68)⟩,⟨(R Z1998 u47 47),(R Z5497 u91 91),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2754 53),(R (R Z6626 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4124 u22 22) u86 86),(R (R Z7282 u64 64) u128 128),(R u65 Z219 65)⟩,⟨(R u121 Z1280 121),(R (R Z5144 u22 22) u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2158,Z5692,Z2158,Z2158⟩,⟨(R u121 Z2932 121),Z6789,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4254 u90 90) u91 91),Z7418,(R (R Z490 u90 90) u106 106)⟩,⟨Z1566,Z5234,Z1566,Z1566⟩,⟨(R u109 Z2382 109),Z5845,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6911,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u14 Z677 14),Z4512,(R (R Z7566 u64 64) u128 128),(R u14 Z677 14)⟩,⟨Z1815,(R Z5371 u90 90),Z1815,Z1815⟩,⟨Z2646,Z6214,Z2646,Z2646⟩,⟨Z3540,(R (R Z7036 u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3793,(R (R Z7172 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z5076 u22 22) u86 86) u90 90),(R (R Z7786 u64 64) u128 128),(R u117 Z1062 117)⟩,⟨(R u111 Z2023 111),(R Z5532 u106 106),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u53 Z2809 53),(R (R Z6698 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z323,(R (R (R Z4149 u22 22) u86 86) u106 106),Z7311,Z323⟩,⟨Z1352,(R (R Z5163 u22 22) u86 86),Z1352,Z1352⟩,⟨Z2224,Z5718,Z2224,Z2224⟩,⟨(R u57 Z2952 57),Z6835,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4306 u90 90),(R (R Z7452 u64 64) u128 128),(R u4 Z551 4)⟩,⟨(R u96 Z1637 96),(R Z5274 u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2467,Z5954,Z2467,Z2467⟩,⟨(R (R Z3232 u47 47) u64 64),Z6935,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z758,(R Z4572 u106 106),Z7613,Z758⟩,⟨(R u68 Z1853 68),(R Z5405 u90 90),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2671,Z6302,Z2671,Z2671⟩,⟨Z3577,Z7063,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3837,Z7194,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1158,(R (R (R Z5096 u22 22) u86 86) u91 91),Z7823,Z1158⟩,⟨Z2062,Z5567,Z2062,Z2062⟩,⟨(R u117 Z2847 117),Z6739,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4178 u22 22) u86 86),Z7357,(R u4 Z353 4)⟩,⟨(R u96 Z1439 96),(R (R Z5187 u22 22) u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2268,(R Z5769 u106 106),Z2268,Z2268⟩,⟨(R u57 Z3012 57),Z6863,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4346 u91 91),(R (R Z7478 u64 64) u128 128),(R u68 Z589 68)⟩,⟨(R u65 Z1692 65),Z5306,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2506 u128 128),Z6030,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3352,Z6964,Z3352,Z3352⟩⟩,⟨⟨Z864,Z4620,Z7661,Z864⟩,⟨Z1924,(R Z5428 u91 91),Z1924,Z1924⟩,⟨Z2705,Z6402,Z2705,Z2705⟩,⟨Z3633,(R (R Z7081 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3876,Z7238,(R u68 Z170 68)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5114 u22 22) u86 86),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2083,(R Z5663 u106 106),Z2083,Z2083⟩,⟨(R Z2906 u128 128),Z6769,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4210,(R (R Z7387 u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1487,(R Z5213 u91 91),Z1487,Z1487⟩,⟨(R u111 (R u109 Z2334 109) 111),Z5797,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,⟨Z3076,Z6890,Z3076,Z3076⟩⟩,⟨⟨(R u14 Z659 14),Z4410,Z7516,(R u14 Z659 14)⟩,⟨(R Z1764 u106 106),(R Z5331 u90 90),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2599,Z6130,Z2599,Z2599⟩,⟨Z3428,Z6999,Z3428,Z3428⟩⟩,⟨⟨(R Z964 u91 91),Z4688,Z7706,(R Z964 u91 91)⟩,⟨Z1964,(R (R Z5468 u91 91) u106 106),Z1964,Z1964⟩,⟨(R u53 Z2729 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3708,Z7122,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,Z7148,(R u65 Z24 65)⟩,⟨(R u68 Z1008 68),(R (R Z5061 u22 22) u86 86),Z7759,(R u68 Z1008 68)⟩,⟨Z2004,(R Z5504 u91 91),Z2004,Z2004⟩,⟨(R u53 Z2759 53),Z6646,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u14 Z243 14),(R (R (R Z4129 u22 22) u86 86) u91 91),(R (R Z7292 u64 64) u128 128),(R u14 Z243 14)⟩,⟨Z1299,(R (R (R Z5150 u22 22) u86 86) u106 106),Z1299,Z1299⟩,⟨Z2189,Z5697,Z2189,Z2189⟩,⟨(R u121 Z2937 121),(R (R Z6805 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4272 u90 90),Z7425,(R u15 Z500 15)⟩,⟨(R u15 Z1570 15),Z5254,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u111 (R u109 Z2429 109) 111),Z5852,(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,⟨(R Z3180 u64 64),(R (R Z6916 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z710 15),Z4532,Z7579,(R u15 Z710 15)⟩,⟨(R u4 Z1822 4),(R Z5383 u90 90),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2658,Z6234,Z2658,Z2658⟩,⟨Z3546,Z7042,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3801,Z7178,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z5081 u22 22) u86 86) u90 90),(R (R Z7793 u64 64) u128 128),(R u117 Z1069 117)⟩,⟨Z2033,Z5539,Z2033,Z2033⟩,⟨(R u53 Z2819 53),Z6716,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4155 u22 22) u86 86),(R (R Z7331 u64 64) u128 128),(R Z332 u79 79)⟩,⟨Z1364,(R (R Z5174 u22 22) u86 86),Z1364,Z1364⟩,⟨Z2239,Z5733,Z2239,Z2239⟩,⟨(R u57 Z2956 57),Z6843,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4311 u90 90),Z7457,(R u4 Z560 4)⟩,⟨(R u96 Z1644 96),Z5282,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2477 u47 47) u64 64),Z5970,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨(R Z3237 u47 47),Z6940,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4580 u106 106),(R (R Z7626 u64 64) u128 128),(R u15 Z767 15)⟩,⟨(R u68 Z1860 68),(R Z5410 u90 90),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2689,Z6322,Z2689,Z2689⟩,⟨Z3583,Z7068,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3854,Z7198,(R u4 Z158 4)⟩,⟨Z1165,(R (R (R Z5100 u22 22) u86 86) u91 91),Z7835,Z1165⟩,⟨Z2068,Z5573,Z2068,Z2068⟩,⟨Z2878,Z6743,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4184 u22 22) u86 86),Z7362,(R u68 Z367 68)⟩,⟨Z1469,(R (R Z5192 u22 22) u86 86),Z1469,Z1469⟩,⟨Z2285,(R Z5774 u106 106),Z2285,Z2285⟩,⟨(R u121 Z3026 121),Z6869,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z599,(R Z4362 u91 91),Z7484,Z599⟩,⟨Z1712,Z5312,Z1712,Z1712⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6054,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3359,Z6969,Z3359,Z3359⟩⟩,⟨⟨(R Z887 u22 22),Z4658,Z7674,(R Z887 u22 22)⟩,⟨Z1939,(R Z5448 u91 91),Z1939,Z1939⟩,⟨Z2710,Z6422,Z2710,Z2710⟩,⟨Z3644,(R (R Z7094 u64 64) u128 128),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3880,Z7253,(R u68 Z174 68)⟩,⟨(R u96 Z1216 96),(R (R Z5131 u22 22) u86 86),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5668 u106 106),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R Z2910 u128 128),Z6775,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4226,(R (R Z7397 u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R Z1498 u125 125),(R Z5219 u91 91),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2359,Z5806,Z2359,Z2359⟩,⟨Z3088,Z6896,Z3088,Z3088⟩⟩,⟨⟨(R u14 Z663 14),(R Z4476 u106 106),Z7525,(R u14 Z663 14)⟩,⟨Z1782,(R Z5339 u90 90),Z1782,Z1782⟩,⟨Z2607,Z6153,Z2607,Z2607⟩,⟨Z3460,Z7005,Z3460,Z3460⟩⟩,⟨⟨(R Z969 u91 91),Z4700,(R (R Z7722 u64 64) u128 128),(R Z969 u91 91)⟩,⟨Z1968,(R Z5474 u91 91),Z1968,Z1968⟩,⟨(R u117 Z2737 117),(R (R Z6529 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3716,Z7128,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3780,Z7154,(R u65 Z28 65)⟩,⟨(R u68 Z1015 68),(R (R Z5066 u22 22) u86 86),Z7770,(R u68 Z1015 68)⟩,⟨Z2009,Z5521,Z2009,Z2009⟩,⟨(R u117 Z2782 117),Z6666,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z4134 u22 22) u86 86),Z7297,(R (R Z279 u78 78) u86 86)⟩,⟨Z1310,(R (R (R Z5154 u22 22) u86 86) u106 106),Z1310,Z1310⟩,⟨(R Z2210 u47 47),Z5704,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2944 121),Z6821,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z523,(R Z4290 u90 90),(R (R Z7433 u64 64) u128 128),Z523⟩,⟨(R u96 Z1581 96),Z5263,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u111 Z2435 111),Z5859,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3203,Z6923,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z717 15),Z4552,Z7593,(R u15 Z717 15)⟩,⟨(R u4 Z1831 4),(R Z5389 u90 90),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2662,Z6266,Z2662,Z2662⟩,⟨Z3563,(R (R Z7052 u64 64) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z88,Z3826,Z7183,Z88⟩,⟨Z1135,(R (R (R Z5086 u22 22) u86 86) u90 90),(R (R Z7802 u64 64) u128 128),Z1135⟩,⟨Z2045,(R Z5547 u106 106),Z2045,Z2045⟩,⟨(R u117 Z2833 117),Z6727,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4165 u22 22) u86 86),Z7339,(R u4 Z339 4)⟩,⟨Z1398,(R (R Z5178 u22 22) u86 86),Z1398,Z1398⟩,⟨Z2247,Z5740,Z2247,Z2247⟩,⟨(R (R Z2998 u90 90) u106 106),Z6848,(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4324 u91 91),Z7464,(R u4 Z566 4)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5293,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u111 Z2482 111),Z5990,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3317,(R (R Z6945 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z817 1),Z4599,Z7639,(R u1 Z817 1)⟩,⟨(R u53 Z1874 53),(R Z5414 u90 90),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2694,Z6342,Z2694,Z2694⟩,⟨Z3591,Z7072,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3861,Z7206,(R u68 Z162 68)⟩,⟨Z1175,(R (R (R Z5105 u22 22) u86 86) u106 106),Z7844,Z1175⟩,⟨Z2073,Z5583,Z2073,Z2073⟩,⟨(R Z2883 u64 64),Z6749,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4190 u90 90),Z7366,(R u68 Z377 68)⟩,⟨Z1473,(R Z5201 u90 90),Z1473,Z1473⟩,⟨(R Z2291 u106 106),(R Z5780 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z3037 121),(R (R Z6877 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u109 Z645 109),Z4376,Z7492,(R u109 Z645 109)⟩,⟨Z1734,(R (R Z5320 u90 90) u91 91),Z1734,Z1734⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6098 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3385,Z6976,Z3385,Z3385⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z4672,Z7689,(R (R Z915 u86 86) u90 90)⟩,⟨Z1948,(R Z5452 u91 91),Z1948,Z1948⟩,⟨Z2716,(R (R Z6446 u64 64) u128 128),Z2716,Z2716⟩,⟨Z3677,Z7102,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3884,Z7261,(R u65 Z202 65)⟩,⟨(R Z1231 u86 86),(R (R Z5135 u22 22) u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2137,Z5673,Z2137,Z2137⟩,⟨(R u57 Z2918 57),Z6781,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z440,Z4238,Z7402,Z440⟩,⟨Z1507,Z5224,Z1507,Z1507⟩,⟨(R u14 Z2363 14),Z5812,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3098,Z6901,Z3098,Z3098⟩⟩,⟨⟨(R u14 Z667 14),Z4492,Z7537,(R u14 Z667 14)⟩,⟨Z1797,(R Z5359 u90 90),Z1797,Z1797⟩,⟨Z2611,(R (R Z6166 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3489,(R (R Z7015 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u4 Z978 4),Z4708,Z7735,(R u4 Z978 4)⟩,⟨Z1972,(R Z5478 u91 91),Z1972,Z1972⟩,⟨(R u117 Z2742 117),Z6554,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3722,Z7133,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3730,Z7139,(R u1 Z15 1)⟩,⟨(R u4 Z987 4),Z4724,Z7743,(R u4 Z987 4)⟩,⟨Z1977,(R Z5492 u91 91),Z1977,Z1977⟩,⟨(R u117 Z2751 117),(R (R Z6597 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3930,Z7276,(R u65 Z213 65)⟩,⟨(R u57 Z1248 57),(R (R Z5141 u22 22) u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2151,Z5687,Z2151,Z2151⟩,⟨(R u57 Z2928 57),Z6786,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u14 Z459 14),Z4248,Z7412,(R u14 Z459 14)⟩,⟨Z1553,Z5231,Z1553,Z1553⟩,⟨(R u14 Z2368 14),Z5841,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R Z3103 u128 128),Z6908,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u14 Z672 14),Z4504,(R (R Z7556 u64 64) u128 128),(R u14 Z672 14)⟩,⟨Z1808,(R Z5366 u90 90),Z1808,Z1808⟩,⟨Z2636,Z6190,Z2636,Z2636⟩,⟨Z3536,Z7027,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3789,(R (R Z7166 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u53 Z1041 53),(R (R Z5072 u22 22) u86 86),Z7777,(R u53 Z1041 53)⟩,⟨(R u111 Z2018 111),Z5528,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z2806,(R (R Z6686 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4144 u22 22) u86 86),Z7302,(R u15 Z301 15)⟩,⟨Z1346,(R (R Z5160 u22 22) u86 86),Z1346,Z1346⟩,⟨(R u111 Z2220 111),(R Z5713 u106 106),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z2949 57),Z6830,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4299 u90 90),Z7444,(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 Z1633 96),(R Z5271 u106 106),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u111 (R Z2452 u79 79) 111),Z5866,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R Z6931 u64 64) u128 128),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z4567 u106 106),Z7603,(R (R u15 Z729 15) u47 47)⟩,⟨(R u4 Z1838 4),(R Z5402 u90 90),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2668,(R (R Z6290 u64 64) u128 128),Z2668,Z2668⟩,⟨Z3570,Z7059,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3832,Z7191,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1154,(R (R (R (R Z5092 u22 22) u86 86) u91 91) u106 106),(R (R Z7817 u64 64) u128 128),Z1154⟩,⟨Z2055,Z5557,Z2055,Z2055⟩,⟨(R u117 Z2844 117),Z6736,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4171 u22 22) u86 86),Z7349,(R u4 Z347 4)⟩,⟨(R Z1419 u32 32),(R (R Z5183 u22 22) u86 86),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2264,(R Z5757 u106 106),Z2264,Z2264⟩,⟨(R u57 Z3003 57),(R (R Z6855 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4334 u91 91),(R (R Z7473 u64 64) u128 128),(R u68 Z583 68)⟩,⟨(R u1 Z1663 1),Z5302,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2491,Z6014,Z2491,Z2491⟩,⟨Z3339,(R (R Z6958 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z851 65),Z4610,Z7652,(R u65 Z851 65)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5422 u91 91),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2701,Z6374,Z2701,Z2701⟩,⟨Z3613,Z7077,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3873,Z7228,(R u68 Z167 68)⟩,⟨Z1180,(R (R Z5111 u22 22) u86 86),Z1180,Z1180⟩,⟨Z2080,Z5660,Z2080,Z2080⟩,⟨Z2898,Z6764,Z2898,Z2898⟩⟩,⟨⟨(R u1 Z389 1),Z4198,Z7379,(R u1 Z389 1)⟩,⟨Z1481,(R Z5208 u91 91),Z1481,Z1481⟩,⟨(R u111 (R u109 Z2323 109) 111),(R Z5786 u106 106),(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨(R Z3073 u64 64),Z6886,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u14 Z656 14),Z4399,Z7512,(R u14 Z656 14)⟩,⟨Z1761,(R Z5328 u90 90),Z1761,Z1761⟩,⟨Z2585,Z6119,Z2585,Z2585⟩,⟨Z3422,(R (R Z6991 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨Z930,Z4680,Z7700,Z930⟩,⟨Z1961,(R Z5461 u91 91),Z1961,Z1961⟩,⟨(R u53 Z2724 53),Z6470,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3691,Z7118,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R (R Z7144 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u68 Z1002 68),(R (R (R Z5057 u22 22) u86 86) u90 90),(R (R Z7753 u64 64) u128 128),(R u68 Z1002 68)⟩,⟨(R Z2001 u47 47),(R Z5498 u91 91),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2755 53),Z6630,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z225,(R (R (R Z4125 u22 22) u86 86) u90 90),Z7283,Z225⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5146 u22 22) u86 86),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2159,Z5693,Z2159,Z2159⟩,⟨(R u121 Z2933 121),(R (R Z6792 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4258 u90 90),Z7419,(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u15 Z1567 15),Z5247,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2388,Z5846,Z2388,Z2388⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6912,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4516 u106 106),Z7568,(R u15 Z706 15)⟩,⟨Z1816,(R (R Z5376 u90 90) u106 106),Z1816,Z1816⟩,⟨Z2647,Z6218,Z2647,Z2647⟩,⟨Z3542,Z7037,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3795,Z7173,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1064 117),(R (R (R Z5077 u22 22) u86 86) u90 90),Z7787,(R u117 Z1064 117)⟩,⟨Z2026,Z5535,Z2026,Z2026⟩,⟨(R u53 Z2810 53),(R (R Z6710 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z328 u79 79),(R (R (R Z4150 u22 22) u86 86) u106 106),(R (R Z7319 u64 64) u128 128),(R Z328 u79 79)⟩,⟨Z1353,(R (R Z5164 u22 22) u86 86),Z1353,Z1353⟩,⟨(R u111 Z2228 111),Z5721,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z2953 57),(R (R Z6838 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4308 u90 90),Z7453,(R u4 Z554 4)⟩,⟨(R u96 Z1638 96),(R Z5275 u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2469,Z5958,Z2469,Z2469⟩,⟨(R Z3233 u64 64),Z6936,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R Z4576 u106 106),(R (R Z7617 u64 64) u128 128),(R u15 (R u14 Z759 14) 15)⟩,⟨(R u68 Z1854 68),(R Z5407 u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2675,Z6306,Z2675,Z2675⟩,⟨Z3578,Z7064,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3839,Z7195,(R u4 Z152 4)⟩,⟨Z1160,(R (R (R Z5097 u22 22) u86 86) u91 91),(R (R Z7826 u64 64) u128 128),Z1160⟩,⟨Z2064,Z5568,Z2064,Z2064⟩,⟨(R u117 Z2848 117),Z6740,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4180 u22 22) u86 86),Z7358,(R u68 Z361 68)⟩,⟨(R (R Z1444 u90 90) u91 91),(R (R Z5188 u22 22) u86 86),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2274,(R Z5770 u106 106),Z2274,Z2274⟩,⟨(R u57 Z3013 57),Z6864,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4350 u91 91),Z7479,(R u68 Z590 68)⟩,⟨(R u65 Z1694 65),Z5308,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6034,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3353,Z6965,Z3353,Z3353⟩⟩,⟨⟨Z873,Z4650,Z7663,Z873⟩,⟨Z1931,(R Z5430 u91 91),Z1931,Z1931⟩,⟨Z2706,Z6406,Z2706,Z2706⟩,⟨Z3637,Z7086,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3877,Z7239,(R u68 Z171 68)⟩,⟨(R Z1207 u32 32),(R (R Z5127 u22 22) u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2086 57),(R Z5665 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2907 u128 128),Z6770,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4216 u106 106),Z7388,(R u65 Z422 65)⟩,⟨(R Z1495 u125 125),(R Z5215 u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u111 (R u109 Z2336 109) 111),Z5798,(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨(R Z3078 u64 64),Z6891,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u14 Z660 14),Z4414,Z7518,(R u14 Z660 14)⟩,⟨Z1765,(R Z5333 u90 90),Z1765,Z1765⟩,⟨Z2601,Z6142,Z2601,Z2601⟩,⟨Z3430,(R (R Z7000 u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨Z966,Z4694,Z7712,Z966⟩,⟨Z1965,(R (R Z5469 u91 91) u106 106),Z1965,Z1965⟩,⟨(R u53 Z2732 53),Z6494,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3710,Z7123,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3775,Z7150,(R u65 Z25 65)⟩,⟨(R u68 Z1010 68),(R (R Z5062 u22 22) u86 86),(R (R Z7762 u64 64) u128 128),(R u68 Z1010 68)⟩,⟨(R u111 Z2005 111),(R Z5505 u91 91),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u53 Z2761 53),(R (R Z6650 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z251 u22 22),(R (R (R Z4130 u22 22) u86 86) u91 91),Z7294,(R Z251 u22 22)⟩,⟨Z1300,(R (R (R Z5151 u22 22) u86 86) u106 106),Z1300,Z1300⟩,⟨Z2191,Z5698,Z2191,Z2191⟩,⟨(R u121 Z2938 121),Z6808,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z506 15),(R (R Z4274 u90 90) u106 106),Z7428,(R u15 Z506 15)⟩,⟨Z1571,Z5256,Z1571,Z1571⟩,⟨(R u111 (R u109 Z2430 109) 111),Z5855,(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,⟨(R Z3181 u64 64),Z6917,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u15 Z711 15),Z4542,(R (R Z7587 u64 64) u128 128),(R u15 Z711 15)⟩,⟨(R u4 Z1825 4),(R Z5384 u90 90),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2659,Z6246,Z2659,Z2659⟩,⟨Z3547,Z7044,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3803,Z7179,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1070 u86 86),(R (R (R Z5082 u22 22) u86 86) u90 90),(R (R Z7796 u64 64) u128 128),(R Z1070 u86 86)⟩,⟨Z2038,Z5540,Z2038,Z2038⟩,⟨(R u53 Z2820 53),Z6719,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4156 u22 22) u86 86),Z7334,(R Z333 u79 79)⟩,⟨Z1367,(R (R Z5175 u22 22) u86 86),Z1367,Z1367⟩,⟨Z2242,Z5734,Z2242,Z2242⟩,⟨(R u121 Z2973 121),Z6844,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4314 u91 91),Z7459,(R u4 Z561 4)⟩,⟨(R u96 Z1646 96),Z5283,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2478 u47 47) u64 64),Z5974,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨(R u111 Z3256 111),Z6941,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4582 u106 106),(R (R Z7629 u64 64) u128 128),(R u96 Z803 96)⟩,⟨(R u68 Z1862 68),(R Z5411 u90 90),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2690,Z6326,Z2690,Z2690⟩,⟨Z3585,Z7069,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3858,Z7200,(R u68 Z159 68)⟩,⟨Z1166,(R (R (R Z5101 u22 22) u86 86) u91 91),(R (R Z7836 u64 64) u128 128),Z1166⟩,⟨Z2070,Z5575,Z2070,Z2070⟩,⟨(R Z2880 u64 64),Z6744,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4186 u22 22) u86 86),Z7363,(R u68 Z371 68)⟩,⟨Z1470,(R (R Z5193 u90 90) u91 91),Z1470,Z1470⟩,⟨Z2287,(R Z5775 u106 106),Z2287,Z2287⟩,⟨(R u121 Z3027 121),Z6870,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R Z4364 u91 91),(R (R Z7485 u64 64) u128 128),(R u15 (R u14 Z602 14) 15)⟩,⟨Z1718,(R (R Z5313 u90 90) u91 91),Z1718,Z1718⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6062,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3373,(R (R Z6970 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z4660,(R (R Z7677 u64 64) u128 128),(R (R Z911 u86 86) u90 90)⟩,⟨Z1942,(R Z5449 u91 91),Z1942,Z1942⟩,⟨Z2713,Z6430,Z2713,Z2713⟩,⟨Z3647,Z7096,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3881,(R (R Z7256 u64 64) u128 128),(R u1 Z176 1)⟩,⟨(R u96 Z1217 96),(R (R Z5132 u22 22) u86 86),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 Z2125 121),(R Z5669 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2911 u128 128),Z6777,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4228,Z7398,(R u65 Z430 65)⟩,⟨(R Z1499 u125 125),(R Z5220 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2360,Z5807,Z2360,Z2360⟩,⟨Z3092,Z6897,Z3092,Z3092⟩⟩,⟨⟨(R u14 Z664 14),Z4480,(R (R Z7530 u64 64) u128 128),(R u14 Z664 14)⟩,⟨Z1787,(R Z5352 u90 90),Z1787,Z1787⟩,⟨Z2608,Z6154,Z2608,Z2608⟩,⟨Z3462,Z7007,Z3462,Z3462⟩⟩,⟨⟨Z970,Z4702,(R (R Z7726 u64 64) u128 128),Z970⟩,⟨Z1969,(R Z5475 u91 91),Z1969,Z1969⟩,⟨(R u117 Z2738 117),(R (R Z6530 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3718,Z7129,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3782,(R (R Z7157 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u68 Z1016 68),(R (R Z5067 u22 22) u86 86),Z7771,(R u68 Z1016 68)⟩,⟨Z2010,(R Z5522 u106 106),Z2010,Z2010⟩,⟨(R u117 Z2784 117),(R (R Z6670 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z4136 u22 22) u86 86),Z7298,(R (R Z280 u78 78) u86 86)⟩,⟨Z1311,(R (R (R Z5155 u22 22) u86 86) u106 106),Z1311,Z1311⟩,⟨(R Z2212 u47 47),Z5705,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R u121 Z2945 121) u125 125),Z6823,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4291 u90 90),Z7435,(R (R Z540 u79 79) u91 91)⟩,⟨(R u96 Z1583 96),Z5264,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u111 (R u109 Z2438 109) 111),Z5860,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,⟨Z3204,Z6924,Z3204,Z3204⟩⟩,⟨⟨(R u15 Z719 15),(R Z4554 u106 106),(R (R Z7596 u64 64) u128 128),(R u15 Z719 15)⟩,⟨(R u4 Z1833 4),(R Z5397 u90 90),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2663,Z6270,Z2663,Z2663⟩,⟨Z3564,Z7053,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3827,Z7184,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1137,(R (R (R Z5087 u22 22) u86 86) u90 90),Z7804,Z1137⟩,⟨Z2047,(R Z5549 u106 106),Z2047,Z2047⟩,⟨(R u117 Z2834 117),(R (R Z6730 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4166 u22 22) u86 86),(R (R Z7342 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1403,(R (R Z5179 u22 22) u86 86),Z1403,Z1403⟩,⟨Z2248,Z5741,Z2248,Z2248⟩,⟨Z2999,Z6850,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z574 68),(R Z4326 u91 91),(R (R Z7467 u64 64) u128 128),(R u68 Z574 68)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5294,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u111 Z2484 111),Z5994,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3325,Z6946,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z840 65),Z4600,(R (R Z7642 u64 64) u128 128),(R u65 Z840 65)⟩,⟨(R u117 Z1900 117),(R Z5417 u90 90),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2697,(R (R Z6346 u64 64) u128 128),Z2697,Z2697⟩,⟨Z3593,Z7073,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3862,(R (R Z7214 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1176,(R (R Z5106 u22 22) u86 86),(R (R Z7845 u64 64) u128 128),Z1176⟩,⟨Z2076,Z5584,Z2076,Z2076⟩,⟨Z2891,Z6754,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z378 68),(R Z4193 u91 91),(R (R Z7369 u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1474,(R Z5204 u90 90),Z1474,Z1474⟩,⟨(R Z2292 u106 106),(R Z5781 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z3039 121),(R (R Z6880 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4378,(R (R Z7500 u64 64) u128 128),(R (R Z646 u78 78) u79 79)⟩,⟨Z1736,(R (R Z5323 u90 90) u91 91),Z1736,Z1736⟩,⟨Z2560,Z6106,Z2560,Z2560⟩,⟨Z3413,Z6978,Z3413,Z3413⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),Z4674,Z7691,(R (R Z916 u86 86) u90 90)⟩,⟨Z1954,(R (R Z5454 u91 91) u106 106),Z1954,Z1954⟩,⟨Z2717,Z6450,Z2717,Z2717⟩,⟨Z3682,Z7109,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3885,Z7263,(R u65 Z206 65)⟩,⟨Z1235,(R (R Z5136 u22 22) u86 86),Z1235,Z1235⟩,⟨Z2138,Z5675,Z2138,Z2138⟩,⟨(R u57 Z2920 57),Z6782,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u14 Z446 14),Z4240,Z7405,(R u14 Z446 14)⟩,⟨(R u14 Z1510 14),(R Z5225 u106 106),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u14 Z2364 14),Z5813,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R Z3099 u128 128),Z6902,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u14 Z668 14),Z4494,(R (R Z7538 u64 64) u128 128),(R u14 Z668 14)⟩,⟨Z1799,(R Z5360 u90 90),Z1799,Z1799⟩,⟨Z2613,Z6170,Z2613,Z2613⟩,⟨Z3491,Z7016,Z3491,Z3491⟩⟩,⟨⟨(R u4 Z980 4),Z4712,Z7736,(R u4 Z980 4)⟩,⟨Z1973,(R Z5479 u91 91),Z1973,Z1973⟩,⟨(R u117 Z2744 117),Z6562,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3725,Z7135,Z3725,Z3725⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35184 ok35184)
