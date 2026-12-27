import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s40595 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3383707) (lf 7674737355146901635140) (lf 90117)) (node (lf 127005338427555) (lf 963869285229969460) (lf 127005338427555) (lf 127005338427555)) (node (lf 11953832472922519257092) (lf 9371954894725486215220) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 17114587351) (lf 6936696429023057936404) (lf 17114587351) (lf 17114587351))) (node (node (lf 1138699) (lf 3440955) (lf 1138699) (lf 1138699)) (node (lf 103915460059277) (lf 95662612267036) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966988943) (lf 846767996055027750) (lf 14966988943) (lf 14966988943)) (node (lf 66528037642313) (lf 7674674279463350894614) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1812127763) (lf 3391851) (lf 1812127763) (lf 1812127763)) (node (lf 12148170899) (lf 139649654702126) (lf 12148170899) (lf 12148170899)) (node (lf 134705007239381) (lf 7674539165976971395084) (lf 134705007239381) (lf 134705007239381)) (node (lf 1958063) (lf 7010510433512864399392) (lf 1958063) (lf 1958063))) (node (node (lf 10404368996933625331722) (lf 12483354682) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 103916399648923) (lf 810742496027377708) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709622509781) (lf 6936651389728249266190) (lf 123709622509781) (lf 123709622509781)) (node (lf 16712130775) (lf 990906278371524646) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1204363) (lf 3326223) (lf 1204363) (lf 1204363)) (node (lf 7046897705) (lf 119855693643852) (lf 7046897705) (lf 7046897705)) (node (lf 127008023060679) (lf 1144046255204073548) (lf 127008023060679) (lf 127008023060679)) (node (lf 123710025179297) (lf 7010555462912068419604) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 13624369291) (lf 3227975) (lf 13624369291) (lf 13624369291)) (node (lf 1433647) (lf 1116994970222805020) (lf 1433647) (lf 1433647)) (node (lf 62127843418129) (lf 999902478013808700) (lf 62127843418129) (lf 62127843418129)) (node (lf 16712016041) (lf 7969930271034297679894) (lf 16712016041) (lf 16712016041))) (node (node (lf 46732801187861) (lf 3449251) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 126456320278586) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775721043) (lf 6936714439023520940044) (lf 52232775721043) (lf 52232775721043)) (node (lf 8892402629997261095088) (lf 8560118000500578123808) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 33537319477269) (lf 15033491552) (lf 33537319477269) (lf 33537319477269)) (node (lf 4094124061) (lf 9150548925446248644652) (lf 4094124061) (lf 4094124061)) (node (lf 9150593986187843240136) (lf 6789194530728616263694) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 136905775325369) (lf 8191210149419573297200) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 122887) (lf 3211553) (lf 122887) (lf 122887)) (node (lf 3959791659) (lf 1117010363385823237) (lf 3959791659) (lf 3959791659)) (node (lf 7047159881) (lf 9372062999808240975958) (lf 7047159881) (lf 7047159881)) (node (lf 811043) (lf 990899680093700116) (lf 811043) (lf 811043))) (node (node (lf 1215980696489771014) (lf 3178841) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 8781505959783715651750) (lf 1144031961552699420) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5704933443) (lf 990869992742436876) (lf 5704933443) (lf 5704933443)) (node (lf 2056431) (lf 6936714446720102334490) (lf 2056431) (lf 2056431))) (node (node (lf 118207768879251) (lf 3539327) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228325399) (lf 131955623329876) (lf 4228325399) (lf 4228325399)) (node (lf 135804653084887) (lf 6936804511016068513804) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023635) (lf 990910676015448096) (lf 2023635) (lf 2023635))) (node (node (lf 2617548835) (lf 17046757502) (lf 2617548835) (lf 2617548835)) (node (lf 12819325103) (lf 9150422825756193669166) (lf 12819325103) (lf 12819325103)) (node (lf 122610379350171) (lf 8560181040999756775438) (lf 122610379350171) (lf 122610379350171)) (node (lf 208914994790460) (lf 8191291218610912624696) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 1106053) (lf 3522861) (lf 1106053) (lf 1106053)) (node (lf 26941055131685) (lf 14227767324) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663115) (lf 675621314609987604) (lf 1663115) (lf 1663115)) (node (lf 108203214782563847118798886) (lf 6936696430122569564182) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5436088337) (lf 3375457) (lf 5436088337) (lf 5436088337)) (node (lf 16174686383) (lf 119858310889516) (lf 16174686383) (lf 16174686383)) (node (lf 1744981) (lf 5682272791614206427148) (lf 1744981) (lf 1744981)) (node (lf 1941677) (lf 7231970438291049119770) (lf 1941677) (lf 1941677))) (node (node (lf 10268893333) (lf 131950321729564) (lf 10268893333) (lf 10268893333)) (node (lf 11511308765289616048152) (lf 136354475212896) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076798002144061472918) (lf 7969930265536739541004) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007253) (lf 8560081975002093977638) (lf 2007253) (lf 2007253))) (node (node (lf 11342749859) (lf 837765197128482862) (lf 11342749859) (lf 11342749859)) (node (lf 12416589985) (lf 8855473078959908634670) (lf 12416589985) (lf 12416589985)) (node (lf 14832845012) (lf 6051225691885624573972) (lf 14832845012) (lf 14832845012)) (node (lf 9408965512754617893054) (lf 7969930291925018607676) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 286727) (lf 3260681) (lf 8560262135479863541828) (lf 286727)) (node (lf 1035923583082487942) (lf 1144013270325116980) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14295802051) (lf 1080966172667117626) (lf 14295802051) (lf 14295802051)) (node (lf 53332690018337) (lf 7969714097152671875092) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 5033271307) (lf 3244351) (lf 5033271307) (lf 5033271307)) (node (lf 103915728511117) (lf 1080959575597105180) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966907023) (lf 138003474677808) (lf 14966907023) (lf 14966907023)) (node (lf 13282196226605859799080) (lf 7305757412386998288406) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 14161191059) (lf 3408241) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 117659824472116) (lf 1482805) (lf 1482805)) (node (lf 134704738771093) (lf 8559982881516640485388) (lf 134704738771093) (lf 134704738771093)) (node (lf 13577312605488510992432) (lf 6936768493214165762080) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 119857170497674) (lf 14228168788) (lf 119857170497674) (lf 119857170497674)) (node (lf 102816351084699) (lf 9371756731943835041836) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709622509769) (lf 6936669404126758780942) (lf 123709622509769) (lf 123709622509769)) (node (lf 1144050661371723990) (lf 6936804530807277813808) (lf 1144050661371723990) (lf 1144050661371723990)))) (node (node (node (lf 1597587) (lf 3277077) (lf 1597587) (lf 1597587)) (node (lf 12416524455) (lf 963886877416013908) (lf 12416524455) (lf 12416524455)) (node (lf 15503909063) (lf 9371909876321398472788) (lf 15503909063) (lf 15503909063)) (node (lf 15101305049) (lf 7010591491709087449108) (lf 15101305049) (lf 15101305049))) (node (node (lf 24740957888523) (lf 3375437) (lf 24740957888523) (lf 24740957888523)) (node (lf 34637770711055) (lf 119852807847964) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396716473473078722576) (lf 138003474792510) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 893003) (lf 999920073622405142) (lf 893003) (lf 893003))) (node (node (lf 83418980840616371656237060) (lf 3391869) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702591025301) (lf 14227767372) (lf 134702591025301) (lf 134702591025301)) (node (lf 65427317923927) (lf 990882087370522636) (lf 65427317923927) (lf 65427317923927)) (node (lf 958515) (lf 990895282852429856) (lf 958515) (lf 958515))) (node (node (lf 10478020865789331144716) (lf 15436144742) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094009373) (lf 9372026947921477763116) (lf 4094009373) (lf 4094009373)) (node (lf 9150593986187843141784) (lf 7674638246268285353998) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905641238745) (lf 990906279042613296) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1171591) (lf 3178789) (lf 1171591) (lf 1171591)) (node (lf 3959775243) (lf 1080987064797626464) (lf 3959775243) (lf 3959775243)) (node (lf 15638012103) (lf 8855473106447699329120) (lf 15638012103) (lf 15638012103)) (node (lf 16443580581) (lf 8191327227616722354196) (lf 16443580581) (lf 16443580581))) (node (node (lf 11745239183) (lf 3293529) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 1080987063388209180) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107586627) (lf 6051198665889813790732) (lf 6107586627) (lf 6107586627)) (node (lf 2056363) (lf 7969741122048971030554) (lf 2056363) (lf 2056363))) (node (node (lf 117657878806662) (lf 229383) (lf 117657878806662) (lf 117657878806662)) (node (lf 3422871575) (lf 123159664394326) (lf 3422871575) (lf 3422871575)) (node (lf 135804250415255) (lf 8191183108030599725068) (lf 135804250415255) (lf 135804250415255)) (node (lf 1728691) (lf 6936768495413189017636) (lf 1728691) (lf 1728691))) (node (node (lf 11476983971) (lf 94566926090284) (lf 11476983971) (lf 11476983971)) (node (lf 139650796044462) (lf 8855392014166615818286) (lf 139650796044462) (lf 139650796044462)) (node (lf 122610245066907) (lf 5682272796012252938260) (lf 122610245066907) (lf 122610245066907)) (node (lf 2089087) (lf 1044956072177893432) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1646727) (lf 3211569) (lf 1646727) (lf 1646727)) (node (lf 33538393350157) (lf 15435874332) (lf 33538393350157) (lf 33538393350157)) (node (lf 12249124497688531386436) (lf 138003474448404) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 131407277777063) (lf 990879889018322966) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11879456911) (lf 3514795) (lf 11879456911) (lf 11879456911)) (node (lf 16174686381) (lf 136350985551916) (lf 16174686381) (lf 16174686381)) (node (lf 12544182333624451366932) (lf 6936651388628737638412) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7584210991) (lf 8560136011600552755226) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805780629) (lf 11543085061) (lf 10805780629) (lf 10805780629)) (node (lf 16711622825) (lf 139653412798566) (lf 16711622825) (lf 16711622825)) (node (lf 66526426882133) (lf 1044956069225103372) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523817079) (lf 8560118003799113007142) (lf 8523817079) (lf 8523817079))) (node (node (lf 99517413531813) (lf 954858787440328750) (lf 99517413531813) (lf 99517413531813)) (node (lf 855787295642878112) (lf 8855274923874838855732) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 69825498701915) (lf 6936669407425293664276) (lf 69825498701915) (lf 69825498701915)) (node (lf 16712081633) (lf 990910677894496316) (lf 16712081633) (lf 16712081633))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195149) (lf 999920076843630662) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 963872583764852794) (lf 3288670247) (lf 3288670247)) (node (lf 12027664485213765386246) (lf 8043744288718243676218) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1585320401457315872) (lf 6493992585651732906004) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 9597722763) (lf 3178821) (lf 9597722763) (lf 9597722763)) (node (lf 130303739076749) (lf 1008905279020367900) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071971074081079438) (lf 138003474743352) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 136905372803303) (lf 8560136009401529499670) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 12013756563) (lf 3359091) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025198314593337380) (lf 131953475846196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470204565) (lf 6936696424625011425292) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175194289) (lf 990888685782564896) (lf 16175194289) (lf 16175194289))) (node (node (lf 981886983751221386) (lf 14362402902) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224218816401005428890) (lf 1008900880974053420) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136903762043033) (lf 6936696425724523053070) (lf 136903762043033) (lf 136903762043033)) (node (lf 13872496543863466164312) (lf 7231970450385677025328) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 106501) (lf 3211543) (lf 106501) (lf 106501)) (node (lf 15637749925) (lf 1144030862511161428) (lf 15637749925) (lf 15637749925)) (node (lf 5436416071) (lf 9372062998708729348180) (lf 5436416071) (lf 5436416071)) (node (lf 15101304993) (lf 7010609506107596963860) (lf 15101304993) (lf 15101304993))) (node (node (lf 80999653353768227677749252) (lf 3244369) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318524477583) (lf 136347495530524) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101206673) (lf 5534662810227242549260) (lf 15101206673) (lf 15101206673)) (node (lf 909355) (lf 6936696432321592819738) (lf 909355) (lf 909355))) (node (node (lf 810731505810817156) (lf 3506557) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759956) (lf 15435874380) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232641372183) (lf 7969741114352389636108) (lf 52232641372183) (lf 52232641372183)) (node (lf 811059) (lf 990896382364074016) (lf 811059) (lf 811059))) (node (node (lf 1297054836503805968) (lf 16107233392) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 12685058221) (lf 8043591159733843034158) (lf 12685058221) (lf 12685058221)) (node (lf 52232909905947) (lf 7010609502809062080526) (lf 52232909905947) (lf 52232909905947)) (node (lf 16712016057) (lf 7969840217733447778360) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 335877) (lf 3309861) (lf 335877) (lf 335877)) (node (lf 11611234443) (lf 1080990363332509798) (lf 11611234443) (lf 11611234443)) (node (lf 14564335817) (lf 138001326563388) (lf 14564335817) (lf 14564335817)) (node (lf 134156258181316) (lf 6125012669280108625942) (lf 134156258181316) (lf 134156258181316))) (node (node (lf 1140973581) (lf 3440987) (lf 1140973581) (lf 1140973581)) (node (lf 62125695672337) (lf 1144046255204073500) (lf 62125695672337) (lf 62125695672337)) (node (lf 14295916739) (lf 6936642381429482881036) (lf 14295916739) (lf 14295916739)) (node (lf 925805) (lf 7010555466210603302938) (lf 925805) (lf 925805))) (node (node (lf 3825410071) (lf 98964972404764) (lf 3825410071) (lf 3825410071)) (node (lf 11437512784544167936022) (lf 139652339056726) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 135804653068487) (lf 990895281510252556) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121131093) (lf 990895283120865316) (lf 8121131093) (lf 8121131093))) (node (node (lf 1351717) (lf 1008900883457245228) (lf 1351717) (lf 1351717)) (node (lf 12819308705) (lf 9150548926545760272430) (lf 12819308705) (lf 12819308705)) (node (lf 9224371956933029609626) (lf 6493929535256949604372) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1720444884563509310) (lf 8191210156016643063868) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1646725) (lf 3424565) (lf 1646725) (lf 1646725)) (node (lf 90673421238059478307651620) (lf 837764092583575580) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124497688531337228) (lf 846761398985261082) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 135805189808295) (lf 7231871356900223533078) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14026940557) (lf 3539303) (lf 14026940557) (lf 14026940557)) (node (lf 8855234388183685070992) (lf 11677564974) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12544308436063486509076) (lf 990874390789013516) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16175194343) (lf 990900780007997466) (lf 16175194343) (lf 16175194343))) (node (node (lf 14563942553) (lf 11678031918) (lf 14563942553) (lf 14563942553)) (node (lf 34638710399003) (lf 6641611587432091074604) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526963769429) (lf 6936642382528994508814) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523800679) (lf 990895283255083046) (lf 8523800679) (lf 8523800679))) (node (node (lf 6641602578041397330052) (lf 1008901983103090734) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13356277955) (lf 8855392017465150701620) (lf 13356277955) (lf 13356277955)) (node (lf 1576329145255452758) (lf 7969687075554907602964) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 139654621692128) (lf 990899682912272446) (lf 139654621692128) (lf 139654621692128))))) (node (node (node (node (lf 1597573) (lf 3211535) (lf 1044956073788506192) (lf 1597573)) (node (lf 3825541157) (lf 1116994971095728186) (lf 3825541157) (lf 3825541157)) (node (lf 12027736550504384708614) (lf 8855446063959214129210) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15101321437) (lf 6936723450620822208532) (lf 15101321437) (lf 15101321437))) (node (node (lf 10403045515) (lf 3293509) (lf 10403045515) (lf 10403045515)) (node (lf 8707655931444491223180) (lf 102259682131996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 936852083230507068) (lf 1712209) (lf 1712209)) (node (lf 16712081641) (lf 990896381692985366) (lf 16712081641) (lf 16712081641))) (node (node (lf 29139004465171) (lf 3252619) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973740197) (lf 116560715481146) (lf 101716973740197) (lf 101716973740197)) (node (lf 9002984002601856041108) (lf 7969714092754625363980) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507057660081) (lf 7674674284960909033504) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 15944730714125) (lf 14630838362) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064504349) (lf 8855392013067104190508) (lf 33539064504349) (lf 33539064504349)) (node (lf 136903762026697) (lf 6936723447322287325198) (lf 136903762026697) (lf 136903762026697)) (node (lf 16712130777) (lf 990895283926171696) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 1155205) (lf 3326231) (lf 1155205) (lf 1155205)) (node (lf 8560118009301034123428) (lf 1008923970718318597) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5973286981) (lf 8486511197877514797142) (lf 5973286981) (lf 5973286981)) (node (lf 15101206689) (lf 990895282047123476) (lf 15101206689) (lf 15101206689))) (node (node (lf 79174300680324) (lf 3424597) (lf 79174300680324) (lf 79174300680324)) (node (lf 96218744414351) (lf 1144030862041055260) (lf 96218744414351) (lf 96218744414351)) (node (lf 1080987069898621072) (lf 6936615359831718608908) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 13355938164704931299370) (lf 7969714100451206758426) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 954862087250813060) (lf 3408255) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4228325427) (lf 117661971955796) (lf 4228325427) (lf 4228325427)) (node (lf 122610110882003) (lf 7010555458514021908492) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056437) (lf 7674737335355692335136) (lf 2056437) (lf 2056437))) (node (node (lf 10625756950164750401552) (lf 16644104312) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8523341883) (lf 9371756733043346669614) (lf 8523341883) (lf 8523341883)) (node (lf 1558295504352788506) (lf 8191210130727875624974) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 2089211) (lf 990896383974686776) (lf 2089211) (lf 2089211)))) (node (node (node (lf 335897) (lf 3326247) (lf 335897) (lf 335897)) (node (lf 12550758563) (lf 11677319196) (lf 12550758563) (lf 12550758563)) (node (lf 5167996995) (lf 846753702403866636) (lf 5167996995) (lf 5167996995)) (node (lf 134156257886372) (lf 7969687076654419230742) (lf 134156257886372) (lf 134156257886372))) (node (node (lf 2214731789) (lf 3211615) (lf 2214731789) (lf 2214731789)) (node (lf 11879702701) (lf 102266124582956) (lf 11879702701) (lf 11879702701)) (node (lf 14430134419) (lf 7969660049559096819724) (lf 14430134419) (lf 14430134419)) (node (lf 892973) (lf 6936804518712649908250) (lf 892973) (lf 892973))) (node (node (lf 5972893717) (lf 8926101532) (lf 5972893717) (lf 5972893717)) (node (lf 8120639529) (lf 136354072559706) (lf 8120639529) (lf 8120639529)) (node (lf 9076798002144061571270) (lf 990896381021896716) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852433461) (lf 6936768496512700645414) (lf 7852433461) (lf 7852433461))) (node (node (lf 10773096719422698307588) (lf 1080958476085460999) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12685090977) (lf 9150566940944269787182) (lf 12685090977) (lf 12685090977)) (node (lf 123160135155924) (lf 7305586274501646270484) (lf 123160135155924) (lf 123160135155924)) (node (lf 17114783967) (lf 8560172059089269456956) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 1384601) (lf 3277113) (lf 1384601) (lf 1384601)) (node (lf 97318390292645) (lf 1008900880973791260) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966988999) (lf 972865487086747680) (lf 14966988999) (lf 14966988999)) (node (lf 1108013067185733798) (lf 8191102048734865047574) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 7674638256168252850316) (lf 3260777) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 483379) (lf 123156980039726) (lf 483379) (lf 483379)) (node (lf 121510330785989) (lf 6789095450437302304780) (lf 121510330785989) (lf 121510330785989)) (node (lf 1958119) (lf 1044956070164627482) (lf 1958119) (lf 1958119))) (node (node (lf 32437539397643) (lf 12080701492) (lf 32437539397643) (lf 32437539397643)) (node (lf 11584825526706189451290) (lf 7895990184446622285868) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 103972048137830297584173080) (lf 6051207674188580175886) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 974951) (lf 990896382766727206) (lf 974951) (lf 974951))) (node (node (lf 6912532515) (lf 1144009971790233646) (lf 6912532515) (lf 6912532515)) (node (lf 945866985711370435) (lf 9150548929844295155764) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 17114603743) (lf 6051252713483388846100) (lf 17114603743) (lf 17114603743)) (node (lf 3260675) (lf 990910678028714046) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 548869) (lf 3178761) (lf 7969885260326791331908) (lf 548869)) (node (lf 783718705347707014) (lf 981883683739484212) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 11953868501719538221060) (lf 9372026952319524274228) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1144037465621479638) (lf 7010483405318030360596) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 1006739467) (lf 3473723) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511141) (lf 954858784151683100) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966939847) (lf 846773493613166640) (lf 14966939847) (lf 14966939847)) (node (lf 66528037642281) (lf 7969822184643240591382) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10134659219) (lf 3457387) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 102266661453876) (lf 12550824099) (lf 12550824099)) (node (lf 121510599237781) (lf 7969687071156861091852) (lf 121510599237781) (lf 121510599237781)) (node (lf 1974385) (lf 7969741125347505913888) (lf 1974385) (lf 1974385))) (node (node (lf 120409073868947) (lf 622597) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916399583387) (lf 7896017206044386557996) (lf 103916399583387) (lf 103916399583387)) (node (lf 119311441764553) (lf 7305586271203111387150) (lf 119311441764553) (lf 119311441764553)) (node (lf 17114783975) (lf 990910676418101286) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1335435) (lf 3178773) (lf 1335435) (lf 1335435)) (node (lf 89464347826477860678582308) (lf 123154362794060) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14430036163) (lf 1144050653250650188) (lf 14430036163) (lf 14430036163)) (node (lf 15101321425) (lf 7231916391796985692180) (lf 15101321425) (lf 15101321425))) (node (node (lf 7453250302387237781643) (lf 3260743) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637904994343) (lf 1144016568389681180) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192721) (lf 1044938474623098940) (lf 62128917192721) (lf 62128917192721)) (node (lf 9150666052579047833768) (lf 990906277297782806) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 83417800140907063963435012) (lf 3187075) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916265447573) (lf 131953878499386) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106587207) (lf 7231862344203410636812) (lf 48934106587207) (lf 48934106587207)) (node (lf 974965) (lf 7010609512704666730528) (lf 974965) (lf 974965))) (node (node (lf 33537319477261) (lf 15435874309) (lf 33537319477261) (lf 33537319477261)) (node (lf 33538661785629) (lf 8265123224305089069100) (lf 33538661785629) (lf 33538661785629)) (node (lf 8265118743802991411352) (lf 6936768483318561112078) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 16712114409) (lf 7305793455477668479024) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 188423) (lf 3244321) (lf 188423) (lf 188423)) (node (lf 3020251147) (lf 1117010364258517078) (lf 3020251147) (lf 3020251147)) (node (lf 13490512069) (lf 8486511200076538052698) (lf 13490512069) (lf 13490512069)) (node (lf 15906709701) (lf 990900779605344276) (lf 15906709701) (lf 15906709701))) (node (node (lf 9961448974183116652550) (lf 3211609) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781442908838841073806) (lf 1008926169741606940) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5704933395) (lf 5534689831825006821388) (lf 5704933395) (lf 5704933395)) (node (lf 1958091) (lf 990882088310046746) (lf 1958091) (lf 1958091))) (node (node (lf 83573018345606) (lf 131950321729543) (lf 83573018345606) (lf 83573018345606)) (node (lf 3825524759) (lf 136353669906516) (lf 3825524759) (lf 3825524759)) (node (lf 122610110881943) (lf 7010591487311040937996) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023603) (lf 999920074293493792) (lf 2023603) (lf 2023603))) (node (node (lf 11208532131) (lf 783720902088310828) (lf 11208532131) (lf 11208532131)) (node (lf 17114325179) (lf 954858784151928878) (lf 17114325179) (lf 17114325179)) (node (lf 121510733439131) (lf 990906276760911886) (lf 121510733439131) (lf 121510733439131)) (node (lf 25502318652) (lf 990910677626060856) (lf 25502318652) (lf 25502318652)))) (node (node (node (lf 1187975) (lf 3408175) (lf 1187975) (lf 1187975)) (node (lf 24741897609229) (lf 14362001436) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698504387) (lf 792714904921833492) (lf 14698504387) (lf 14698504387)) (node (lf 108203214782563297027211302) (lf 7010483406417541988374) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5436219409) (lf 3408225) (lf 5436219409) (lf 5436219409)) (node (lf 11879686313) (lf 123156845821996) (lf 11879686313) (lf 11879686313)) (node (lf 48933972369429) (lf 5903633720499123699724) (lf 48933972369429) (lf 48933972369429)) (node (lf 1957999) (lf 7674692296060883664922) (lf 1957999) (lf 1957999))) (node (node (lf 10805780631) (lf 139646432673797) (lf 10805780631) (lf 10805780631)) (node (lf 12416622761) (lf 139653010145376) (lf 12416622761) (lf 12416622761)) (node (lf 9076798001593970114710) (lf 990906276626694156) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007221) (lf 6936804525309719674918) (lf 2007221) (lf 2007221))) (node (node (lf 99517413499043) (lf 837765197262700590) (lf 99517413499043) (lf 99517413499043)) (node (lf 1515697) (lf 9372026949020989390894) (lf 1515697) (lf 1515697)) (node (lf 15034196180) (lf 6125012668180596998164) (lf 15034196180) (lf 15034196180)) (node (lf 2089209) (lf 990906279847919676) (lf 2089209) (lf 2089209))))) (node (node (node (node (lf 286731) (lf 3293449) (lf 999920076709412932) (lf 286731)) (node (lf 1035923583015338118) (lf 1144013269854748679) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14295834821) (lf 8265096210403906191418) (lf 14295834821) (lf 14295834821)) (node (lf 53332689952801) (lf 990879888884105236) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1812062219) (lf 3350935) (lf 1812062219) (lf 1812062219)) (node (lf 130304007577741) (lf 1116988373152940060) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845455) (lf 846777891659677752) (lf 16040845455) (lf 16040845455)) (node (lf 16175145191) (lf 7969840199041750106134) (lf 16175145191) (lf 16175145191))) (node (node (lf 10403111059) (lf 3441009) (lf 10403111059) (lf 10403111059)) (node (lf 31339638579221) (lf 119858847760436) (lf 31339638579221) (lf 31339638579221)) (node (lf 134705007206597) (lf 6125039685380314759180) (lf 134705007206597) (lf 134705007206597)) (node (lf 13577312605488510795824) (lf 7010555469509138186272) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 119859250946194) (lf 14228185172) (lf 119859250946194) (lf 119859250946194)) (node (lf 9224227824150620029098) (lf 7822257251347178405932) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136904298930391) (lf 7010456380421731205134) (lf 136904298930391) (lf 136904298930391)) (node (lf 2039929) (lf 990893084902883376) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597603) (lf 3293461) (lf 1597603) (lf 1597603)) (node (lf 15637749927) (lf 1035944471454072916) (lf 15637749927) (lf 15637749927)) (node (lf 8486466154191170060422) (lf 9371954912317672259668) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709890961569) (lf 7969822183543728963604) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 42333143932939) (lf 3440973) (lf 42333143932939) (lf 42333143932939)) (node (lf 91277957943850287122169894) (lf 123151745384476) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15101206729) (lf 972891875365814352) (lf 15101206729) (lf 15101206729)) (node (lf 892971) (lf 6125039693076896153626) (lf 892971) (lf 892971))) (node (node (lf 99516071190675) (lf 3416479) (lf 99516071190675) (lf 99516071190675)) (node (lf 103915996881045) (lf 14362001484) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232775720983) (lf 6494001588452941152268) (lf 52232775720983) (lf 52232775720983)) (node (lf 974931) (lf 8191201133424225517600) (lf 974931) (lf 974931))) (node (node (lf 1318945) (lf 16107044869) (lf 1318945) (lf 1318945)) (node (lf 12685107381) (lf 6862999539014284247086) (lf 12685107381) (lf 12685107381)) (node (lf 9150593986187708924056) (lf 990888684574605326) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 136905641238713) (lf 990910677089189936) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1237127) (lf 3195173) (lf 1237127) (lf 1237127)) (node (lf 11745468587) (lf 1144037459110920197) (lf 11745468587) (lf 11745468587)) (node (lf 14027399365) (lf 9371981940512506298464) (lf 14027399365) (lf 14027399365)) (node (lf 15637979301) (lf 999920073488187412) (lf 15637979301) (lf 15637979301))) (node (node (lf 11745222795) (lf 3342681) (lf 11745222795) (lf 11745222795)) (node (lf 1450033) (lf 1144037459110920220) (lf 1450033) (lf 1450033)) (node (lf 6107586579) (lf 6124985642184786214924) (lf 6107586579) (lf 6107586579)) (node (lf 1663147) (lf 990883187821690906) (lf 1663147) (lf 1663147))) (node (node (lf 1253401) (lf 1105948) (lf 1253401) (lf 1253401)) (node (lf 4228177943) (lf 126458199326806) (lf 4228177943) (lf 4228177943)) (node (lf 122609976631495) (lf 7010609501709550452748) (lf 122609976631495) (lf 122609976631495)) (node (lf 1126035163149123762) (lf 990888686051000356) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 12013854883) (lf 954857687928700972) (lf 12013854883) (lf 12013854883)) (node (lf 12819341473) (lf 9150539919346505515054) (lf 12819341473) (lf 12819341473)) (node (lf 122610245001371) (lf 5903633724897170210836) (lf 122610245001371) (lf 122610245001371)) (node (lf 69826438225983) (lf 7674701321951836094524) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1187973) (lf 3244337) (lf 1187973) (lf 1187973)) (node (lf 33538124849165) (lf 16107044892) (lf 33538124849165) (lf 33538124849165)) (node (lf 12248998395249496195084) (lf 846759199962005526) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 135805324288199) (lf 6125057705276382412822) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 14026940559) (lf 3359079) (lf 14026940559) (lf 14026940559)) (node (lf 132503030833297) (lf 139649520484396) (lf 132503030833297) (lf 132503030833297)) (node (lf 12544308436063486623764) (lf 7010438364923710062604) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8523735143) (lf 7969849208440028119066) (lf 8523735143) (lf 8523735143))) (node (node (lf 12416393365) (lf 11543814188) (lf 12416393365) (lf 12416393365)) (node (lf 16711622809) (lf 136355548954736) (lf 16711622809) (lf 16711622809)) (node (lf 53332287348809) (lf 5534689832924518449166) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147495) (lf 7010609516003201613862) (lf 8121147495) (lf 8121147495))) (node (node (lf 11611218085) (lf 963865986695086126) (lf 11611218085) (lf 11611218085)) (node (lf 4765294659) (lf 9371783757939645825076) (lf 4765294659) (lf 4765294659)) (node (lf 69825498701911) (lf 7010456383720266088468) (lf 69825498701911) (lf 69825498701911)) (node (lf 2040049) (lf 8191327249606954909756) (lf 2040049) (lf 2040049))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 990910679236673616) (lf 1138821)) (node (lf 3825541159) (lf 981886982274367546) (lf 3825541159) (lf 3825541159)) (node (lf 12027736542807803314182) (lf 8265105217603160948794) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1585320401457250336) (lf 6936714443421567451156) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 10403029131) (lf 3195205) (lf 10403029131) (lf 10403029131)) (node (lf 130304812884109) (lf 1080962874132037660) (lf 130304812884109) (lf 130304812884109)) (node (lf 1071978771065159822) (lf 855787289937690684) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 132506789404841) (lf 7231979443291280621590) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14161240211) (lf 3391859) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025198314593337364) (lf 136351522422836) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834406084) (lf 7010483400919983849484) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175177961) (lf 8560081971703559094304) (lf 16175177961) (lf 16175177961))) (node (node (lf 18143888236565) (lf 14630469637) (lf 18143888236565) (lf 18143888236565)) (node (lf 9224227823600260169882) (lf 1080958476085723180) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709622493385) (lf 7674566188674247294990) (lf 123709622493385) (lf 123709622493385)) (node (lf 13872496543863466164280) (lf 7305757426680649449520) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 172037) (lf 3227927) (lf 172037) (lf 172037)) (node (lf 12416589993) (lf 981902372551442437) (lf 12416589993) (lf 12416589993)) (node (lf 5973286983) (lf 8265123247394833252438) (lf 5973286983) (lf 5973286983)) (node (lf 15101272273) (lf 7231970434992514236436) (lf 15101272273) (lf 15101272273))) (node (node (lf 81000833945388945089052676) (lf 3260753) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015240155279) (lf 139646433067036) (lf 105015240155279) (lf 105015240155279)) (node (lf 16174948497) (lf 5903597691702104670220) (lf 16174948497) (lf 16174948497)) (node (lf 811083) (lf 7010483408616565243930) (lf 811083) (lf 811083))) (node (node (lf 954846693886673028) (lf 3539325) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9002839869819446395028) (lf 16107044940) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151174) (lf 990883186882166796) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 679987) (lf 7305793446681575456800) (lf 679987) (lf 679987))) (node (node (lf 10625756950164750401552) (lf 16643981317) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 103916332548268) (lf 8264952088618760306734) (lf 103916332548268) (lf 103916332548268)) (node (lf 1558297154224275530) (lf 990895281644470286) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 16711884985) (lf 990895284463042616) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 204817) (lf 3326245) (lf 204817) (lf 204817)) (node (lf 11745452195) (lf 1144040758115811430) (lf 11745452195) (lf 11745452195)) (node (lf 15638077641) (lf 666609717308719116) (lf 15638077641) (lf 15638077641)) (node (lf 134156258181284) (lf 6936669408524805292054) (lf 134156258181284) (lf 134156258181284))) (node (node (lf 2214731791) (lf 3490139) (lf 2214731791) (lf 2214731791)) (node (lf 11215841098488869093392) (lf 1144050653250650140) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14295916691) (lf 7010429357724455305228) (lf 14295916691) (lf 14295916691)) (node (lf 7584194637) (lf 7674638252865355120666) (lf 7584194637) (lf 7584194637))) (node (node (lf 5972893719) (lf 98965106622492) (lf 5972893719) (lf 5972893719)) (node (lf 1515577) (lf 123159932829786) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 8191201122429109239820) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131061) (lf 990910676283883556) (lf 8121131061) (lf 8121131061))) (node (node (lf 29140078338083) (lf 1035922481221517356) (lf 29140078338083) (lf 29140078338083)) (node (lf 1564857) (lf 8265123225404600696878) (lf 1564857) (lf 1564857)) (node (lf 9224362949183415074970) (lf 6789077440436839301140) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1720444884026638398) (lf 7674728343549600366652) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 1253521) (lf 3424567) (lf 1253521) (lf 1253521)) (node (lf 90673421238059478307651596) (lf 94563100622876) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027415751) (lf 1130506870898262042) (lf 14027415751) (lf 14027415751)) (node (lf 1108016365787996358) (lf 7305658333195195957270) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 11879587985) (lf 3178857) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 116559910174766) (lf 1466419) (lf 1466419)) (node (lf 121510599237843) (lf 5903651734897633214476) (lf 121510599237843) (lf 121510599237843)) (node (lf 1974511) (lf 990906277566218266) (lf 1974511) (lf 1974511))) (node (node (lf 14564139161) (lf 11678048302) (lf 14564139161) (lf 14564139161)) (node (lf 11584834534455804051498) (lf 6862972516317008347180) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 66526426865689) (lf 7010429358823966933006) (lf 66526426865689) (lf 66526426865689)) (node (lf 8523800663) (lf 8191201136722760400934) (lf 8523800663) (lf 8523800663))) (node (node (lf 1368103) (lf 1035923580733145134) (lf 1368103) (lf 1368103)) (node (lf 13624713411) (lf 9150539922645040398388) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195735) (lf 990876590349172756) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162371) (lf 8191246185913173721150) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138823) (lf 3244303) (lf 999920078051590232) (lf 1138823)) (node (lf 7046766629) (lf 1144016568860000314) (lf 7046766629) (lf 7046766629)) (node (lf 13490512067) (lf 9371954898024021098554) (lf 13490512067) (lf 13490512067)) (node (lf 123710025212065) (lf 7010510426915794632724) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 11476787339) (lf 3342661) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488486540) (lf 954865381221548060) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750395977) (lf 972880880249536572) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175145161) (lf 8191210135125922136086) (lf 16175145161) (lf 16175145161))) (node (node (lf 46731190509587) (lf 3375481) (lf 46731190509587) (lf 46731190509587)) (node (lf 101716973740181) (lf 117660227125306) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002017000365523092) (lf 990879888347234316) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175145169) (lf 7969822190140798730272) (lf 16175145169) (lf 16175145169))) (node (node (lf 33537051025429) (lf 15033171973) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094124085) (lf 8265105209906579554348) (lf 4094124085) (lf 4094124085)) (node (lf 136903762026649) (lf 7969741115451901263886) (lf 136903762026649) (lf 136903762026649)) (node (lf 16712130745) (lf 8191201142220318539824) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1220741) (lf 3162395) (lf 1220741) (lf 1220741)) (node (lf 1400875) (lf 1008923973201428566) (lf 1400875) (lf 1400875)) (node (lf 7047028805) (lf 8855446079352376918102) (lf 7047028805) (lf 7047028805)) (node (lf 8302034753247350751392) (lf 8191201126827155750932) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 774698310208405636) (lf 3490133) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015105904783) (lf 981902372551442460) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728595) (lf 7010402336126691033100) (lf 1728595) (lf 1728595)) (node (lf 1958125) (lf 990879889286758426) (lf 1958125) (lf 1958125))) (node (node (lf 1237015) (lf 3441023) (lf 1237015) (lf 1237015)) (node (lf 3825623079) (lf 119860995244116) (lf 3825623079) (lf 3825623079)) (node (lf 119311441748167) (lf 7674638245168773726220) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007251) (lf 990900780410650656) (lf 2007251) (lf 2007251))) (node (node (lf 15100813457) (lf 17046683653) (lf 15100813457) (lf 15100813457)) (node (lf 69823216705583) (lf 837765193303277614) (lf 69823216705583) (lf 69823216705583)) (node (lf 12765570287405265141786) (lf 7305793436785970806798) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2056411) (lf 990899682509619256) (lf 2056411) (lf 2056411)))) (node (node (node (lf 598041) (lf 3408169) (lf 598041) (lf 598041)) (node (lf 12550758539) (lf 12080021532) (lf 12550758539) (lf 12550758539)) (node (lf 6107537483) (lf 138003474382860) (lf 6107537483) (lf 6107537483)) (node (lf 1892455) (lf 990876590483390486) (lf 1892455) (lf 1892455))) (node (node (lf 3288473613) (lf 3244383) (lf 3288473613) (lf 3288473613)) (node (lf 132503030849709) (lf 11543347244) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569923) (lf 990873291277369356) (lf 14698569923) (lf 14698569923)) (node (lf 7315497005) (lf 7010591495007622332442) (lf 7315497005) (lf 7315497005))) (node (node (lf 3825475609) (lf 116557158711324) (lf 3825475609) (lf 3825475609)) (node (lf 8120639513) (lf 139652607492186) (lf 8120639513) (lf 8120639513)) (node (lf 8191327264458147414166) (lf 7674737324360576057356) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2040053) (lf 7969786164642314584102) (lf 2040053) (lf 2040053))) (node (node (lf 10773132748219717271556) (lf 1116987274514333740) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1548473) (lf 8486511175887282241582) (lf 1548473) (lf 1548473)) (node (lf 123160135155924) (lf 7969669061156398088212) (lf 123160135155924) (lf 123160135155924)) (node (lf 17114783935) (lf 7969885255928744820796) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1646745) (lf 3309881) (lf 1646745) (lf 1646745)) (node (lf 97318390292621) (lf 1080958476085461020) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730823) (lf 120957017284640) (lf 16040730823) (lf 16040730823)) (node (lf 1108016365720617126) (lf 6936768487716607623190) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1204243) (lf 3309929) (lf 1204243) (lf 1204243)) (node (lf 417827) (lf 126455514972206) (lf 417827) (lf 417827)) (node (lf 121510330785941) (lf 6936669403027247153164) (lf 121510330785941) (lf 121510330785941)) (node (lf 16040911023) (lf 6494001599448057430048) (lf 16040911023) (lf 16040911023))) (node (node (lf 50031738724379) (lf 12482723845) (lf 50031738724379) (lf 50031738724379)) (node (lf 11584834533905444192282) (lf 9150368781461153497132) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 103972048106303450790821912) (lf 6124994650483552600078) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 974935) (lf 8191210143922015158310) (lf 974935) (lf 974935))) (node (node (lf 6912598055) (lf 837768495663366196) (lf 6912598055) (lf 6912598055)) (node (lf 1613893) (lf 8265123228703135580212) (lf 1613893) (lf 1613893)) (node (lf 14967070935) (lf 6125039689778361270292) (lf 14967070935) (lf 14967070935)) (node (lf 3326211) (lf 8191327250706466537534) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 90119) (lf 3211529) (lf 7969930296323065118788) (lf 90119)) (node (lf 8486285992611741450374) (lf 1008905281503756340) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953868503918762827780) (lf 9372062981116543303732) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1843297) (lf 7305631310497920057364) (lf 1843297) (lf 1843297))) (node (node (lf 1812045835) (lf 3506491) (lf 1812045835) (lf 1812045835)) (node (lf 97318390243469) (lf 1008901980485435420) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966939791) (lf 1130506872374657072) (lf 14966939791) (lf 14966939791)) (node (lf 13282160193960348811304) (lf 990893083158052886) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10403094675) (lf 3285391) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 12080218164) (lf 12550824083) (lf 12550824083)) (node (lf 134704738771141) (lf 990876589812301836) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129454063665) (lf 990883188224344096) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 120409073868939) (lf 622599) (lf 120409073868939) (lf 120409073868939)) (node (lf 105015911276699) (lf 8264952087519248678956) (lf 105015911276699) (lf 105015911276699)) (node (lf 136903762043093) (lf 7969669057857863204878) (lf 136903762043093) (lf 136903762043093)) (node (lf 17114783959) (lf 8191327237512327004198) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1597579) (lf 3195157) (lf 1597579) (lf 1597579)) (node (lf 11342766245) (lf 131950321729612) (lf 11342766245) (lf 11342766245)) (node (lf 15503777987) (lf 8855401042256591503444) (lf 15503777987) (lf 15503777987)) (node (lf 15101321377) (lf 990888684977258516) (lf 15101321377) (lf 15101321377))) (node (node (lf 1155085) (lf 3293511) (lf 1155085) (lf 1155085)) (node (lf 26941189316623) (lf 116553870311452) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396644407632368042000) (lf 972881979761164350) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 909421) (lf 990910675344359446) (lf 909421) (lf 909421))) (node (node (lf 83418980732527781374738436) (lf 3219847) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101716973625493) (lf 136351925076026) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106587159) (lf 7305649320498383061004) (lf 48934106587159) (lf 48934106587159)) (node (lf 958563) (lf 7674692299359418548256) (lf 958563) (lf 958563))) (node (node (lf 33537050976269) (lf 15436128358) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094074925) (lf 8855446056262632734764) (lf 4094074925) (lf 4094074925)) (node (lf 9150593986187843240088) (lf 7010555459613533536270) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 16712114393) (lf 8560172052492199690288) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 319495) (lf 3277089) (lf 319495) (lf 319495)) (node (lf 3959808043) (lf 1080983766262743130) (lf 3959808043) (lf 3959808043)) (node (lf 14027399367) (lf 8855446081551400173658) (lf 14027399367) (lf 14027399367)) (node (lf 15906709669) (lf 990906277163565076) (lf 15906709669) (lf 15906709669))) (node (node (lf 1215997189231337478) (lf 3227993) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 8781505959783715651726) (lf 1144034160575987740) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107619411) (lf 5682263784414951669772) (lf 6107619411) (lf 6107619411)) (node (lf 1958059) (lf 6936723453919357091866) (lf 1958059) (lf 1958059))) (node (node (lf 963853893275631750) (lf 229381) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228276263) (lf 139652204838996) (lf 4228276263) (lf 4228276263)) (node (lf 135804250415303) (lf 7969822179145682452492) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056403) (lf 1044956070567280672) (lf 2056403) (lf 2056403))) (node (node (lf 11476967587) (lf 810742499852582956) (lf 11476967587) (lf 11476967587)) (node (lf 17114325167) (lf 7896161322331974303790) (lf 17114325167) (lf 17114325167)) (node (lf 121510733373595) (lf 990910674807488526) (lf 121510733373595) (lf 121510733373595)) (node (lf 25502253116) (lf 8191327247407931654200) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 1253511) (lf 3457327) (lf 1253511) (lf 1253511)) (node (lf 33538393350181) (lf 14630469660) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698504331) (lf 846758100450377748) (lf 14698504331) (lf 14698504331)) (node (lf 135805726957799) (lf 7305631311597431685142) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 9731956877) (lf 3440993) (lf 9731956877) (lf 9731956877)) (node (lf 132503030833321) (lf 126455380754476) (lf 132503030833321) (lf 132503030833321)) (node (lf 48933972254741) (lf 6051207673089068548108) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584211047) (lf 7969840201240773361690) (lf 7584211047) (lf 7584211047))) (node (node (lf 12416393367) (lf 139646903238684) (lf 12416393367) (lf 12416393367)) (node (lf 12416622745) (lf 131956831289446) (lf 12416622745) (lf 12416622745)) (node (lf 1777753) (lf 990910674673270796) (lf 1777753) (lf 1777753)) (node (lf 16443416757) (lf 7674674288259443916838) (lf 16443416757) (lf 16443416757))) (node (node (lf 11611185315) (lf 95666437718062) (lf 11611185315) (lf 11611185315)) (node (lf 1515681) (lf 9372062977818008420398) (lf 1515681) (lf 1515681)) (node (lf 1826911) (lf 6493947549655459119124) (lf 1826911) (lf 1826911)) (node (lf 2089201) (lf 8191291220809935880252) (lf 2089201) (lf 2089201))))) (node (node (node (node (lf 548875) (lf 3326217) (lf 990906280519008326) (lf 548875)) (node (lf 1384489) (lf 102263507484730) (lf 1384489) (lf 1384489)) (node (lf 954873085387358340) (lf 8855392020763685584954) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 53332287299617) (lf 8191075026037589147668) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 5033287691) (lf 3547567) (lf 5033287691) (lf 5033287691)) (node (lf 103915460010125) (lf 837768490630152220) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071978771065159878) (lf 882806688678707256) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16712016103) (lf 990895282181341206) (lf 16712016103) (lf 16712016103))) (node (node (lf 12013723795) (lf 3457393) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286613) (lf 123157382692916) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510330671253) (lf 6493974566855176880140) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175194345) (lf 7674638256163890004000) (lf 16175194345) (lf 16175194345))) (node (node (lf 119859250946186) (lf 14362386518) (lf 119859250946186) (lf 119859250946186)) (node (lf 9224227824150620029082) (lf 8855274919476792344620) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709622509721) (lf 990876589946519566) (lf 123709622509721) (lf 123709622509721)) (node (lf 66528305946681) (lf 8560118009296671146032) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 7158066364012550996100) (lf 3326229) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 1080980467727859796) (lf 11879653541) (lf 11879653541)) (node (lf 1646665) (lf 9150666041026793046100) (lf 1646665) (lf 1646665)) (node (lf 15101305041) (lf 990893083023835156) (lf 15101305041) (lf 15101305041))) (node (node (lf 24740957921293) (lf 3457357) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318524510351) (lf 126450682920988) (lf 97318524510351) (lf 97318524510351)) (node (lf 16174948553) (lf 120960238510160) (lf 16174948553) (lf 16174948553)) (node (lf 909411) (lf 6493974574551758274586) (lf 909411) (lf 909411))) (node (node (lf 117110136283283) (lf 3441021) (lf 117110136283283) (lf 117110136283283)) (node (lf 6936804533563976614036) (lf 14630469708) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 6936723446222775697420) (lf 48934106488855) (lf 48934106488855)) (node (lf 974899) (lf 8560136014899087638560) (lf 974899) (lf 974899))) (node (node (lf 53328528777241) (lf 16107217008) (lf 53328528777241) (lf 53328528777241)) (node (lf 12685107373) (lf 810743595539005486) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 8191147080333092323342) (lf 1794139) (lf 1794139)) (node (lf 136905641107641) (lf 999920075367235632) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1368199) (lf 3227941) (lf 1368199) (lf 1368199)) (node (lf 11611234467) (lf 1144037459110920199) (lf 11611234467) (lf 11611234467)) (node (lf 14564270277) (lf 9372063005305799114848) (lf 14564270277) (lf 14564270277)) (node (lf 15906414757) (lf 1044956069761974292) (lf 15906414757) (lf 15906414757))) (node (node (lf 783705509597364358) (lf 3359067) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 62125695688749) (lf 1080990361923141660) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430150867) (lf 6493920523659648335884) (lf 14430150867) (lf 14430150867)) (node (lf 1126030764565676202) (lf 6789194537325686030362) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 1677910037) (lf 94566925828124) (lf 1677910037) (lf 1677910037)) (node (lf 11437512784544570687526) (lf 131955757547606) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 122609976631447) (lf 7674692288364302270476) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007157) (lf 8560081973902582349860) (lf 2007157) (lf 2007157))) (node (node (lf 12013887651) (lf 963864887183458348) (lf 12013887651) (lf 12013887651)) (node (lf 1564861) (lf 8265105211006091182126) (lf 1564861) (lf 1564861)) (node (lf 9224371956933029675210) (lf 6051207677487115059220) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1720444884563640414) (lf 7969849227131725791292) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1253509) (lf 3309873) (lf 1253509) (lf 1253509)) (node (lf 59926403915789) (lf 16643981340) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124497688531386380) (lf 120956346195990) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 135805324288167) (lf 7010501420816051503126) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10805715085) (lf 3424615) (lf 10805715085) (lf 10805715085)) (node (lf 16174686377) (lf 98967723868206) (lf 16174686377) (lf 16174686377)) (node (lf 102762974708232082422267924) (lf 7674521151578461880332) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7449927727) (lf 990896381961420826) (lf 7449927727) (lf 7449927727))) (node (node (lf 14563877013) (lf 11543830572) (lf 14563877013) (lf 14563877013)) (node (lf 1116994424494424216) (lf 139654083887216) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 66526963769431) (lf 6051198666989325418510) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147479) (lf 7674692302657953431590) (lf 8121147479) (lf 8121147479))) (node (node (lf 12148088997) (lf 981880385204600878) (lf 12148088997) (lf 12148088997)) (node (lf 5033730115) (lf 1008905279020564532) (lf 5033730115) (lf 5033730115)) (node (lf 69825364451415) (lf 7305604288900155785236) (lf 69825364451415) (lf 69825364451415)) (node (lf 2040033) (lf 999920076172542012) (lf 2040033) (lf 2040033))))) (node (node (node (node (lf 1204357) (lf 3260685) (lf 8560262142076933308496) (lf 1204357)) (node (lf 7046766631) (lf 1008908580038639674) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821732469624815622) (lf 8265123232001670463546) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025212121) (lf 7010501419716539875348) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 11476770955) (lf 3227973) (lf 11476770955) (lf 11476770955)) (node (lf 6936768500368374268044) (lf 1116991671687872540) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1071978771065127054) (lf 882808887701962812) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 136904835915977) (lf 7674701301061115166742) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7748434236364146507923) (lf 3424627) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025196665124454420) (lf 139650057355316) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8117540287063797563540) (lf 7305631306099873546252) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175177937) (lf 6936804522011184791584) (lf 16175177937) (lf 16175177937))) (node (node (lf 18143888236557) (lf 14630821978) (lf 18143888236557) (lf 18143888236557)) (node (lf 1548349) (lf 1116987273641558060) (lf 1548349) (lf 1548349)) (node (lf 136904298930389) (lf 990879888481452046) (lf 136904298930389) (lf 136904298930389)) (node (lf 13872496543863466033208) (lf 7674692308155511570480) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 303109) (lf 3277079) (lf 303109) (lf 303109)) (node (lf 15637815465) (lf 981902375437156438) (lf 15637815465) (lf 15637815465)) (node (lf 7047028807) (lf 8486484176279750525014) (lf 7047028807) (lf 7047028807)) (node (lf 123709622460577) (lf 7674692292762348781588) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 81000834017446539126980612) (lf 3342673) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403519221903) (lf 1080980466318344220) (lf 131403519221903) (lf 131403519221903)) (node (lf 132506252353737) (lf 6124958620587021942796) (lf 132506252353737) (lf 132506252353737)) (node (lf 811051) (lf 7305631313796454940698) (lf 811051) (lf 811051))) (node (node (lf 7822230218758660702340) (lf 3359103) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857884217955877012) (lf 16643981388) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151126) (lf 6789194529629104635916) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13651122103079349665842) (lf 7674728328156437577760) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1297089471455658008) (lf 16644087928) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 1564735) (lf 8855247898978539700270) (lf 1564735) (lf 1564735)) (node (lf 1558297154224275482) (lf 8191201123528620867598) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 136904835801273) (lf 8560136028093227171896) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 335889) (lf 3162407) (lf 335889) (lf 335889)) (node (lf 12550791339) (lf 1144050653720461432) (lf 12550791339) (lf 12550791339)) (node (lf 15638143177) (lf 675616916563476492) (lf 15638143177) (lf 15638143177)) (node (lf 129757942939812) (lf 7010456384819777716246) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 3288473615) (lf 3539291) (lf 3288473615) (lf 3288473615)) (node (lf 11216124826914795094032) (lf 95669054717996) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698602707) (lf 7231790286609372577804) (lf 14698602707) (lf 14698602707)) (node (lf 7584194605) (lf 7969786158045244817434) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214797333) (lf 102263507337244) (lf 2214797333) (lf 2214797333)) (node (lf 3825639465) (lf 126458467762266) (lf 3825639465) (lf 3825639465)) (node (lf 135804653068439) (lf 8560136003903971360780) (lf 135804653068439) (lf 135804653068439)) (node (lf 958549) (lf 1044956070835716132) (lf 958549) (lf 958549))) (node (node (lf 29140078370853) (lf 1080958476085460997) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564849) (lf 8486484154289517969454) (lf 1564849) (lf 1564849)) (node (lf 9224371956382669815962) (lf 6936651393026784149524) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14093884494345342271550) (lf 7969876248729490063420) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1384593) (lf 3522871) (lf 1384593) (lf 1384593)) (node (lf 90673421238057828838834188) (lf 954857684640038940) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14966989003) (lf 138003474497562) (lf 14966989003) (lf 14966989003)) (node (lf 1108016365787996326) (lf 7674593214670058078230) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 14027071633) (lf 3211625) (lf 14027071633) (lf 14027071633)) (node (lf 434227) (lf 117659421818926) (lf 434227) (lf 434227)) (node (lf 119311307530437) (lf 6125012663782550487052) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175194287) (lf 990910675612794906) (lf 16175194287) (lf 16175194287))) (node (node (lf 7969822190145161576596) (lf 12080685108) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11584834534455804051482) (lf 783720898263105580) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 66526963769417) (lf 7305577264003856629774) (lf 66526963769417) (lf 66526963769417)) (node (lf 1040503) (lf 8560136018197622521894) (lf 1040503) (lf 1040503))) (node (node (lf 3154452519) (lf 1080959577006932014) (lf 3154452519) (lf 3154452519)) (node (lf 14161584323) (lf 9371900851529957670964) (lf 14161584323) (lf 14161584323)) (node (lf 15101321435) (lf 8191048004439824875540) (lf 15101321435) (lf 15101321435)) (node (lf 3195139) (lf 8560181067388035842110) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204359) (lf 3260687) (lf 1044956074325377112) (lf 1204359)) (node (lf 3825606697) (lf 116557158711372) (lf 3825606697) (lf 3825606697)) (node (lf 14430052551) (lf 9372026955618059157562) (lf 14430052551) (lf 14430052551)) (node (lf 123710025179345) (lf 6789194534027151147028) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 13624270987) (lf 3162439) (lf 13624270987) (lf 13624270987)) (node (lf 8707709974640019669132) (lf 1008908577555300380) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843418185) (lf 120958896332860) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175145129) (lf 990899680227917846) (lf 16175145129) (lf 16175145129))) (node (node (lf 29139004497941) (lf 3408249) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915996995749) (lf 119859250413626) (lf 103915996995749) (lf 103915996995749)) (node (lf 9003002018649834291348) (lf 8191075021639542636556) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16175145137) (lf 990893083829141536) (lf 16175145137) (lf 16175145137))) (node (node (lf 33537051025421) (lf 15033475168) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064438813) (lf 8486466138791496826924) (lf 33539064438813) (lf 33539064438813)) (node (lf 136904298930377) (lf 990883187016384526) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905775456473) (lf 8560136023695180660784) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1351813) (lf 3490077) (lf 1351813) (lf 1351813)) (node (lf 3154485291) (lf 1008923970718318599) (lf 3154485291) (lf 3154485291)) (node (lf 5973352521) (lf 9371954913417183887446) (lf 5973352521) (lf 5973352521)) (node (lf 843875) (lf 8560136008302017871892) (lf 843875) (lf 843875))) (node (node (lf 94567463469188) (lf 3424599) (lf 94567463469188) (lf 94567463469188)) (node (lf 105015105872015) (lf 1008923970718318620) (lf 105015105872015) (lf 105015105872015)) (node (lf 5839167571) (lf 7305550241306580729868) (lf 5839167571) (lf 5839167571)) (node (lf 1941707) (lf 8191075029336124031002) (lf 1941707) (lf 1941707))) (node (node (lf 5838659603) (lf 3473791) (lf 5838659603) (lf 5838659603)) (node (lf 3825623063) (lf 123159530176596) (lf 3825623063) (lf 3825623063)) (node (lf 119311441748119) (lf 7969786150348663422988) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007219) (lf 7969930276531855818784) (lf 2007219) (lf 2007219))) (node (node (lf 123156108083344) (lf 17046741118) (lf 123156108083344) (lf 123156108083344)) (node (lf 8523341871) (lf 7822257252446690033710) (lf 8523341871) (lf 8523341871)) (node (lf 122610379350227) (lf 8560172033800502018062) (lf 122610379350227) (lf 122610379350227)) (node (lf 2056379) (lf 7969930289725995352120) (lf 2056379) (lf 2056379)))) (node (node (node (lf 598057) (lf 3375405) (lf 598057) (lf 598057)) (node (lf 6862972516324592599178) (lf 12482723868) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663171) (lf 846754801915494414) (lf 1663171) (lf 1663171)) (node (lf 57731273252903) (lf 6125039690877872898070) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5435957261) (lf 3277151) (lf 5435957261) (lf 5435957261)) (node (lf 11879702697) (lf 116559775957036) (lf 11879702697) (lf 11879702697)) (node (lf 14698569875) (lf 8191020978444014092300) (lf 14698569875) (lf 14698569875)) (node (lf 1974509) (lf 990893083426488346) (lf 1974509) (lf 1974509))) (node (node (lf 5972959257) (lf 119855693643804) (lf 5972959257) (lf 5972959257)) (node (lf 66524279119913) (lf 126458870415456) (lf 66524279119913) (lf 66524279119913)) (node (lf 9076798002144061571222) (lf 7969885229540465754124) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712114389) (lf 990888686185218086) (lf 16712114389) (lf 16712114389))) (node (node (lf 10773132750418941878276) (lf 1144008872278605868) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1548465) (lf 8855446057362144362542) (lf 1548465) (lf 1548465)) (node (lf 123160135155924) (lf 990874391325884436) (lf 123160135155924) (lf 123160135155924)) (node (lf 17114718431) (lf 990900782289698876) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1646761) (lf 3359035) (lf 1646761) (lf 1646761)) (node (lf 103915460059301) (lf 1116987273641295900) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027382927) (lf 138003474546720) (lf 14027382927) (lf 14027382927)) (node (lf 1908841) (lf 8191147084731138834454) (lf 1908841) (lf 1908841))) (node (node (lf 1543675923) (lf 3342697) (lf 1543675923) (lf 1543675923)) (node (lf 12550840499) (lf 131953073193006) (lf 12550840499) (lf 12550840499)) (node (lf 117112149942421) (lf 7010456379322219577356) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089199) (lf 6789149504627947126816) (lf 2089199) (lf 2089199))) (node (node (lf 50031738707987) (lf 12483338298) (lf 50031738707987) (lf 50031738707987)) (node (lf 105016045559963) (lf 9371729710346070769708) (lf 105016045559963) (lf 105016045559963)) (node (lf 103972048137830297584074776) (lf 6493929531958414721038) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114800375) (lf 7674728331454972461094) (lf 17114800375) (lf 17114800375))) (node (node (lf 88859811084653856798556166) (lf 98964972601396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734412161093) (lf 8486511179185817124916) (lf 46734412161093) (lf 46734412161093)) (node (lf 140202699612375) (lf 6493974571253223391252) (lf 140202699612375) (lf 140202699612375)) (node (lf 3416479) (lf 999920076306759742) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155655) (lf 3227913) (lf 8560226106682844512324) (lf 155655)) (node (lf 1035920284480454790) (lf 1080962875541815348) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 117111478853827) (lf 1008908577555447866) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332690018385) (lf 7674566191972782178324) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 2885787659) (lf 3522875) (lf 2885787659) (lf 2885787659)) (node (lf 130304007577765) (lf 1035923578652311580) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040845511) (lf 972874283179769904) (lf 16040845511) (lf 16040845511)) (node (lf 13282196222757367775272) (lf 7010609507207108591638) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 12013707411) (lf 3375473) (lf 12013707411) (lf 12013707411)) (node (lf 837768498751226002) (lf 116560312827956) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311307415701) (lf 8191048000041778364428) (lf 119311307415701) (lf 119311307415701)) (node (lf 13577312605488510992464) (lf 6789194540624220913696) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 102264984453258) (lf 1105996) (lf 102264984453258) (lf 102264984453258)) (node (lf 105015911211163) (lf 8855247897879028072492) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311441764505) (lf 6125012664882062114830) (lf 119311441764505) (lf 119311441764505)) (node (lf 16577781975) (lf 999920074696146982) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335443) (lf 3227925) (lf 1335443) (lf 1335443)) (node (lf 11879653543) (lf 136348368306252) (lf 11879653543) (lf 11879653543)) (node (lf 127008023044291) (lf 9150548947436481200212) (lf 127008023044291) (lf 127008023044291)) (node (lf 123709890961617) (lf 6936804515414115024916) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 15944059559947) (lf 3342663) (lf 15944059559947) (lf 15944059559947)) (node (lf 34637904994319) (lf 117653516156956) (lf 34637904994319) (lf 34637904994319)) (node (lf 12396716465226405969936) (lf 120959030550590) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 893027) (lf 8191327228716233981974) (lf 893027) (lf 893027))) (node (node (lf 83418980840614172431630340) (lf 3375485) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702591025317) (lf 139650460008506) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232775721031) (lf 7969732107153134878732) (lf 52232775721031) (lf 52232775721031)) (node (lf 958547) (lf 7969840204539308245024) (lf 958547) (lf 958547))) (node (node (lf 10478020867438799962124) (lf 15435874311) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4094074909) (lf 9371954890327439704108) (lf 4094074909) (lf 4094074909)) (node (lf 9150562459341049888920) (lf 7305703364793423233038) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 16712114361) (lf 8560181059691454447664) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 581639) (lf 3326241) (lf 581639) (lf 581639)) (node (lf 3959775267) (lf 1117012563281772634) (lf 3959775267) (lf 3959775267)) (node (lf 14564270279) (lf 9371954915616207143002) (lf 14564270279) (lf 14564270279)) (node (lf 16443580613) (lf 990910675210141716) (lf 16443580613) (lf 16443580613))) (node (node (lf 96216999387275) (lf 3277145) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959783715618958) (lf 1035951066443415580) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839151171) (lf 5903624713299868942348) (lf 5839151171) (lf 5839151171)) (node (lf 2056395) (lf 7010510430214329516058) (lf 2056395) (lf 2056395))) (node (node (lf 117657945956486) (lf 1089564) (lf 117657945956486) (lf 117657945956486)) (node (lf 4228276247) (lf 119861129461846) (lf 4228276247) (lf 4228276247)) (node (lf 119311441649815) (lf 990893082486964236) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056371) (lf 7010510435711887654948) (lf 2056371) (lf 2056371))) (node (node (lf 12013838499) (lf 837764097616855084) (lf 12013838499) (lf 12013838499)) (node (lf 140200551866543) (lf 8265096203806836424750) (lf 140200551866543) (lf 140200551866543)) (node (lf 122610245066955) (lf 999920073085534222) (lf 122610245066955) (lf 122610245066955)) (node (lf 208914994790460) (lf 999920075904106552) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 1384583) (lf 3178801) (lf 1384583) (lf 1384583)) (node (lf 26941055082509) (lf 15033171996) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 120956211978260) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407277777095) (lf 7969714098252183502870) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10805715087) (lf 3490145) (lf 10805715087) (lf 10805715087)) (node (lf 11879686289) (lf 131952938975276) (lf 11879686289) (lf 11879686289)) (node (lf 12544308436063486623812) (lf 6124994649384040972300) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8523751535) (lf 990895282449776666) (lf 8523751535) (lf 8523751535))) (node (node (lf 14563877015) (lf 139646432673799) (lf 14563877015) (lf 14563877015)) (node (lf 16711622837) (lf 136354877866086) (lf 16711622837) (lf 16711622837)) (node (lf 53332287348821) (lf 999920072951316492) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023543) (lf 990893084231794726) (lf 2023543) (lf 2023543))) (node (node (lf 12148056227) (lf 95666571935790) (lf 12148056227) (lf 12148056227)) (node (lf 1450145) (lf 8264979113515059462196) (lf 1450145) (lf 1450145)) (node (lf 53332690034775) (lf 6789095454835348815892) (lf 53332690034775) (lf 53332690034775)) (node (lf 2089185) (lf 8560226102284798001212) (lf 2089185) (lf 2089185))))) (node (node (node (node (lf 548899) (lf 3490059) (lf 990910678565584966) (lf 548899)) (node (lf 2751782949) (lf 954865384510095418) (lf 2751782949) (lf 2751782949)) (node (lf 1630279) (lf 9150539925943575281722) (lf 1630279) (lf 1630279)) (node (lf 1585320401457315920) (lf 8560009907512451268628) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 80396297311661228071944203) (lf 3424579) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 130304812884133) (lf 98961147199516) (lf 130304812884133) (lf 130304812884133)) (node (lf 999913480043151502) (lf 120958627897400) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 15638257833) (lf 8191201127926667378710) (lf 15638257833) (lf 15638257833))) (node (node (lf 14161207443) (lf 3482023) (lf 14161207443) (lf 14161207443)) (node (lf 31339638464533) (lf 126455917625396) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206549) (lf 6789122472035066576908) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175194321) (lf 7969786161343779700768) (lf 16175194321) (lf 16175194321))) (node (node (lf 981886983751221386) (lf 14362001415) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227824150619963546) (lf 9371783753541599313964) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136903762043081) (lf 6493974567954688507918) (lf 136903762043081) (lf 136903762043081)) (node (lf 66527500640313) (lf 7010609521500759752752) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1089541) (lf 3162391) (lf 1089541) (lf 1089541)) (node (lf 12416524453) (lf 1117009264746889300) (lf 12416524453) (lf 12416524453)) (node (lf 4899528773) (lf 9372026969911710318676) (lf 4899528773) (lf 4899528773)) (node (lf 123709890896033) (lf 8191183112428646236180) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 42334217805837) (lf 3211601) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015240155303) (lf 131948912148508) (lf 105015240155303) (lf 105015240155303)) (node (lf 16175079633) (lf 120960775381080) (lf 16175079633) (lf 16175079633)) (node (lf 909387) (lf 6789122479731647971354) (lf 909387) (lf 909387))) (node (node (lf 117110136316053) (lf 3473789) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759972) (lf 15033172044) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232641470487) (lf 7010510422517748121612) (lf 52232641470487) (lf 52232641470487)) (node (lf 811091) (lf 7969849211738563002400) (lf 811091) (lf 811091))) (node (node (lf 53328528777233) (lf 16107044871) (lf 53328528777233) (lf 53328528777233)) (node (lf 103916399665325) (lf 7822230230848925761582) (lf 103916399665325) (lf 103916399665325)) (node (lf 52232909905995) (lf 7305739393590442262542) (lf 52232909905995) (lf 52232909905995)) (node (lf 16712016089) (lf 7010609525898806263864) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 1630343) (lf 3260709) (lf 1630343) (lf 1630343)) (node (lf 12550774955) (lf 1144037459715145824) (lf 12550774955) (lf 12550774955)) (node (lf 15638012101) (lf 9372063014101892137072) (lf 15638012101) (lf 15638012101)) (node (lf 16443285669) (lf 5903651740395191353366) (lf 16443285669) (lf 16443285669))) (node (node (lf 1187857) (lf 3391835) (lf 1187857) (lf 1187857)) (node (lf 62125695672361) (lf 1144040757645852700) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698586323) (lf 6789068428839538032652) (lf 14698586323) (lf 14698586323)) (node (lf 1941613) (lf 6936768489915630878746) (lf 1941613) (lf 1941613))) (node (node (lf 2214797335) (lf 94560953008135) (lf 2214797335) (lf 2214797335)) (node (lf 11437512781245633052694) (lf 136353804124246) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 118211661586583) (lf 7969840193544191967244) (lf 118211661586583) (lf 118211661586583)) (node (lf 991349) (lf 990893084097576996) (lf 991349) (lf 991349))) (node (node (lf 801734203301724323) (lf 981879285692973100) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 12819308721) (lf 8855401021365870575662) (lf 12819308721) (lf 12819308721)) (node (lf 9224371956933029675162) (lf 6124994653782087483412) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1720444884563640382) (lf 990896384243122236) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1384581) (lf 3326257) (lf 1384581) (lf 1384581)) (node (lf 90671650296583557193433100) (lf 17046683676) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12249124496039062568972) (lf 138003474464790) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 128108608413863) (lf 6936723451720333836310) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11879456909) (lf 3457383) (lf 11879456909) (lf 11879456909)) (node (lf 16174686353) (lf 102266258800686) (lf 16174686353) (lf 16174686353)) (node (lf 12544308434414017740820) (lf 7969669056758351577100) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523735087) (lf 990899680496353306) (lf 8523735087) (lf 8523735087))) (node (node (lf 12416458905) (lf 11677319173) (lf 12416458905) (lf 12416458905)) (node (lf 1531963) (lf 139654620758136) (lf 1531963) (lf 1531963)) (node (lf 53332287348761) (lf 6124985643284297842702) (lf 53332287348761) (lf 53332287348761)) (node (lf 991351) (lf 7969840207837843128358) (lf 991351) (lf 991351))) (node (node (lf 12148121765) (lf 1008901982968873006) (lf 12148121765) (lf 12148121765)) (node (lf 97322144410151951708749891) (lf 1116991671688069172) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1576312652513886294) (lf 7674539170375017906196) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 1974497) (lf 1044956072446328892) (lf 1974497) (lf 1974497))))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 999920077514719312) (lf 1335429)) (node (lf 3288670245) (lf 1080966174076698682) (lf 3288670245) (lf 3288670245)) (node (lf 12027736550504451858438) (lf 8486511182484352008250) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 123710025212113) (lf 6789149498030877360148) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 13624254603) (lf 3260741) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486564) (lf 1144013269854748700) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071978770662473870) (lf 891816086956720188) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 136904835915945) (lf 7969849206241004863510) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1220629) (lf 3506547) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593222676) (lf 12482871354) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002018649834406036) (lf 7674566187574735667212) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175177905) (lf 7010591498306157215776) (lf 16175177905) (lf 16175177905))) (node (node (lf 33537319477275) (lf 14630469639) (lf 33537319477275) (lf 33537319477275)) (node (lf 33539064504365) (lf 8265096202707324796972) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709622493337) (lf 7305649321597894688782) (lf 123709622493337) (lf 123709622493337)) (node (lf 16712130793) (lf 7969840213335401267248) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 565253) (lf 3293463) (lf 565253) (lf 565253)) (node (lf 15637881001) (lf 981902372551442439) (lf 15637881001) (lf 15637881001)) (node (lf 5436416069) (lf 8855419057754612645974) (lf 5436416069) (lf 5436416069)) (node (lf 15101272225) (lf 7969840197942238478356) (lf 15101272225) (lf 15101272225))) (node (node (lf 774698310208405636) (lf 3375445) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015105904807) (lf 1117009263874179100) (lf 105015105904807) (lf 105015105904807)) (node (lf 132506252353681) (lf 6493893502061884063756) (lf 132506252353681) (lf 132506252353681)) (node (lf 614443) (lf 7674566195271317061658) (lf 614443) (lf 614443))) (node (node (lf 954862087049461892) (lf 3383707) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002857885867424645268) (lf 17046683724) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511405016791359471638) (lf 6936768482219049484300) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023669) (lf 7969876233336327274528) (lf 2023669) (lf 2023669))) (node (node (lf 1297089471455625232) (lf 16643981319) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 4228341807) (lf 9150395804158429397038) (lf 4228341807) (lf 4228341807)) (node (lf 1558297154224209946) (lf 990896381156114446) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 9187586568371679461560) (lf 7674701319752812838968) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 598033) (lf 3309863) (lf 598033) (lf 598033)) (node (lf 11745452171) (lf 11543085084) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 828739303894351884) (lf 1663051) (lf 1663051)) (node (lf 134155989450916) (lf 7305604289999667413014) (lf 134155989450916) (lf 134155989450916))) (node (node (lf 5435957263) (lf 3162463) (lf 5435957263) (lf 5435957263)) (node (lf 11216124826914660876304) (lf 98967589650476) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430134467) (lf 7674512144379207122956) (lf 14430134467) (lf 14430134467)) (node (lf 893005) (lf 990888685379911706) (lf 893005) (lf 893005))) (node (node (lf 3825410069) (lf 102258473926663) (lf 3825410069) (lf 3825410069)) (node (lf 8120639541) (lf 131956025983066) (lf 8120639541) (lf 8120639541)) (node (lf 135804116066455) (lf 7969849200743446724620) (lf 135804116066455) (lf 135804116066455)) (node (lf 958517) (lf 6789194543922755797030) (lf 958517) (lf 958517))) (node (node (lf 88253503491431971867082756) (lf 1080958477495304236) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564833) (lf 8855419035764380090414) (lf 1564833) (lf 1564833)) (node (lf 123709890978005) (lf 7010438369321756573716) (lf 123709890978005) (lf 123709890978005)) (node (lf 17114783983) (lf 990899682778054716) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1646737) (lf 3227961) (lf 1646737) (lf 1646737)) (node (lf 90673421238059478307602444) (lf 963864884028997660) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027415695) (lf 846764697520144416) (lf 14027415695) (lf 14027415695)) (node (lf 1071984270166769830) (lf 990883187553255446) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 14027202705) (lf 3228009) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 119858445107246) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530389) (lf 6493947545257412608012) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114718439) (lf 999920073890840602) (lf 17114718439) (lf 17114718439))) (node (node (lf 1269787) (lf 12080021511) (lf 1269787) (lf 1269787)) (node (lf 11584834534455803985946) (lf 7822203208151649861676) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 103971162662587912732344344) (lf 990873291411587086) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7986798679) (lf 7674701309857208188966) (lf 7986798679) (lf 7986798679))) (node (node (lf 6912548903) (lf 1116988374025961518) (lf 6912548903) (lf 6912548903)) (node (lf 14161600707) (lf 8265105214304626065460) (lf 14161600707) (lf 14161600707)) (node (lf 15101321431) (lf 8559982885914686996500) (lf 15101321431) (lf 15101321431)) (node (lf 3227907) (lf 990906279982137406) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1335431) (lf 3293455) (lf 1044957174105440350) (lf 1335431)) (node (lf 7046832169) (lf 117656670355532) (lf 7046832169) (lf 7046832169)) (node (lf 15503794375) (lf 9372062984415078187066) (lf 15503794375) (lf 15503794375)) (node (lf 15101321433) (lf 6936768486617095995412) (lf 15101321433) (lf 15101321433))) (node (node (lf 11476885643) (lf 3211591) (lf 11476885643) (lf 11476885643)) (node (lf 8707709976289488437388) (lf 1080966172666970140) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192781) (lf 138003474776124) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712016073) (lf 990900779739562006) (lf 16712016073) (lf 16712016073))) (node (node (lf 46731190542357) (lf 3424633) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915996995733) (lf 123157785346106) (lf 103915996995733) (lf 103915996995733)) (node (lf 1761367) (lf 8560009903114404757516) (lf 1761367) (lf 1761367)) (node (lf 16174948529) (lf 8191183119025716002848) (lf 16174948529) (lf 16174948529))) (node (node (lf 18143888187405) (lf 15033171975) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094124077) (lf 8855401020266358947884) (lf 4094124077) (lf 4094124077)) (node (lf 136904298930329) (lf 8191102044336818536462) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905775456441) (lf 990896383437815856) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1613957) (lf 3178785) (lf 1613957) (lf 1613957)) (node (lf 3020251171) (lf 1080981567239487574) (lf 3020251171) (lf 3020251171)) (node (lf 7047094345) (lf 9372026971011221946454) (lf 7047094345) (lf 7047094345)) (node (lf 811075) (lf 990896381558767636) (lf 811075) (lf 811075))) (node (node (lf 94567664820356) (lf 3490135) (lf 94567664820356) (lf 94567664820356)) (node (lf 7010555477762724118670) (lf 1117010363385823260) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107603027) (lf 7674485122781442850828) (lf 6107603027) (lf 6107603027)) (node (lf 1941675) (lf 8560009910810986151962) (lf 1941675) (lf 1941675))) (node (node (lf 10256777027746147745798) (lf 3506559) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4228325415) (lf 126458065109076) (lf 4228325415) (lf 4228325415)) (node (lf 122610110881991) (lf 990888684440387596) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056439) (lf 990906277968871456) (lf 2056439) (lf 2056439))) (node (node (lf 1335331) (lf 17046683655) (lf 1335331) (lf 1335331)) (node (lf 1432213954964701230) (lf 8264979110216524578862) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 122610379350219) (lf 990900779202691086) (lf 122610379350219) (lf 122610379350219)) (node (lf 25502318700) (lf 990906279579484216) (lf 25502318700) (lf 25502318700)))) (node (node (node (lf 79791760605869320014184452) (lf 3457325) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1417261) (lf 622620) (lf 1417261) (lf 1417261)) (node (lf 1794251) (lf 138003474399246) (lf 1794251) (lf 1794251)) (node (lf 108203214782563847118798918) (lf 6789122477532624715798) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3288604689) (lf 3318163) (lf 3288604689) (lf 3288604689)) (node (lf 11879702673) (lf 117659287601196) (lf 11879702673) (lf 11879702673)) (node (lf 8043744303020015894674) (lf 8559955859918876213260) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175177901) (lf 7010609509406131847194) (lf 16175177901) (lf 16175177901))) (node (node (lf 5973155865) (lf 123154228576284) (lf 5973155865) (lf 5973155865)) (node (lf 66524279119897) (lf 131956428636256) (lf 66524279119897) (lf 66524279119897)) (node (lf 9076770979996205891734) (lf 990900779068473356) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712114357) (lf 8191147093527231856678) (lf 16712114357) (lf 16712114357))) (node (node (lf 99517145063587) (lf 810743599364210734) (lf 99517145063587) (lf 99517145063587)) (node (lf 1548449) (lf 9371954891426951331886) (lf 1548449) (lf 1548449)) (node (lf 15034196186) (lf 5903651739295679725588) (lf 15034196186) (lf 15034196186)) (node (lf 17114587327) (lf 8191246184813662093372) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 7379454317793767374980) (lf 3391803) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 95119232770189) (lf 1144008871808172060) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845521) (lf 846766896543399972) (lf 16040845521) (lf 16040845521)) (node (lf 66528037642343) (lf 6936804516513626652694) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812111379) (lf 3359083) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 136351119769646) (lf 12148170915) (lf 12148170915)) (node (lf 121510599237829) (lf 7305604284502109274124) (lf 121510599237829) (lf 121510599237829)) (node (lf 17114718383) (lf 6936723457217891975200) (lf 17114718383) (lf 17114718383))) (node (node (lf 50031738707979) (lf 12482723847) (lf 50031738707979) (lf 50031738707979)) (node (lf 103916399648939) (lf 6862999537914772619308) (lf 103916399648939) (lf 103916399648939)) (node (lf 103972048137830297449857048) (lf 6789077437138304417806) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16712130791) (lf 7969930279830390702118) (lf 16712130791) (lf 16712130791))) (node (node (lf 127005338443943) (lf 954862085975212084) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926090784102505085681668) (lf 8855446060660679245876) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114587355) (lf 6789122476433113088020) (lf 17114587355) (lf 17114587355)) (node (lf 3514795) (lf 1044956072580546622) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p40595 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x241442248079232201c02f4847916a06cc4458846a2f712a48a9d15300bd455602f915503ad45e60b2807e855f0abc102492b918220be491882e8b3f167c03f43498692244e49589130e6945de0d99161a2c220ca841c8c3104b249441248119022420c16b517597120e6c5c75173a2ba2012462c8c5123245c642181b8a2df21b446f881ea2db03f409f516b8856125a25bc4b700fd21ce4908872922b248448a8734a2d324644625167907e45964918816a2c723148b0c9191085457e4778882a2bb2494408515b82e203cc03f5159873e0e6c4e2515781ea01fa8aac84b10090cde02f8337118d454e40389191161213648c884ca2a303ac03f418d82e601fa0c5c18d0042062a8a7c2ef05da01fa8a6c241073e0dda8a5c2db22931bd41625147a0521d548a2c6a90f7d147610b81d68a2b145439d851ca2871eec37e845f0fc21d042e651418ba61b3426e84db04a20934016513f877243fa45ec921117944f607b807ea0db05ec8364887911a221a89dc2d9058144e616c82c491df243c4775137877242d249ac4290ce51cb649a887d0f9e1cb41b9513591c61842899d05f124d44c638482cb058144be26285e70b6543563de83c70dfe1b342e5846508c643541c9512d8ee21bac3e650d586064352895c45f0d99434647390d0a2531c04366512787523f3a892c44f00fd40963de902307224094181830521b920ee491883aa2472114890c33700bd408e3de86cb04b2096c8114877923221da43dc8df10f5447e2628534a2171604885511d8dce233288dc8010f99240e37387cc8d73240c35c51198dbe445e22f90eea22b1bd416050d98f7a1d24181830521b21752494c4db0059233e3aa8bf28ffb1ff44944801926a24e440087fd124e233c85bd0b722271aa43e250c588b61b5c86251118f7a09541e0838ea21f0954366510d8f7a09541e386ff0fc21d0c1c948cd91ce2334868510b899a1572884c73d0e92145a856c7bd04aa0f1c37f838b0e861f82466c8cd0f9a200439190aca20f24dc46650d18b6e16d435790d0a0b31ef40c2846520b244163de825b030a0e42881c07700f606f2880c6f3211d43fe3ba87d091cf24d449c88010ffa249c46790fe8fff1ffc47350ff8b6e16d435487270f7d43f60858148a1f71b9c3ba87cca1f31f243f850f78ace14d287ac35305960fa22d2c6d921ca1f322d0c5a100f61692879c4d109a600b22b0c7bd07861f822adc5610e82156a878c6ef0eea0ef43e750ef8de61b32876c46108ba00b2875c7bf217643a63b886eb0f9d198e31e8662a1cf1be421487870cf5439685d87c4a1c708ac112865291ff200447f86b8a1c31cf481583d90456194a469c7ff11a5437e49588cea1bb119486c50db8142060c86cc4630059416e3e6905b119d435e0148188a1ab0c1401650d391da24ea868c72b0f99433e49788ad921e22b2866c709219724a44958908a193409c48350c788b6431649c87fd119e24d440089270f7e1c9c2d950c38dce1f3a860c1cb041542fe12a82c4a17b1b8484750bba15224d2476c92111d942e611e82cd055542de2d987270f8542d617c8372a167091417c837aa163059c0a150af8da21efa856c9270f7d42ae46690a9926e249a432c90f10c9429e10186fb040d202602682030df60f6219bc90510110cb6196873d066d42960268227055e080a0dac15501fe048c0da90a3904a249442050a189aa173a84fc0d90361427608481070e95426e17e838aa13300ec3ae875f02713c863a187490ab114e629c85410e953c4e7908f0704423c4a790c21d043e3c8284bc03b02d601fa84ac66f08921542849c76306613ce61cf903e9e673ccc218842f1e693cce79c84371e6542460e4825ca11f1ef412786cc852305cc22a908c817700e414880ba8aa301342a8508d809a08a403f508b820a04c2844c18703120e1c843c5cb0d994216082816b0261420e4928868a10301dc03a80630aa3081c015842a8a9715442a5874aa0ff1c6c25c507d809e112403f507b807241d283cc4cf031141de3dc87830e9541d60828325026102de01c80b69097249442543e1809a41d21ecc22520ed0f461e883e107b23e3a83bc04d0386081a83ac207002e01fa839c04d044e0822838c00d000a000402f841110062276491889c8f8f200449387c6a0df21f444288010ffe249c46985b50b6e1c9c35487c6a0db0de439985b8a0d70da41b5807ea0d3114c03f5067a0ce1f1c493880110fa24441b986b50e69419e35386ab0e6a0dcc48a89211101419626785d7208f1eec2fa9046a0c701cc2d150618e02125a82fc93710f94176825860ea0b71ff449c50598e921752810d0210ba9415e211802ca0ab1ef412783ad071d40f636d903ca0a70bf419a50518ace183a827c8331232206a818c7bb206141361b38330a097409c47050498f7613542fd904788be1732822c7bb09aa17ec22f85d4a0871d5c36c83a50f8140fe81f8801124e1f0c39187290fa20dd4820c93910ff24ac43f503f90fa24d41ba872d0fa140f60578274a0770bdc1b95039889e1a8a1e7c297079e0cba81bc8cd119e20043fe8927127240d63df90338d4a1f32818c45f09aa1752480c6b9127224ac480502f8e9e1b5c3e0502d85f20de2815c303040d40a625f85b2a04f24dc49a50258ba61d241c850238ba6408626d84dd0059) (ReplayFast.packedGroup 6 0x4906127838aa2a70bf43a5430b913622e448a84eb06161e52253c43f0442454c253523f8ed21d3c90b523d849e48aa91dc2592473096c879523783c60a5a91ac4bf243948663bf9218a46724c441e81a6a46310a4246522f8eaa1dcc2b3922d91c21842915c3ab213548a61fa840ca44f0f048f05217a06e16cc35486af242d489685d87cca4471d6448a521d8eaa451c81b85b312724872910c88d1161238647188e10ffa409c81a521fa04e16cc90ec6af0f99486e33e840f0ce548663468678a42f1f3490ac93924171ff43df46798ce619e435d86fb21c6482c1015213899e144a908d0bb0f81483e37d8672a41b071c0f848bb917624c2905c1c30ca546668cc8930917f1f0489983748e6b22fc39a52098dee1e0c22384550ce5481e2668512818f095c06382c4a40b050c2af52038456080a900c07b206210742c491ffa2da156a8fed0df0b6547ee207848ca3f30e9c3e051f78eaa470a8fac3ff1116017a8f9c923092147c646f891aa3df026406651ed8ffa24728f5c10b23d305940a151e7846e1a8a89ac567228e44d28f2c2c5058e094c103485b90b620128f1c16b0261478612a838aa3bf47542db51dd860e008c0c351dba13a04c28ecc80510b60b528ebc1ef065d475685587c0a3a71b643e05147a1be1ff48a351d18fea20628e7c82f0ff547363b08650a397042c0c351c985be0b7403f51c788b644ba8e2c4cf0b99470e36b87bea3831d3c8dfc6d7232a46f685587bea37744cc1bb51b98ae2183a8d6c0f50379468629f85a8a3331ffc3075195898a45fe22d85b285c70b9c171807ea2db042c0a1516b8ea215c43c85141900a216c16b50e18dae43aa86ac55b0ab213640a150c78ada1e4285cc2350d45123e361848ea1670fc4215507589fe169a836c7f30ff540ee2b48790a043116c81449d3a332274a49bc7bb2281249612a90d4924701248dc4921803645aa48fc45b20d906d60c981b492331eec81049178da2431a488c63d2359243e3dd91a090fb068443e490d808645b2482c63d22fd23f636f919491f71b7c81d42af809a0aba28ec0350a3923e602690e091ef1ba485c48eb876e42ca474c16b20e9048e01981228cbf18f432f41d9806a07620edc03503b5075e01a81d6880300dc20043ff806e0ffa201c037080502d601880b4816300c405840b3806202ca09fc043027d049e01981268187010406140c5808203120fec04503f904a60198128880b00dc20241dd806a0772092c0330249104e0238412882b011c20a4411808e104220cc0470831105e02384168cc318f4330480b926e202a46fc93711d51fe648287f8912f241444b484f920a213a40ac9051029235e48288f8903b241440e48b3920a22ca451c90511451fde48c87f69143246447b489592322252419c9191065209e48c8826911b24644504875911a21d2430c88d10c1023e474808e917f23a445f48bb91d222ea41ec8e910791ae648786b89197243c48643ef92420fba45cc921123d21c649088709137248445c488b9116226a45ac88b11f9229e44588ca9127222c45a488f9116229a436c8df11f5216e46f886c90af237c42b485191be21423fac9250fe9215649288928fe7248c3f9480f9246235a406c92310a91cd648b87349017244439a43ef911e0fba111c85b0445023e407808e80bf203402f48059016017a401c80500bd1fee401805e80231fec00847f98ff200423fbc7f700211fd63fa8010a163012c858514b8496452a8a1c5ff2285430602690c09013089440450a7809a429a87ec04b21f942863dd90a0a1371ef484d50858076421284ac22b2129422e01d908a817703c405d507b82d641ea101c04d040508160268204840f0134103420b809a082a215c04f08551f863dc87e084130134104502b809a40aa2e8c7bb0ba1173e3dd85ce87271ef41c945d58f7617522e6c7bb0b99174e3dd85d2817b00e405e40b9807202e209bc03b026d04ce01d8132826300ec0984145809605120a4c04b0291051e0258146819b012406640bf807202fa09ac03b0269050e0258142827300ec09c41f1807a07c2206c03f08190e2e3de838a871b1ef41c6438f8f7a0e3a1c8c7bd0721461e36e9186a31b1b7c8c647f38fe600428dcc0cd0136027436651b78b82062a8dacce31b96066472751b384b609643a591b189ae136401651af9eb23e241a18e7aa35b1bac33051ab8092013416151a98f021bcc3488934a34f013c2ad516b804a11848b551a5899a146240bc75d102d167e6ac8e3f033e3cc22cec59d0b3d468e0c9819f1a0946863ae84cf0e95467e00d801d031146761b3832ca3370f84160519993860edc4e3515f8c7a1bb43bc919893a7274c4e189c70c7a1bb43bc81fb048a457a8ccc1fb0cc1465e01c803d072a46548ac89fb074a271a8cac2e9053d40ee174824f0531217e487885e9d573ab46fe81991a1937ee122903a9a173aac68581991bf542a63e0872da1521cb2688c5ed0f9933ee43e8d1103323ac243ec193033e33ea3e3c7c710f9464e29d874aa3230c1c3a5518f848a0edc1b9518d807200f416d824b0531457e330915f06e545ce8b9805ea3171bc433a5189807600fc28c85650c1d461e3ad86990ca146162c28558a30717a42d248178b2a1462060c0411246205c0605181808203028bfc6eb0cbd45f625481b71166)) (q (ReplayFast.packedGroup 6 0x2ef614b829d05ce02e25dbc749276a48e41c84baf876a1f3a5bdc743065d2dde36887c496eb0bf4829832f02d604ca5b9c74307212a2e325851893c707bc3708296879f1b444f18a8b23ae1f143df839507521d343a78b7316f62f0417e824f0dc20f3a5b9c74f0eae2eda545c9e30da21efc3a78a8a9507409c3e749e38da223c45ba91c30f8a1d343ab89e3175e2a0c4788b7723ae0bf45de49e396ea470c36887c5072a1d5c3a68a5923ae0ea49ec89e113c62eac5b9836703de1b841968659065e04bc096840908160bfc01682e304a20a5a9eccaed072a0bf41b3832f075207bc56a49178dce17a448b87cc977714341964b7596ea1b445dd8a8123af0e843e24b758da22dd43df875717592dd636887c523ae0e5452c83a905fa1d741b38b75065d4f5e28993d58e821eda5bac1ef16e9475e36888f10f8a1efc3a68757175e0bf45418b77872a0ea45bb836723ad4f4e3ab839b0f81432686487cca7a31b443ab87bea5331b8494c52cd8f7a4b32478c7550f7d21d6478887506a14f3e25c80eb092d4f36086810f266b1ea43ce874a8283009c010814126694f2e18781d6a79305149e3c10f021a1d2a9e2c0912787039405c4821911e20829e0c0d70166204c4468410a77f1bec16053bd804e49429ddc187251603329dcc50327654db60b3936ca76f139407e8126908f038442384a4a76b0c0c12c8390a76705a409953b18cba07f29d7c6e10ca522c645884a4a75b0594114836c90b319740fe8417111e21629d5c03101ba1fea9d4c4770c861b329d3c66b0a8a10aa9d2c0d90062010c07e8803104a4e8e0cf8124a74303fc0c98124a73f1d8c32c539d911e20e224ac0730171123e2478494a7031bdc3f04849a70221229cdc6a3273301e42d4539781ee12e29cac0730b514e4e445882ca72305c42d4538f905e24329c6c10b2161433636890cca71710d440353898d7a1b2c14b538786c60fa2282c5a90b461d743bf874a89eb13d4282874a904f053407e8125104e46029c2c63309714e0e180836ca70320340fe537f8c6616a2413c82710354df6088874aa6f703f40925379824a4c4c4865377864204c29bac6270b454dce324909ca6e31e742a285a6a6df0894101536d8a8e05129b5c6330b554da628f85a2a6cf041409953658f6a0db29b1c0ff033204929b0c09301714d7e04f81888253016c02e81db02524d76428882aa6b7048c989813ea6b3020c06153578a0604ca9aac7cf26a741041b9535181e202e2866d0cd0f7d239e2f488e69067053c99f8101103620cc09f534f8382076a892c03f22494d3626a855ca69717b491f4fe19fd63f843058f26a6931d948798518a68f1a943e753459016246a9a1c2f920cd4d0606a80d31e194cfe0459180a67b038406b8d8ea67721b434453399e2230167d5860d1f512fd65fa8c050eb230c25fac7510ea62fd299bd1ed0f854cd68d8855ca1a71dc487490d312094cce3a187490ab942ce22190b2a66322e449d532f8382075a996c7d32097412c309532b87524ca636c87c4a64f1ef417e875f0e954c960b68138a647093c1c7532182e2168c98fc07703794c7610382c2a637159c0909319897a13aa98bc0ed017d4c560b18146a627209441853118df21b32987c09303114c3604c8188a617039405f530990e20c4a983c12106254c1617a9294a6071d3c3e1530187524bfe3aa91d2a5fb09541c952fb88b611ba97cc7690fa1137e08984df004a062297bc8e50c214bd636b87c4a5e7042c0a252f18e561abc2d952ef927e24c4976c7d30fa21a9439187bea5d707441fd8658a5d31da495e52e78eca1d2a972c12103514b8e0398132926b1be43c38934a5c30bd448a521d897e1da490e52df873637ea96ec3ad24814b6e3aa87c2a5b31dac48a5291a5220de296bc24b05354b5612582c4a5a71d8c3a54b938dae2e4a968c4bf0b694b3e0f78334a59b0bf48d9909aa5970e043a552c9a1da1b32963c86b10ee0d82962c75723854b0e36b92bca5831d8c8eb52bf8e9e4af63df90bb0fa14aee8d98390a5731e1c3a552318df248c295bc7630ca14ad63ad9218a5671acc2d952b18dfa1f82927c6ff249d4abe36c87bea55b15b43ca52ab8eae1d545f84be18dde2f82945c3c125154aa63a787bea3f31d5c8fc43cf83de0f3c1c54c4f8eea1dbc62752a785ea1d5c94a52a583de0cb2951c5690a694a862b484e6a53f15a488f51d58dae475294ec6c5245540de81b90d0a53705840a1529983de194a5c9c6d917254a5e869915ea52b18f43bc8914a5270bf41c648e791ce1f42948c6b70b6d4a3e12d838ea51b19f433a528b84aa48aa944c3a7250f1d5c3e1528591721e52941c6a70f7d4a060a490fd021a0e32616c74f0eaa30b293fc80b124d49f619e8794a4f71cbc35c5123a24606c293cc807103543de25e90f6a4ef1d3c8e1504d8ebe413293ac6cb053549ce17c8374a4e3059c0a3526f874e0e845f4526d84520822935c07500f206f25c3c3a707522e1a934c1fb1ed5499e0b781bd00ea0db2932c3870d99498e35687cca4c31d8428b525f899a145a808c52d202149762679254a4b701cc25c525985fa0cc292bc70107ba0b0292ac45f0b99494e14786cca4a3058c0a1524f878a1f82926c1ef24971b8432c524980e616aa923c3c3247949163aa91c321564082921c3a90b49) (q (ReplayFast.packedGroup 6 0x4594a3d55458cde081aa1fd43f036551ee99f8ece83eb5484a3d81f51f2d458e8b181b683eb016402a9543036e20fc41781f4aa8718343048f9508f23e6a0fad4271cf603ec0fa8f9b0a5651ba0fac05900aa0834013848908f2368c7ca860d036e20fc8b280c5054207d4aa0c2031eb154fe2e085dca8f7509c73d805900aa083407d801d002a05cc223947b00fe169c30281bb0a3e54f6784946f22c345840db553b80ba54e61f58410aa6f1124215553582e61154a8f9533a0ea16a2a98c40108ce4d8469b552fa89207c2a96c1992a4754a469b551f82e61ed422a85a6a84f0434087820d2a463e240b2951f06da0f94a13552b803a00542259156a84f32141e99426aa5303b405c5527913a105428f8146aa4b1eb49e35523841a009c6428213043208847ac8f491f3a081c3369516a9d353a46d1551f990a547c3b193c6aa3f0c240818e1f02163b3c08680fb0e6e0cc4a8f952187ca3c22a8fc05900aa064ca8ec123104a21040d8551b88ce546605c8d36aa2f19249e35515841a2274013852d082e196c0fb9513840e3d62a88c4e109ca543e2068f90aa1b0fc4221840caa1711342d1550981ba119c05955078f1e5402a82c0850165540e3c28601256154061f28f88a9ff10c42085177829e45dc09f54fd846e01faa7dc4cf0ba553e62338f9909fe3e4241bc87b106d53de7ca94f588fa368aa78c08301a24602a74c2bd1f1d4bce9e28da2a0eb53a431b8f090b2616542c085970c0a13847cc85030c4e41d470f8f951f22038421b94f11a6e53d473d92f31d9e064c07f90a2a9eb3c2407e90a303263b3c9b094f381fa010c0198f0900ea53cc0938309036e210c403835506da3e22a79c825108206daa78c43708ce067c42354ef88fa3e4c1f594ed8a621042a75c23120f953a631b8f090b02165c0aa814f1c3e39ec0818144a9cf133c2e754e5938226f403f54e388a218d42d454e18426083c7c483251e91537e0829356a717011c9c554dd802a007403f54db8026006c03f54d9a13a04ca193c32706321d2aa6bc4310949535603980770b5213342d554d38086448aa68d3c72949533e09890992139533627f840ca9971e043bf842aa3eb011c1f591f4a993114c316907ea98f04d418d83290e951676258859ca98b42cca61c6f90ce953061f8840ca74305549d054bf812a025c36654bd8a8652ca003c033037221044218825100e001c0925437844a50daa5dc07500fa02dc012840ca97301e40a3549580665252a5bc03302b210f4a4a54b58106119c05a54b382ce4bcaa58c03901da01fa9c2c45127090ad642a889e855b0ab415a86cca95f01dc05c54ad8a5a04faa55c0ff061e048aa54c2670169529e0158425040909de03c807b0cde1a8a137c26f0d5609da8b1d1630aed52960b3854302894d5e0b69356a0c701dc83154a380460332a50c20f269d527e26685850eba1462a4ec0df2879428e0d990a3024941a607b9068a93700dc21c9120a933112c286840c998b0ca4287946090fb21f4662819719a1525e5378a5d07762962419c0d310655256890949390520492a48c0e5291f024406648b1900e22c29c7d38f0ff552360219140a91744843c7887906c152260b685030b55521e076948582d206f2a41c161020604caa40c62d28b145560e09154a8ff201c40d9180a8fb006c03180b8a8f705cc22385aaa8f305a409c5477827e24ac2bb544f8a4e513aa3ac105026d511e0b09446a8e745940615471804202e2a37c14f027d51b606f9140a8d7008409854698d6e16e2a33c17b28cb179c26285b4a8c721b44024953a2ba02c24a8c95112a601faa30c16b0271517e02f888b080951762259458a8b7421428b545981e212e2a1ec8072879216e42d82d2a8af01240278496a8ab140c99254538dce1da43e752998ec64a62a28c5ed0bd2304a608cc110bd6305219bc3370aed513e21e86070822488691084a4a89b1aec35f82c4a89710cc1f584e5082a15ec45188c6a8931b843285447820604c2a22c1670a8e111c2d3544388be124aa20c54f0aae1d2aa1fc841104a048aa1ec843036d50ee1148206a873040c0b08144a86f070c0f8543585523d62a19cd2d069633a2a18c7430e7a19441f88678a85f0c0c12c838aa85b05a4098542b8cf6480c3394ec18cb208c43284d219d8234840cc8e12a51f0614947542982da422aa13c3e9284b1e6c3d3874aa8471c7c1f4542181ce47ba494c6cb04b224a42e650d98e924362a0fc6cb04b2096c48c541d8eea1f3aa0dc67d126950663c392cca82f1e1c973c4cd25cd50563b984c5242d47568ea9194a82748443e6401191160042a08c7490b7a17248118392a81f42ac2dc540d8eda15b4a05c7bf281347b43c85407885224d49f985630cf642c41159405804e080aa01c5fd0fc15006207849909194ffe0b28146a7fb237c49353fb925e232c38353f980e6050a9fbc7850bfa158637e8560a1b3175423290d8a7eb13542ac53f388521e1c2ac4d118ee634429f8c5c9204945c64039170a7df1b8414d53ed893219f438353eb81260e3a4a0c88712821f3a9f4c301213a0cd29f3c7cf0d620dca271c8711172245418984e30f29242e3c988b912154f963c38672a7c723fc42e53e185ea202a9efc68d0f6d4f7646989310f894f6e37386d3093e1c1a9ecc24106e548e633e82cb0e11) (ReplayFast.packedGroup 6 0x4ede0a680430066014400a907d289620d49db9120a89705c47848173212b03ec09d946f0a3e42548d753b782e2512a202c1bb1f26192c7c884491c3e3e5c27294e1295e3e249db84e5029a010c0198051004253a42028855100602e469b80dd01a253daa74c021017234dc2338f9929923e529dbc4e5029a010c019805101f60074067805f22425254453888b105210149db95311e12067c69b80f11f2a18341ab857ea95f1924224814d008600cc02880fb003a52bc02f949511161014a7480732a623c240c9951502223b3aa98c073296203d469b84671f29545664281931d9e044caa7874aa9d305340288021002a41f405c816f1a6e4e9478454e18c92387c0dd8f930c963e440a6804300660144010801506120c040f793b7066220a489080cf20fa02dc0b78d3701b23c22a57c015019e41f40b7944b9e1203849c1c0d329ed4d26010801d002a009c9a441bb9c3e2a2c0dd8f97270607d2a13c0dd1f294e0e29683eb09ca100c83f8890a43314b4411907f913a10420ddca8b1c3e11543258f910376309609d801d002a009c067807f02e605c47c491af1e120d0410180d329d106ee1f58455029a010c09d803300a2009c3fd880700be2274421888b0806138461294dd20fe081c8d787b50b5618140dd81b71e1141fe22a865b0d1a105428f85a6984b04ec0b991af040e196c2094a8b885e07d2334d39d082907d63258f90836b053402180510042114c7ca93ab00b352bc69b4051a84e39ec0fa8f8904423e74028844908aa113c7c98f971f22016470f83552a6101660fa8f8904423e7410c8f4904263d641068027190a0162028c1f51f1208847ce82191e92084c7ac820d004e32140288059aa764dca028c1f51f12084c7ac820d004e081c0fa8f8904323d241108f9d0c963e4470f82131eb2509c73d80590cb619bc7c980511f2e54c4296835d289501460fa8f8904323d241108f9d0cd2192c7c882131eb219bc7c983eb0d1a19b432d86491c3e01446428a8b0b4e16840b886051e1230943a58113036930960fa8f8900a204440dacecf06aa06d2545d4271cf6017402c80fb0a3e10544478839027d225e0b894b08ecb0c048494669803a0054013802121e6387c0fa8f8904423e7410c8f4904263d6410686490c961464103907503ea3e2410c8f4904423e743258f91003a0054013802121e613841098f5900ba321432d866f0cda1a347c9874b07d604442018ecf1122222c44e882d082a4e8428f93911e110ffe33482050dea1a8a0fac7651f3a086c7a48027041a0ffc0f886e1042a3d64101824b053607d401090a70ec254bc205849529ba03941e992d487ff083401387651f3a08547ac820704363d2400e8015004207d487984e100ba016407d8c8506120c040968327282e387c33881271f26208c414889715163e5c0b990750a0a01dc22684511f223e541f583ff29f25462545d4271cf60174a8a4765803a0054013802103ea43cc1068029190a41fc70f8c251f261124aa28f59041e3d2490c8765064e4e9c5455219a6ca1924545507f82d604b4aa8909906d9309600e8015004e00840fa90f3284e39ec1068117184a0c249b28f970a5a41fc8b1c7610a3141fe10693651f2e007400a8027004207d487984e100ba016402a80fb190a41fc3c5875d0f3e15ec3a588c3022220947678125274254b4784507f889e4d947cb836d00e605bc78491630c1a181483f8f94984b045c0fa84e1284e39ec02e8059041a03ec0938823184a3e4490c95151f2d48660b987b50c8e4d949c1864b0669309607d805903ea13840938829112e01741f5840283eb509c73d805900aa083407d81f51f2648641848301184a538470f9555066a192c7c895311f2e05cc3da953508aa147c2d594dd0c0a06eca9e55558ec64862a70cc2524320c041068027190a042419494e10e963d64a9dc66d040d54c62968059276e208c44e953aa9af4f1496a547b8c563e62612c02703ea51ec1068f9d042a3d6410387870efe196c90c8301284e1d0410d8f49064a045470f87371f2639ec02e8055004207bcaaa8f910ca20fac36e8c251f2e05cc2d385a108a201dc3028f95016e54c469b885508ce22bca6b4c2580b214b4a2584e50d063092aaacf9d04363d2490c81ef064a387c18480fb0042553403b844b089a3e547cb80b71a6e548402c80550c1a067ca1f554d80521032aa4c0292aa548660fa820d004e00a4aa4954d1f3a086c10a8f491eb254bc103921906da554e03d840caa9b55240fa8f93284e39ec02e820d004e32149b28f970a5a55341038f59041e3d243258f9107d6554470f84e50806224444e81f7082955460b5909d2a9f1e7c1b6554da84e39ec7c9820d26ca3e5c296805d00b203ec32d8417111e20e4a56554b87a63e3a9b2c17326c955260fa8f93284e39ec02e820d004e1cdca3d87ab06da05cc0b58f971c3e14b43248f49041e3d64103865b0c8e3e441f584e52a8f105415a8402a8f708347ce82151eb2081c853867283eb07d43ad81f5041a009ca3d8f9d042a3d64103877f04363d24642909d2a8e5434a97554783ea0c04826547b83ea1e2c1068027190a1e7c22487ab0f6a551484e8f971eb2387c1078f490c963e44272868d1f2e509c02e805900aa008400e8015004e00a4642842b0a3e46c42ae857b0e96122446081111b46)))) (q (q (ReplayFast.packedGroup 6 0x512c7848f93085e4e921f7d5330b4d09b622a827f00a203ec00e801502ce01fc067826d292a10bc7c983278a8e54cca22426d82163b3c042801508aa00740b3807f00b605540ab8f091f121014a9880e72a6a3e546d1851f0a8e3e4c1f593c0801b387c642800d029a05640ab8e7b1f2e3e249e68327278d003669b81d7023e387c07d801d002a049400680cf00ae036406e80d11e123e546d18453080a01fc7cb80b382c605bca798e7b08a620b44538021004e32142968bef0af646bc1f5878b019a0ffc15c93a91f21003669b81d7023e03ec70f812510522054411882f04fe02ec7a4803300a2008400e8015004e00a46418c85292a10b400680b3296e10e42198f951f223e4c20690f3104e4f1c3a58e7b02223b3caa280851eb202c40e0826d0ff2116423488ab07de131c09f4827990a1d0c335842b288211f473d8da30106209a059ce1f023e34dc0eb827f01f60144a4a842d024a208c41780291f2e02cca7bcf91212b103427f8f98816710b407d8029190a10bc21b8f931f2a4e9c20293c71e1239ec84a946f0f6a147ca9a400d84fe03ec0289495085a0494414884f102a007400a8029190a02cc005800d010a020c7678da30216044c0888e7b0e9653dc7cb93a71f2610c47ca80eb00fe05cc7c494f9861e076aa7bc0fb00a20494a5b8bef1f2a53ce23e8f9283af387c01484e103ae53a67cb94e189ca3e44423c44f0819075e270811f01763d2470f8f9908aa32140eb8e7b02ce4f342d385ab036a51142a486050c4e3c247c993c71f2a055432384311f22119c42341d780a203ec0a681d70f164b4e3da8f89061e048c90cc82b10f60d820ebc14d08aa00cc07d81b51e12036490c8123061e3e240b985ab03ae18148b052198086115402880fb0052208c414882f2242075ca258f93085e543a0ebc1b51e1248642d341b58c5605c42d5411f9c3e32140eb84e1023e53a469b81991d9e3e640858113022239ec0da92d31f2e18ac0b893350b554b4e0da90758052544244bc455112d047e08f84e10066014407d8021005232147848193033e3b3c69b8f990216044c08891f51cf6010c0da95111f2e4cd4a668f9126a23e5421b9121108a20d4a37851f0b420a7e30281b683af02ec7a48e1f0066014407d802125a652bc73d814d03ae3c240c9819f1d9e34dc7cc811302220a7c7cb90751f2647d4a70843d26a23e52a70c14d008600cc0289121108a550c0db51f5819e4d8283ac043086614b4a5688351072448445381af0aed0a7e784814d008600cc02880fb004200a46429335299a3e448fa8f93085e02e403980cf053e448483a88350b52486628f946ea3eb321499a814d01f600a49d3874b0a020a7ca25817310623e24412830f024d0a7e01494cd1f220534a6e85ab019e03c43028f95086e53ca0ebce1f25a652bc73d814d01763d240198051190a53847678113022253a469b8f9903ae537406780f51f2a0a7c7cb93350c5616ac2d4850129f213fc3a58f910a8a10dc8fa8f92853f03d47ca80cf029a010c019805101f610f48908829024e0c3ca8041d79c3e02ec96994af1cf653a469b8f99029a010c7a4803300a203ec013807302e205bc7cb8f89065a0c3c0938829109e0a7c0eb932f001e3d645f795451f252fbe2199218853f014405680af224210f47ca862f17da12e42ba869917dd0a5614a86bf053d53a60109528a9c30084a9654af803a042c767819303323c2469b816329614b4e03b81b503ea39ea0dac4551f2e113c7c884491f260fac2298f95085a14b40da889d29fd07d6010810b1d9e06ee0cc95188177387c01080bb1cf6042c76781f51e124b4ca9681baa5a7058c64284e10c963e442728f971f324f3422a862b0b5506ee70f80bb1cf64b4c13f81f51e12058c0dd805101f6008400e8015292a033c03f8453276f3e5406e9518a5a732140ac81571f2e3e249e69517064f1524a9a427f804e4b4a0fac1f51c3e02ec73d810b1d9e064c0aa81bb00a203ec00e8015004e09fc1938f9508a601fc0b38f9709ca4b4ca4a80d901a64e8e9798d36a5a7011c0228f932a8a3d62193c0bb1cf6042c7678e1f01c22a2c7cb816708aa0c9a545c0e10326055407d8a8a84ff387c05d8e7b02163b3c0c98155037603ec03b8073019e09fc7ca83271f2e2a2e272860d214520762448f9a864f387c05d8e7b02163b3c0c981550376014407d8c85279a0c9c2709075292a16a402385471f250c9e05d8e7b190a4f342d385492a2d09fe067807300ee042c767819302aa014407d8c8501d6368c020949509c213947cb8f99279a189c2d541bb817639ec086810f005232142168a8b1f26192c7c88439086e3e5c7ca81670a8e537421584b10a0902ee70f81bb1f26192c7c88327086e3e54a7a814d08723e5c00a80fb005210dc7ca8449080a3c249d1907d289620d440e8831274e015c0108027190a0ff469b80bb08e611ec99f86cd1d9e09fc089811125a607c21fec08307f94e8e21b8f9500ae053407580f11b4634dc04183fd103246021fec19f00ae457441280b307fa4e8a202c17101ea5372193c1bb1f26192c7c884491c3e0534021803300a200740138029080a4e9c9db8073019e1fec403882f10260c9c84a8f09296203d40738d371f2a368ca5a825f0eca07c2193c021003a00540138c850f6a54d48d8832706d9) (q (ReplayFast.packedGroup 6 0xd047c452d38086110401980510ff6227420b52799cf63d648d783d186960f428fac65b0cba544a8b9c44100a203ec0148077212b033c39ad511292909fe73d8043001a3e740608f97088202cc70f803300a2009c13f8f930a5a1cd478491731f22425406780ed01ce4e2c3fd8d371b46206c44e9359082e0a8432e9540a2e703047cb852d001a3e7422080b31c3e13941f5840310aa230ca83857aa12b00347ce80c11f2e11040598e1f00a200a484a8f952a56112c0b78f890f1e3e643179511097215ec381933b119142560068f9d01823e5c0598e1f00424254a8c800d1f3a03047cb816f1f121e3c03d8043088202cc70f803300a200a406e9121118e54442bd5095808611040198051004202e469b80dd2242231c0de86052a0e15f239acf9d1f2e1104010819f00b21cd213fce7b004209fc03b844508863e547c8951b0f5203047cb8e1f09ca010c0068f9d088202cc019805128bd1ea606e87a88e6b00cc02880210052064c0cf887b1d9e34dc7ca91f52a22183419b427f9cf609fc021800d1f3a03047cb84410166387c01980510042007400a88351072448445380cf00fe11647cd852b0e6a3e5423e8da3184b0344a8c4735888203843038f090afa05bc3c78f8888b311e4244829f9f2a035c6d1427f9cf6010c0068f9d01823e5c22080b31c3e00cc02880fb004e04fc2958f9b08f212247ca8da301ae1fec8b280c50542080c13f40c1816600347ce8e1f0066014407d802700520304784829f1f26111c22c8f9501c210fc39a94af033e39ec69b80430ff64594417813f0a3e10ac37c8c2504060a8406292f2984b46bc33a81730f420fba39ac00d1f3a11647ca843f01823c24070829f1f2615940598e1f0066014439a8e7b02163b3c6128da300822fbe93c933e8e6b0384019805101f6320c02187fb22425254417882902461d645f7813f097a1dec29982f50e692fbe070860b17dd309678480e11c3e00cc02884891f36182c4a4917097df010c8b848ab908a06ca22cc29f1f2611f4060829f1f2602cc0068f9d1e12368c06980410052008470f887b088e01447cc84590876225ea668f9088b300cc891429f816600347ce8e1f0066014414f8f9508a2116473d810b02ce3b3ca6e80cf01d64e2c6d1881b267d116614f8f9508a230940608f09053e3e540108e1f08b221ee0cf93511a6d20ae3d28799278d11660238051001a3e7421a80b31c3e00cc06091231e110a7e0608f09053e01ec03984591f2200a484a44599c3e00cc023800d1f3a10d402880b301c2200c42a802108b10a7e70f8033008e00347ce843500a202cc0608f0901c2200c42a8021053e53742268f9108b30faca8d8400853f01440068f9d0166387c01980c11e1203849c5884300ee0a7c0238051001a3e7421a80b31c3e030478480e101f6321422c8e7b295e52542bcc4e10b4616ac2a487a5278d11660238051001a3e7421a80b31c3e00cc0608f0901c2448441487fb105e03ec2bc8ecf08b23e6c298946e8af34e8448684e126d1116608880271f3246dc9138203027609fe7ac91af03af0d2caa540c1816600347ce8051003a00540b881d71f2a10fc13f8e7b008603047cd862108b205c498f40c18af23e4c13f8e7b008600347ce81d71f2a10fc0b880b31c3e00cc0288531018211347c883eb08222274413c7fb27561ea606b93a2818314c40218051003a0054a58807f1a6e033c07393ab20e203046d1457984fe39ec021800d1f3a075c7ca843f02e202cc028801d002a111c22cd4b100fe34dc06780e72756368c8b28083230109fe0b88029190a043c086827f1f26111c2a3842b28f6141213fc00d1f3a075c7ca843f02e202cc70f805101f6007400a8029008e09fc7c8844d295e01fc067949509c2103213fc04702163b3c21f803300a209fc69b84058332021406e91732a1109fe0b880ed1f3209b631581bc83af1144202411f990a111c2a380bb2a4a0fba05dc7a10a920fba059ce1f02ae3e240aa9520801b387c00e800d016605540ac8f09112e3e5a059c00d04fe047c05d8f491c3e00cc02880fb003a005405981d71f2e115444b8f0904da01fc1f780cf01ca03c428f8da31f2a0ffc4868e7b0216151c7678f93011610c4a3f43ff906220bc412883f024a06cc27086050b5509b622a805101f6009c0b381731cf63e241878123104620a48b2884f06823e3c1368c2504060a8415e80c51b4509b69a78f5883af387c08f827f001a00a40eb947100a203ec06780f1296e3e520ebc4e129c102ce08f80bb1e92387c01480b309c253a43c5805101f64b4a059c78b023e02ec7a48e1f00a203ec092882b10f602cc7cb87b51f120c3c1b040b3823e03ec70f8125105a229c3c58029016615fc2bc84330a3e3e4c34695368167075c7c8800d04fe047c70f805101f6181405994b71f2a1a64a2e40b3816600320ebce1f023e03ec0928829001a09fc028949b0167033ca38400d9c3e047c13f8d3703ae00341368f9702b21ea407d81251052014422c83ff29ba3e5c0ac805701b203740688f091f2a02cc6d147a980a203ec2168453284e525222cc0fb02b20494414827f00a2033c1ffd49b0c8e3e42136c27f00a203ec00e801508aa1ea43238f9104da39ec0a68125104620bc1ff807f07de033c28f9495086e3e54202946f1e110ffe0a6805102e2) (ReplayFast.packedGroup 6 0x39ec0a781051d9e010c02880291f3252647c8803708722fba40ec00d1e120a7c6d180d300063e5400381031cf6053c021805101f61114228844b1f263e5c7c894ad293620d214fc0031f2a03ac14f8735a78a34da14fc00700063e543d08f97053e3e440818e7b001a3c240a781051d9e010c02880fb01b2065439a81b3293620d4a5695431f251e8600e801502da114403f4735853e3e4401b8007020639ec0068f09029e010c0288843108a201ca4d842d1f2e05b4a6e429f80063e54003802904ff52647cc4003801a3c2400381031cf604147678109020e0144010802900b209fc69b93c30e6a000c14f8f9d0052001c083810900b2003478480e1020a3b3c0138da30f423e4c99f881b111a47d420947a18e6a00dc7c880070052110c206850d1f311cd60148007020e042402c800d1e1203840818e7b029e0414767804300a21fec8b28735267e368a39ac007020639ec0068f09029e010c01481070212016407080510ff61cd47c981051d9e09fc69b801d002a03943d08f9702da2056223807e8f4303ec0288007020639ec0068f090052041c0848059029e010c07087fb0e6a3e4c417813f0a56207239ac007020639ec07d800d1e12053c0828ecf105e459444e829f1f3a014401481070212016413f8d3701c2007400a8027295a47d47cb816d267e368c072807f089a3e441f58412853f00a40038107021201640068f0901c2040c73d814f0086014407d8c850e6a1fec417829f027e3e4c28f94ad1f2e05b422a933507dd1cd601b80351f22192c7a4429f8892014400381051d9e040c73d800d1e1200a4083810900b209fc69b80e1003a009c8b29545235e425c99f80e51b450166216843f08623e7402c8f9284ff065401880e103a7053ca694059990a10dc21e8f9104fe3e5a006c0070212041c00e8029190a05a40068f9500b25374a588d3703a610fc21b843d08623e747c88f971f2609fe32393a70e95074e0828ecf020639ec0738da3010a00c406780430212041c0288c852302206c7cc880702a2054c7c48f97198a140c31594890e961e0483141bb8f421eb484e405980b23e5c03b8007018305a431b81bc80b310b403b800d1f2a001c0b481031cf601647c984431f2203042958f9b037a186c7cc40c1806e040c73d81530086014407d813f106a1ea48904059800e040c73d842d001a3e54013852d00b23e442278f9d018222748fa84168183040c73d8153085a01dc0218051004202ce9d5951880b3040c73d852d085a0fac83f8037020639ec0a9804300a2209a006c00702d203d47cc862f0379001e02880fb0042007400a8e1f001a3e7405980c11f2e110413f810b1d9e0164003816303a63e5407a952b00fe3e4422284e51f26011c0dd949483a709fc003816301823e5c70f829f09ca3e440e9804700823e4c6d1844301ce53720e9ce1f01823e5c14f802903a601dca8841d39c3e03ec010827f02163b3c00380c11f2e0a7c2728f912a5a02cc0068f9d0882014402c8033224220a40918309100645743fd880d22ca058c00e8015004e01fc05c84431a6e3e4c04280b104be07c47a4830f03a63e248c08da3019a0a849d88f59275a4ad4103429f800e09fc0858ecf1c3e0084a96827f000e058c02c800d1f3a03047cb84410166387c02880fb0042007400a9495024a011c020800510523e4c6d1881501ce01fc2218f912a12548a003c05904fe042c767800d1f3a03047cb84410166387c0288f0903260a7c7ca860d0e6a3e4427280068e6b18340858ecf032603ec851860d02163b3c0c984410066014483a84431f26011c8b8429f9c3e09fc0858ecf1e12064c02c800d1f3a03047cb84410166014407d80291516112c14f8734951701640068f9d01823e5c22080b31c3e014407d8f9109ca525414fc047008253d47c9405984fe03047cb8e1f005201642728f91053e3c240709278853f033c01081632a564eda02cc29f1f26033c13f800d1f3a03047cb84410166387c07d801d002a016403f94af02ca058c7c48f090f1e038406990831f2a368c29384811f350166545829f1f2609fc0858ecf001a3e740608f97088202cc70f802108963e441f5805901a24d8c6d18823113a120420885271f352a2e3d48f94853f03047cb8e1f053e1384272950d1f210a7e13f810b1d9e02cc70f80fb151604949b194af1a6e4f14222829ea12b035c7ca4a8b819e09fc0068f9d01823e5c22080b3003a005441688a715163e44221807f02ca058c7c48f090f1e550c2bf4a8b84fe042c76780c11f2e387c84a8f0915164e0a84ac27f019e00840b194dd088a3e5406e952284ff00347ce80c11f2e11040598e1f00a203ec73d804304fe42547c884e5292a4de4295852d1f3611647c9509584fe39ec0068f9d01823e5c22080b31c3e03ec8b990951e124de42209075008600cc028844b1f2a03843069170a2e7010c02880fb005214ac2968f9b1f26110c22c8734a12b45cc7c9844304fe39ec021800d1f3a03047cb84410166387c02880fb00524c7c7c4816f212a537298fcf930886110407d802925e71e3ca889083824a420c2bd52799f2a112ca8851739c3e00347ce80b301823e5c73d804304fe45cc93c94711a6d4b4e447805ea4f3009c0068f9d23ea39ec0608f970166387c93c820325a603740688f951b4654ac15e816f1f1e))) (q (ReplayFast.packedGroup 6 0x3b3c001805101f608bc1128f891eb21e3c02280b2823f001c73d8c8501763e4c086810f28820f447cb81031c3e13940018f49023e08a47c4832d0f1e0c3c3b08bf2823f001c73d83d11f2e040c70f84e501763e4c19380530066042c767805101f63d6402283ef0167420c2bd8193023e231c7848da3224202cc84a43ef81763e4c0038e7b021e155c642810d28820f447cb81031c3e13941fd87610cfa195435d86dd0cea2d0433f8b3e821f0f447cb80071cf6040c70f84e507f619f405d8f93021e000c03e802907de0ffc0eb87370a32309c3c78f89045e195a1ffc3d11f2e001c73d81031c3e000c11482251f123d24196878f061e2fe21f7c0bb1f260f447cb832700a6001c73d81031c3e03ec3c581dd21050f4605d8f93000e39ec001807900fa00a4642854707de532c3ad93c6864f001c73d810d000601e403e8029190a0c9c7ce844108763e5c7c88547081a0fbca6584f4864f001c73d80530206387c00180fb045608c411b8f591e923e2418781f51f2e0f442ce812683eb001c73d810d021e000c03c807d190a4cd419340bb800e39ec086810f000601e403e8c85017610cc21784351f2e3e447ce93350c8e0fbc2a493c68177001c73d81031c3e000c03a81f5000e39ec0818e1f00a6000c05d8f59044a3d241148f8902163b3ca5580071cf6040c70f80511052213c411889d000602ec7ac82291f1208947a4830f0822003c0ed411f800e39ec0818e1f02161cd476740bb823e3e2405d8da300a6001c73d81031c3e042c767800307fe08c47a4861d29561cd60cc87348c3b000c1ff82311e92001c73d81031c3e047c7c4830f0b3b20a442794a087ff047c7c48053000e39ec0818e1f00a203ec7ce865d082e227c452882510da0774091827f86ae1a1a0eec0071cf6040c70f810b1d9e06641ff8d36823f02ec6d18021000601d406682a100a208bc11b8f491f3a070442c40bb808e014c0038e7b0206387c019810b1d9e000c03a8051004202ec20b865d1f3a08c411b8f491f12047c890880510522144a55827f033234da08fc00300ea008461240bb800e39ec02380530206387c019800300ea0144010889d184a1fea029c0071cf6040c70f810b1d9e000c03c807500fa01440108c8500b6014c0ac81571f2e3e24114811f017608bc11b8f591f264f1c7a48f9d0cba07043d683ef0a3e01646d1808b2302208420b4059819a0a8442c4007800601e403e8c85000e147c02c814d02a2054c70f8f891f2e06ec1f74059800e000c03e851f00f201647cb83ef0f321674001813b03ba08ac8d741dd800e147c02c8f970b3a3e743af8003005201f40eb82250f42015c3d48ecf1e9210ac32d8f8900f20fbc3c5807500a20084642868711ea2094425861d213a387c18794ab03ba066412f80b71a6d1e86001807d000e147c03c80591f2e0fbc642881d0f423b3a413d4630d0d2076014800300fa3e7402c8f97103a10eca7b481d800600a403e80070a3e1d7c0eb82251e9200d421581ff008601d40288021100e206c99f80cd1b451d7e2ce8f89000e147c001807d00f201647cb83ef0f16014407d8c851f2614c47cd875f044a3d243d4861d213a387c30f830f0b46138490c81268c3b001c28f800300fa01e402c8f9707de04ec30e47a9800601f403c83ef190a1e9408947a18eb6044a3afc59d027646ba30ec73b0e7a1d7c3ae813902291676003851f000601f403c80591f2e1ecc1f741d7a98610aa089c11326f9016600180590452075c7ac40599f12001c2968f930052000c03e851f00b23b3c0828e1f0222044c215813b190a46bc112822b0ce23d241968f9d0e960c3c3c7875b16250166003852b1f3614b47c9800308f23e5421e84891b461164021813b00a24cfc40d8807006a3d241178225235d001e02c80071e1202ce31c80b287a3000c14fc07d20e902ce935800280b3001c78480031f2a01640a88f8904520f447ac405980520a7c70f810702120164021800300ea014407d8021027e20bc0594505801e076214fc0330086000c028829f109e1ea4890843f1f3a08ac11882371eb23d247c481c129f10ffe001807528e109fe187932f04be02da003c04300a200a40a780071d9e044c08881051c3e00cc13f8f9501c201649c7429f906a243213fc0071d9e041470f8111022603eca37814f004221ec07d8831104a04942708835114600cc021800300f201f40288029190a09fc6d180d3081a44847c8843908763e5c7ce933507fd09fe23e8f9304fe3e44217850484ff000c03e954c800f03eca378831106a209445188331b46001c7ca829f00ae141413f8f908a0b1204a778f9a853f001c7ca8043029e03eca3788351066368c418882500a209fc7c88037224210bca79427f9f32000c03e80292932103470f84e12741001e021814f01f651bc41a8007000601f4028802901c245dc3068f971f32225c006c037086e4482003c00300ea00840ca95188007014407d8029000e040c73d8043001a3c240a780031f2a0a7c6d180d3104e3e5c3d080f11a6e00c42828f930b3a51bc41a9121085e09fc7c8459d8a3e14c47cd861d20c6140c7cc4505801a3c2400381051d9e000c7ca88271f2e05b440e829f1b46040c73d8109020e007400a8029190a20cc28f83ef085616742824827801a3c2414f8da301a6000c7ca80070206) (q (ReplayFast.packedGroup 6 0x559644095638b721acc48a55619dba51d4716555f82f62d6aa5ac24b296a52bc40482968eef1ddc48a528d8276158a155c86511960aac38481f32519557631e876b28fd556e33e9298aab31bdc3c18674aaaf15a427548d591a2235448a88870d6a0dea271c75109c5555635e86cb05390fce12586e1249a0fccaa55551807a00e414a554f83e619d2423d39f108e194aaa6c0250052061a1fac3f5108d4a8e3b692a2aa9749344239298832300a40c852cf8ec64b3a970c76f25c1462e3c3918aaa8b02bc36d82729da303bc05b4d399c423b440cc8d38aa8738e46a8819f1e5155060d28f28aa7b05ac9b35535849e0bf41d78390aa6707ec8f855318cfe1c22a96c3c72a5709541c75525a83e43641c855239c4a3b5c0cc8d3ea5fb0f1c97e5521897e5452a8dc1211c71546676e8f1d032a351aa8bc1a10346337aa8ac45b0b71544ea5f80b8aa2306840d18cceaa1f45947ce4bbd977a024c14e43f387e61b32a84c0ef017d541e3748708aa031a34a7bc77f0ce953d60f3802ca9d353a47845489a8c6522420650d7804a435aa79c3f3081953be756819d1a1953a669b81951d9d538e3ad868d256a5386a868656a9bb1db42b48794a9af19f40e88652a9a73c4471281931dad209e21f8826a99b22d434354c782da04d2213c04f084e00b2a60c0f10301237e46f8906a9731c0416051f38d8a1b2c8f954b79f8638b42728fbaa96b0a6c9e282bea96312fc2dc54afa9ae0a6aa56d50d0ca2112476054ab9e4242c42b154a986064f2c1c94ec19d821a8c3285489a8c601f42279488a937438c102548983e2194a8f8c76b0dca19fc33091f10f2551fe25f8912a8f7194c81c865885071b8414186530cb2113c85c5473a83e43641c954638cb23b040f851fd9a2213142f691fd1271517e04980bc96f71cdc5bd5237849a48daa2ec6fb058248e433a54518cfa1c22198d3ff028e0584198544b8d621f3a86ec749060243742ea544588be4992a13c4650059507626d84630b994fc6016804f24314fae36f824f052d4f8e9e593b4a7b3092c36f86cca2031b7c22f9100a797008c0138188a3bf116c8ef53c1859a08f49f182729217242c38453b7804609345de5211817a02549f5486190c224ca25bd2110f9d12d625a84b6a7634f4c89992dea75b0bdc1cb93d8a7530d5c3b78792a5771ef495d52658f7a49928fac6d123e94e9e3689172a74b133493043fd82aa0ff2851c15521454e8e0b594c69253096c49451b38f7a46ca4a0c7751281309e2208c26a2ef04048bb411f8ed2047a608d451182105060368140a737040c94d539588aa4e6a9c7c5bd27e144d62f39134a4f30be493c52198dee48629c1c6e7283915fe220857e8e6b012c39a538182ae52aa9bec0d7267d4dee06d94a8a6f3035c8c0537188a253029b7c15329594da606b94b4a6cb08649e5535988aa4dc2900c5f524014d560b894e2a69304b49a4534f846e4d929a0c22b2a894cf622a93a6a67703449ac533581ae4d02997c0e326792e4e3688b9292231dc4488490d829a2432482c77112090abe11382ae91d300ec474531f81aa0b54a398866a5e705a49b352b78f064e02926c763249920260e1880892830ee44a09136a4f309041dc8372a4331e0ca1549018c7a240487451f5a42a507240ec301103945ce908941ca2af067c713515385b64b5a84ac88712661f0a841d50d0ce541fe35286ab26a941d622a85aa831b08cc0c65069845a07c2194c16b02720ca4a6c4f9d887a038c3fd4f9781e202fa7cac7610cad144646b88c689fb13f4288874a9f271c048f74f91a56e07c27c4c75b0ca53d6637987211e931af42494c858e021242613c221184b057c4034bf98dbe1c822bfc15f0f1e15fa5f9c0ef03012fbe07491ee95171b143658496914f03c49b048978d761b1414b488d8f02158a43dc23520d12166050809f0d9920ee27f950c906b1d84087481d85fe00b23d6c1c326dd1ea61f894988f4324643afc183005911a636b845b08d11cd60b191568c8f1ef48a9461d85fe0c0487642ad855a167607489228af7432c3854459a3f20bd493f42c780ee4e5215fc2c70d8a0afa1ffc63d0dca23fa1f7c6ff078a09541f382c487a30bf41d5904c864f13742e6429f8f161fc2112c75b07e21d2c181802c83eb13542fe85cc83bb0b848a44181812602da093c6d127a5047e3a794128177060441d8822816705349bd40538266505c0984051918e15f2003c40d2a1a0fcc24640038006014428f8007297239ea028c053000e39ec0818e1f0066000c03e805101f602ec7c9832701663e741158231046e07d47ac8f491f123e5c022830f023e049c414882d2242229c22c85771f36181c7ca8f990e36520469b847d01a2368a08fc00301663e7405d8f9303ea3e5c0038e7b02060a7c70f40b381763e4c1938053000e39ec0818e1f000601f407d802907a23e5c0ee80b3045e4bcc7c440b387a23e5c0038e7b0206387c001807d005254440598f9103ba0f447cb867d01763e4c1938053000e39ec0818e1f0066000c03a807d00a203ec0148125210620a4416878f114e3e242bb82290c0a3d64022912108b23e6c3038f951f32103425c850b021f1b7432940b381763e4c0038e7b021a3214087944101661d6c08f40b3800e39ec1e88f970206387c27280bb1f260c9c02980330216) (ReplayFast.packedGroup 6 0x24b442f88bd11722454a6e903b0d6a1a9c643834106b60d641ab867d0a6e300494c86dd086a1d8c5d391d90ca60e7c06d81d104e92f6e3a8920b2be6500c3f286f7076e2f745ed86d10f7e304e497892d11de22e4609520b87722d8a850d3c70291304eac0833f2b15301e2f190a0979b094ca2e4a3d9826301c3a88bcd24161f94b018c1105f24d1417c876f0ea20e8490d9067268624bc4968927147a28e461d8c390986130447788cb1172417c368867f0dca562c3848707253e1e441ba81f703f20d6c0bc87f31f394d1655e8ac9158e19fc9a2560389aa57cca0185fd0d86175488fc177150b0be488f892720be0dd447583a1150956e61ec8296a4172d8c17c876f0ea2482c1d096112435482e5e68751158e43a449c87fd23862aaa5e6cbcd256e17f45338ca58742419c5a44bcd8f161fc4b1d8bcd159630f41d09066979b0be4621876f0f161384b1d85a10f761d442f18ff9194a482c2b486ef2c062f32905c7cf2b7224e4355920aab7325041cd83a1152256e453c4c1389c21e2cb1e85a1182615a42f18ff8ac7b301cb1dc4e12bed58e6905891cab9b1b9c8fa4ca58f1613842d0875117365734652560388be4f62a34c7ad0ced32965d38b9b097a58b260cc3d90581305e12589e298231e2c27085a10c7a32942b48c38980f1d4427085dd194e301c60884bf0ede245444088d1125a305c60a962d223e1f9460d4c1582f6305260bd62d223e1f945654c15a8d20dea608cc0709c2177460a8ac318860e845d18fcf07620f6c5fd83571f71301e27087510f160be417a8be718321fc460d8c110de6301c36b90eb182e1e1c3b186dd210530663f28c18ab9b15a46524c4384820e7cb01913306e530663a882f918321b443df892d1172310ca6e95031825310e3a882f918321b443df892f11de0cec19e958b182e1e0ca818c428a674adc37b87830bca14ccae6555baab6457a820d04106f558de3c3842927e658d69c68562ac671ac41bd54af8dea52bab18c22b041158be0fd958aac5b244c48a8939125a15cab15c8b92b5e0ce4a6e5629a7c2249ab13c67f0cbd58963b48902ac471b9c688562190b2063ab0fc4290ab54d163a884bd268958760499528ab4322e444d875109e256843c8561b84ce387a276c569097a1d4444d88b909da568481d561990b2061ab0bc2cd0e1122ce45984a4a5ff1b2c162514d873e453497f56158d8a0a6a9a3c6dd0ca115ce9a387be86bf1d442b9835f0f29509ea0e94270b99584e5338b1f161a0e8494482f72c23249c813905f27cd583e3df87c30db22e141d38a78ac1b1b7c14d560b8dd6198aab4c3db2ad130466088c1aac1317b45a4560782f62b2ab02c6d92579546e1d3951aa37746ec3e1511f8f7e58143688c18988724b462186f7256e17942998b48988724b445e892f11de310c88f85e5256158163df87c30da20e84564521b87421f0a299c76d0ad212f445e88b90a66486c81d50f58cfe560487a8708ac070e7c97f4dfb873637eab00c2f724fe4f4aaffd0ab25a14a7e3a894dd2b0230e288fd29f2b16447c61c529f989230ec3b5929e98873114ac58c42abfb02f4a2f80970ba555de3c2874a83eb1eec3c285fd03ea42842329576a29b44cc8a654f5ab7e53d2afdc89b125a470aafcc31d0e9557de2f19048abeb00f401d8334abe71bfca0155f18bfe4ac2a01c785280557be0bb9044abdb10a43c386f9285524063758900abd71bbc25b55e98726579e3a187e0abcb1e1c95d505ba0b64082af1c68b1269420e34590830ca1578612586df295f0b6ca5755df83f6198a90ec5ed24693046608921cabbb1bbc3e75579aaf2174aaedc6e70da212da541ca83124d37ee84a8dfaa21f1bd4887521d982a487460d53d98dea4f62aecc7b90dfe443aaebc8592aed57569708b0caba7138c49655d187061b32ae7c68b0e41447e2b4876d223d55e626d84dd2af21b32ae6c6011691451625f90df0ffa45142dc55cba39e04fa679c1a519e55726213942aab8f0f1c8f053e18ede4f82ae2c6f70ce54d163b693452075570e81d8bf6ab8314e42d055bf807e00f432c54f5a9ea211aadec0e71245555e25e9556a87f064ca1f52d98c7a4b62addd5a109cd56e63459298a883013c8d89441022956dea5f80bcab6b543432855b3a1ba1d2a833c2f90eaa419a86ec2ff21b956c640e874aab5f1d5425e8776ab5b117c2e85067897a419aad5c4990c7556a63c0934c8a5314a448a545d840251729eac73b27a9569e21f8806ab4b066468d55a38e02124aad0c67d07f61942acfc77f0ce5567639e87430f6d419e3bd9066ab37064c2755599809a013c33d55978d960a62a98c6e52a614d0e3b79342ab2b563c49687c2ab27103c331558f8ede563aac8c45b08d9563e17a84e2ab1b1d8c32348f783f623daac5c6e50cfe1dac33055898942036438595878d5e11b2647c2f5191d561607f8122a87f03fc0aa943eab0700cc01b84eeab0319fc3b58792aaff1d8c32b47778c7a1ddaabec07328e155ee84e8136a32300a40159190aaf3095c129802caaef044c0c35575912e1c82647cc8f09c555ce26a874aaae317cc9fa556f8b1a05d281dc75120750dde2dc86b706ed53763a894dca54312f4950555d8ea25572895c701225555b62338e44aad71c04246503b8eda40eaab4cfb328c238e2ab3c1931db9))))) (q (q (q (ReplayFast.packedGroup 6 0x31269458afc988f1b9487a4c3d8cfe241261dc3a3182b08f4166954497fb1b74542c76329e923560bb927289db41fc25b43f3924e1ac482f913686930d241f983c317f90fce3a88349076a1dbc27683f311aa299c1e287e516a62c7c0bd8a8491ab306c5658c4705f212fc0bd88d52aca3052608c0af19dd30062e5926489db0fcc1a48c1107862b2c1e08bdf0f761dbc3c583cd07a61fc460086dd0ec60bf492c832f2582045c3d68ba726020ea4497892d11de13b4ad08c3d2572312c0fd915f0f1e3d8a608cc1106922ff41e283b50fbe299c58f8ca506920ed43a884e1223e301a61cc7512ac107d63b185e303e930ce12287c698231f945fec3f316c52fb637d93e4972305ec5a948f986ae53721f9c78b0f921fc41a483f307821d4460891c30f864abc5558b91072a0e9c12782e913c62fb21f9c3f30ede0d243a884bf076a2a0c17c8b1e87e70fcc3e483c906910fce5a9876f06920ed437a96130f7613841f988f887330d5c090839906252fee08681488f8f1f1c1b94a83ac5a1a9c3568a830f7d2fde0bb88ea97671b9c9d34ba38dee1e0caa74ac790e20c4247ccb1f15c60be462145338ea2555a1a4c4e1069217745d1434986922fdc95b85330fca23e41d683ab072a1d44b07892f125a23bc45c8ac717fa2ffc5d9867f2be6570a563c8710ea20d5c17a958f062618f40908ac697471d4447c853307560eb4b07892f11de24b41a48bf7256e2fec1ca87e507b62e8c5d9cbfd17fe58bc5d94bfb86921bfc299825511f20eac1ca87e507ba0f6c1608ba303e62ff4ac58bfe97ef14cc47c962909c217742f283ad07560e543a883db2c1e24b4493910717462fec25f94af0b652e8e3b78357191d23e61a4853311f24b743a192b1174614cc1a488f925ba0c1482a818901421f7429990bd11f12f7637f913897b7321c8574ba586ae47c25d1c53311f24b743a195f1069123e6299942f06921dbc3a884e1174a2f742ee960f125a249c62492b317b623e43f28ba302ee0e3c1c686c505e61d0c3f085e5190d2e8e3c584e10b42441c45c83490ede1d4496894b10bca1acc95b92e11016082c61d8bf7067615a47c148f997f623e45d14bdba56624b445c88bd06921dbc29987512b8e42b417985e5122a321c6538bdb18652f765ee8c492c222e941a487512c1e24bc4968865117249a461d835717662e145ff8bfd187223da934c5ff256d3126a81834897bb14cc1a485ff21592e9629983490ede1d44270928b05fa426c1c686bf02ee58445d28763296a2f740f695d524b20d4c9348c49123949a63a884e10f2630ec33e878328b931263fe9145255e2e8a61dd4dd253e30ea5eec7bd0f0a044c9af4ba5869214cc84d86c52806584417e838d25161d442709629256e1f8439b94b503da575492c8353174a1b44b1c929e974b14cca17928b04160d2484d86c5280658445648ba517ba31241d49301187249a2b14c5ff069158463f28348ac0f1acc88394b0ac0708cc84b4c39925a30e4b158b5cabab041497988e902660fa4ab4c07305e152d617e8335020a2dd2a57c6b32ba9443e1f1909291f30e948218c9d2c510d261a484bf0b5a1dbc299875109c2443c47c85dd1596300491e83ab174e50bc1d493011f9e3274496891506720d147d98f7106c6080a887c3490ede14cc3a894af11f2443c0bb90552c1e24b44938871204e52d45d98a592ac30d5c17a83a7260d443e3a884e10b5a17643b79145127252d45d98a5906ae0e9c09095692ac123e61a4878b0fe213842998255097e1ef43a886dd05c21bd488782c108ae23e48f08393072a05dc2dc88d312621f0a47cc6dd11f156d61ab9518a95f0d243b785330ea24a2c1d582fd071a05dca57559b88460fe2a57d14515f224e4a5a5489860a060c1c652a382424c248fc512782de06f2608c76f124e409ca5a8af8869314cc3a884e10692311c2ee8ac3182256d45fd4c11a51648f41d58bd317460ef489343498f161fc4299963b069230441d6959b2c063002608c78b0fe214cc880878b0fe258ec1a48c0109c214ccb01942f0dba1ef412a910f244e52bc231873d29110d265b1853325160eac270876305fa0e340c18b750f5a43f484d86c50ede1d443c585e325461e2457c8647077a52d425d8c111d323de41a48938a5471b7434592a2ac071dbc3a88af9296a24e43fe960e98031d445658c012b6b0d5c17a928902420e9c984d3091259566e36e87bd04aa44aa841c7bd221d23e639e8743210623e2a5ac3bd2bb9305e16c8c16a8bb1944a868678a573135495c534585b252d2820c3b905f217342e985e502ee41043e8534384822502959c4bf097a30ca951d5b50ced29360138186949719fc3b788ed1172562c19f8792947b13542fd9637208914ce51e8b1f2546293452582f90ea22d4c5af84bf0da21efc49692950a662d72951c7e51499321e4968927122a441c9594bdb8ede15a4a6e83410a69293652587510ede0ee46238a4d097e0be44968927122a441c35996072961292e5258bdb190d482eacd902c987324b445c892f11de30e461d958b067e4a7a643cb49097a321c49688bd117258aca6e8b5d06824adc2f292a2990f1d4490d8a6694971e2c2708bdb0b420ee461e87f107720edc5ef82e10ea2292c526d21b1595292e3818569097a0ee45268a4b076e0be43b78751125e) (q (ReplayFast.packedGroup 6 0x25c05e4bf786764b62566c6f504960b6c8f8829a951303f4a4a4a8788b61ae2540c4c90fe921261078848946f1d5490d4a3388761002505c19f2a81244e12c94a891a317a4a0a414180ca0502397c5f725a11a9e36e8a808cf30ec460b44c18f764ae222cc7712c150c2e3a9830a87331d5c22c4225809e089202cc21500b105e61b18178852f0b6414b435b897e321c3e086a70d522454468902882fb1e0cae2417984620cb208dc179073212f40be811b161105e61cc872f0ea20d5c1cd959482370e6425d811b09c21f9c3f281790bc60c762ff925482f30d242b8878b02fa13842d08399097a12fc25d811b0ea21dbc2ee8abb146e28cc61b921b074205e44968fe9186a22e43b1878320ee45ac18e867d29c219e20bcc751243624b445c892f119623bc1d083990982130c3b786d12b0219fc372958b2b760d6c1ac8f9d03f205e246cc1c904150e6608d817d0ea213843b7878b05f223641cc83490b4215c499b89130ea22454496921b0f7e1b443f28a9291b31dbc17c817d09c21e2c1cc83490b4215c446c89138bc632ba46cc751122a24b43df86cf11b10e663f3811a85f7037cac441f58dee1e0c3d68674823705f41bd839903ea1c0c3a8837b0ede0be44899337150e24b4493889b1172245494a905f05f6560c27584e70f2a1e4435a863f07f610ec1ac867d0d0a23cc36e86510ec62a5c50583a102360de40bcc1790fe52a1e8e1921b1565244e0fa85710fde0d220fac1f5053d23663b185710ea2244c9d341f582fa0dec0fa8399897a2d420fac75106f61dbc17c93e5125a249c44d88b9122a417cac181f50ad2537481d84e706b60d6421d88d90d6a181431686290c6232ac1cc8c7891b31ad4ac18605195e18cc31b8cad18f60e66070839912ce45c21ccc3a1241507d60be837b16a105f646c87e502fa23642fe87850ea213841b7924f150e0e8490d892d124e21c482f8399231e2bb43f381f4950f05f451e95cf069223640be85fd0f0a493c270876f15121b44478892d124e22e482f916b0cfe301c5fb8a8695131d44ae783490ae24cdc46c817d0bfa1e1492784e105f2301c5668a89152605dc1db88eb1886220c53d88ef2ab557561db8afcab9f1f9c46c547f8fce0d2246cc8d90fde58ec0be535b8d16195246cc17d147a4d6ca3f86d302fa23641d095ef06f62da4addc75105f2486c60988bea49301dc924547f86f62cda9adc37b16d923661bd8a6e82fb23640be875126b651fcad0c3c52a055576471860ea96344cc8c7547f8742486c493905f231e2bda9adca6511b305f43f287510ede0be4add876f0ea212fc46c83490ae205f428f84e10f160be42ee93372b4218f46578a69241216ac0a5816d02ce319c9ad8c6c91b31f9c0bec37b02fa2d6a0bfc6e50e0d05f628f875106f61dbc17c95bb02fa1b743f783492aba1d8ca3f863d2b9d05f617c876f0ea256ec1bd84bf12c6259c3c58ad10da21efc4968927190e245488382fb0d6618fca58817f02fa1fd446c87f10c0a17c2aaec5710ea21dbc54b83570f2a2474aae95cfabc62b3a5dcc3b7177156ee0bd84bf243624b449396071229568648a880b125a22dc3df92af09ce1b441fd8b112ac34934573547f8ae212fc3a8947f274d4cde3b7835707364cdc3ca518f85f2463a9f2c7bf23861b4461053a79016247445b95bb22d54d6e07e935aa27f09141b944ed8f0e13b289cc24d040544ae3b09448a0831bcc2484ac7893e1b4c3854aad8dce1c1a554c24b0dc22a963dd912a86f72b1c1bd93a70742295a540c6f12b9d0dee9d3839b07421d3c9f283b90ede0be4ad0837b155a2aa455286a50dae2a043e74aa995522a3a556caaf15531b5c552c45f150612ec95e87bf0bca249c2ea902720be57521bdc37b2ac218142ef437ba74e0e843a783b90ede0be455286d72272470c95e8a83124e179425d902720be1f3c358837b02ee173c5324aa5a74e0e843a783b90ede0be45548aad154a2a0c25e9049154d2ab655495f32b424e9c1d093e50ede133c55782e903de278c9c49040955357ccad093a7074255849f28aaf155217a489f8a81927a23bc94c8c170cfa1a2c540915f155957ce9d3839b07422a3a48dc8e10c1d15ce48e891b0ffa409c2b955d58f9e05dcb1955c382e60fa2964c6f32591410611d9040ab5717a495e55a18e9e55961dc95cca8ef054ca3b5239a53248e44f1556187725584ab1c74f2b995586ab093a7074229aaab0c7ef274e0e845335139a57a470c54185b1124e409c82f9138aaaf117c2fa85d4958f0e7c9d34881958e22029d4c75327512eee0f78bbb24994bae975903caa9f090436a86b8893b12742508336a9eb3cc40d18d58a95f4f641e4545d889a146aa25c46109250a5e1258296a8071c0496a53ef81be10dc8ec46af84961bd416d82c08b771abc2dd53e5872a4e9e3b7874f07e54b862f4917e9093070442481daa5a313342c093f2a56705eca8a529f82f6558a276c4290ac50e663a882f907310fce17c83b920fe1f041f984eca4e7350478a81951db1496612582c2a3e34f14161442180ea01cc1b642878f0e10842ac427984f20a1c3665139a8960dea7cec7090e0e3e743c851378de219da88fd5ed15f543d649a8afa85f7190417d880a994f1e4438385652b55329629994dd06a6045c8494c8f849e4fba625c76324b1) (ReplayFast.packedGroup 6 0x17ac5af44ef8eee2c8c5a68b6d150631843b18a6b03064194277839507522dd40f78ae689df2db459986d7168229ac25e875502ee1f044968931113620f4277811714d62d043aa8b330dae1f044939027125e217c0c187731d2e2b9c1d582fd0ec62dd40e8903d04761ac45d7838a9d2f0bf41d792ce89df13bc0d483fb015e5582630d065168229ac25e87550ee6060c09b8b1102422ccc36b91f9125a226c275852b21fa3182541cb6d0bca2a0c3b183ab05fa57d41c895250d8a1b2ca2b4a83969a179474b92ab0eea26c44d68b41162251cc25e82f5076a2a0a630cc6107313a863a194aa9abb133c74b85d7282a16040c189290d7a35749304e978bae539a749d1d12301366e16c82989abb16043dd944724165a742ad43518ee207ec87883bd127a24ec477887306a211623bbcb2307862c8ca81877698234a24ac68b108eef5a8c3f385e5256e1bf4958845f22aa1d043b385d516d62d345b28a6b0ada18f43bb8c11069614c42978d9b1aba510c8f795d90d9e4a2c1cc8b109abb3a4c958874108be17545358743114e3a5c93e8d5c9d2f111425c4d9b96d62d342b6845f0bca01dc03a82c71d2e03ac07b93cf23ca420457e8d9b054e3d6a74bc45f0bca510c24680e721023c0c3058f7e9823179437e915516d65a8c3f392b10e82117c2ea8b4d0ada29ac87e8e97058e42f45738c1128863a84073860b1ccd30464538c1116653a5e2f286fd22aa2dacb5187e725621d0422f85d5169a15b453590fd0e863a4c74b88a719de49f659992dd228702bc5734e978dfa1794a218ea123de182c85683df1ccd3a4e958874108be17543a186fd22aa4adc2d0938525ba510c24691ef088e4a2c2d4842b00f200acb3947778bca1bf48aa8b6b2d461f9c8a192b10e82117c2ea8b4d0ada43f43bb8e970b4213fc1638e9326c24e145998ceb08ce3a523bbc5e50dfa45545b596a325622d342b692b716ca1d9c3a1852f25ba2b9c3a792af125a22e493e8776ad471f9c5af56a18e824ac2b4fc0b9017e1b7ca5f569d88f611cc366569b8636505a40ac04f10295a663b7877b169d5a5e21083e8ad2b0ef457f569396b217a45b755ef85fa57bab48cfcf1ab2069471f568f843a51b2b46c45f0baa1d04927568b8222062243ac8750cc542a637790a8ad131b641d487c0a0cf0ee4833503f874240fab43c3dd21595a160cf8d4aad071bf424b5681924e441ca8a55b18ec61eec23295b0acff1eec3a555b38ec61eec26a85fd0f0a56cab3ec7710fa9599e26d84dd099e1af4b335223897e488a238c9270f8911ae23886a908d5593e36b9590a6a7593c49350a9a15259f43949352acfb1f3c39190a8acf70e7c93c567987724e0ab3bc6d10f814f9e3ba93e6aceb0e7c36c8241110a24c40bd87c10e520de2b39c4090ec207c4a318f950d7a1b74351844907f159c642f892f0f8959be9d688871266410ab32c6d12761220617b92df07361d5c440513b849644eaa15c23706d94c069da838d071e1cf43a183050d7e1b1412d946328560fc4016529b860609641c94d439a86065478b523380064a6c8d743178eae0e8c9808121125a21c418b4d11a466410a2ddd027220e13142f685bb1a21485e26285ed242d0c563ac8121062947e636b91f8a2771bfc89d55738f7655ca626d6650f813106b248c4d0ace3102b36c763007a00ec19954198ec60bf4afa9418acd7046c58d56698ec60cbc1948334accf11945425665a2660de2b29c76d0f2a1e4419e9652acc70f34a8156618786540ab2fc045041d59761d087c6acb71ccc2da541f870e507a863c76d218d454e36f9152acb3071412e565787560f22b2ac11b1839594e29b867d081e05f2b28ca3d15e9593e81390f0ac9b43c45794c0b86f6302ab25d64b0c26037c06c8272ac97038c06e8272a43f441c90f56498ae20d228fec45b23f945f60ae80e122f9591e9458afaac8b108c2465643820a061ab20c7ef14d52a6e1d4839f153543d687a8af4ac7f05ec2f490d0957f1dcc55f53198ace4c621f9c39f07e558f67cc8db3054a3dc25e0c3b91781562635b9588a51b03bc9b0435186a2103c946563b894211c406d870aa43b1dcc90e563995d2491c59255ffabfe23c2a8ec1552a3958ce212942aac5b17fcb08562b8eea0fcab14c3bd2b99584e0bb961188be1752b07c6d111e1501e37c9406aa43548485591f68e5b1bbc12283bb07421cb451b560d808e011422c560b8da243aab03c033006e13c2af9c3c324561b143f055ef87560e32ae7d1ed23ed571660b85d4ab771bd41708720ab2b1dac368867f28154ff6368958b27fa1efaac4c26308dd48b63aa85710ed248b2ac3c6fd0919472e04c91caab07111c215555b820a02640c355418f021edaa7ec2e92c1953868ec821d043e1e4a8dec6d70e561c8c8de917ea5df431497787d111a61cac97054a988a653f2a4ac5eb0ee6240a95ec7572579505626785d70b99485e3b99216a7cb17b48df5225a44a49da9d3c7610ca54cde2f49234a66313342c2855ca5a34cc468851558efa1f82107c20f22a94ae63a581130b86063a90dc14702861e049e346db88b61b6c057846d086e4bea905c5d729ce18ec8f8c169211544a605e945f04b60e42814c02100e604c27cec4250f1132be12a9128995b1b9432f4c4383a23e5261bd5870e0d30d635b846c982f))) (q (ReplayFast.packedGroup 6 0x48564e286d9255226d2608c9c50db226d43a79215138a1b644da874f0f7e0d6c4da89c50ed2280c49696d90c7a00f401f867d0cfe195432b86dd0ec628b450383a518215b6649688b9125e23bc1ad89b521d21d3c3b48793067e24424e2c9b514060d6c4e289cb2afe0dec50749c5936a5b64945957f138a2534b7ad289125a5bc64388c38adb300e401e96f12db2271ab78c35b06f626d2b6cc24b05b25a1e3708298ab2b1b9c3689412aadb02bc0908cda9c8300ec01c803f19b655b47204a038ec2280a968c2c5214e0afa509c255002a004c0c4839094075bd4aca96ef2de226d4968874f2db25a1c821930314060e7c9458a12ad0f5bd4aca96ef06b626d43b4803b007e24b445c87910f2615941a985190e9259b4b4356d986b61d3cb7996ef0ed21f24036806b007600fc0378071238624b445c87910aca146425d96d9247d5bd601e803f2dd15bce01d803f099a160428c56f1ade21fbcaca56f1a5a256541ad803d007e01bc0388f950ec2196435186e113ae1b9cb7789cf23fa1cbc4e656ef807600fc26785d70a3547562f691d4adbb1b9c8fe52d1944e56541ad803d007e01bc0388f950ec2458c33e86a3144a1d3c37392d10bae2884955872f143d4b463b4803b007e1454b6e851b0aca287c267879125a22882ad2c35705ea0c42902c06d002a4812acac35b0f92458c3f84a358ed200ec01f874f24ee24b449388b9220e1e4486385650a3212ec26784cd25c228d29fdc49f27f548162149204a2c700f401f8761137b1b7432c435b86b626f43f189b50fce458c266898d0eda26742b684cf132a179c25d87e5135a1d3caca90af134a24b464388bd1172594a8b1c03b007e458c3f187e700da01c4ad256ed8ada1db43ca56eb8e6e1462b74c67d1f2956d67048d1903323ae2ad2d5a10b5155fe1d69550a3bf1b5c8ef54b78e6e1d0428d435b86b61f8c4de547f9c16569475d540d8eb6492a4c4c06d00d601bc03894e486b70d6c4c48a1a9bd3334470081951bd138ae0ad8e2a93f71e149a64989936a1f941ad898913f6046c50b49fb931251fc1ad898913f624b4b0749fb931215c43a888b9281a19f43b78795007a00fc08d83572afe27eaa06c76f22d50d6e1ad89bca33719cc10350218e9e50321add19b25160f1c12a96e9071e0e4c1ca82f30fce0f7c2ff85dd00de01b41b6803906b628bc4ff95b512b50d6e3aa803b007e01bc036836d00e21f9c2d594b70bca4b6c49391072d0e0d6c810876f144d5a1e5018357148d466e37f83c704aa01b4035806f00e24adcb43919aadd3005400985ff03115b9e2ff930cadcb18a42d54a1b9462295408d8a1aadc7287c2f68a20adc327344ee85eb13a1573e33e8656a077573c81d555185b25542b6fc6371de95b7601d803f0b021452b6dc04d00921b2c36182c8adb353944ca85ed131914162828a32adaf1c1421f91d8a8d701d403c946b016d5b5685392d504055b4e992876329b1528627b85090e9509b60b8826c8cd319a4486427f80ae0154428886d04fe5282b68c0df03715b3e2189120856703a41595505832a5412b66c0fb02895b2e11b9124ad9314b419b531f846e425a544c083263d215e0a68a88903f215c40f4c2588663092b63c50d25e55b163f781bcad8718d407a96c182e206f2b5fc6190bbd5af638f9396ad7703b40de56b9854e4c7ab5bc16d08a216a2b5ac5030bb95ace2bb96490af902c604280db01610ace15991eead63064c89156af8092013416456ad8e12432cb3b56ab879a0b12aafd55f14dd5aa60c9934aad4f08ac10356a5907e06c2b51d69d17d60e8454b569d874e0e6c5515683ace629fa5dccbb917d52e3eb398a7f07422e3ab39c39f07522a8ab1bd4db016d45d68ba83a5073e2faaac7c22b04095586186830f1ea130ae6158b60a59b1d8cafa92ccaabb19fc5b454eb959e2b4c33f8ad0a95703640aa819f036130ae1a48c2aa2a311448a8545786922d827a4c6bb1e9125461d283a912a1509e370868d1f11001e2278006a76f59243ca534ba6121f02955c4c5269549f636b874f0cfe4fec8e1520b8316061c2678023284d47463a79594a2ff1e1426a8646a2ab117cb415143aaba437c3fe917f0e4e470a840c6f70f06566282bc44708a212322cec6f308be1eec390859d09213d6e348959e9abb0e9cb3b4b75807a53aa3bbc6e103ca4eda323c04b009e158a277c4ef0eee2c8c5ba8b6d0bca26c44d68a6b1666191c3b18d5d16222d048fc892d10e230e4781c7ed16d5191e78189ad1362135432390d92cfd3c0e3ba8a6b16661b5c4d689b10e861e1c3c08b6516d618f43a791c321d624b449383b5204e3d6c96e8d5d16222e1c5a08c1185ea0d5c27146479362060c4d68185166629ac26a95730c8e0bcc1c2838106063a846ae8b1128ea103c21392ab16820e9c8fc8b65024238c4497892d11de21c422c833f260d2dd626a85e5208a2dd4b1b8b6496eb2db43b889b1208a06144d6818314d605dc26a85e516ea31845b5874f18223c0c5888f5b12721ff47bfd1c316653d6e8788c489e072dac3a78b5f074e4a2417a8357125a24c443888b9107a0c449d4879503a219f43048b330ca61b848a181a6982318f439b876318222c4449683a706ae563c3b08b4098c313543dd8781175f1d6c3a54b758606415c75044ef8eee2db42778a83969a) (q (ReplayFast.packedGroup 6 0x1b4437389591442287cb7188cd0ee6446c0bd83a7141a09844fe4015802600bc00a874d215d005601780130da21b9cb77801523fa42bc3a78a47120e25744e783a90f890056b79803b007e470c3e2874f0eae0e545218a01002a57d2017c927204e1d84b7996ef21e2004c373800b13d647f44f64019a1e227aa009c0130032281c3ab83e12386249c813802e80c31dcc132402f801643c44fa40198016004c4fa86ef016a28b41f0876300325bccb778a3f23fa291200cc01300322dac3b180b5145a0f8401e803f14925ba451a40198ec60c24005801313ea1bbc4a180b5145a0f8436b803b007200bc00b803d007e01bca4f8203147e43c48fe8939127e29143fe87ff099e5bbc28c8a4912c215942f586110f8a46240d081a3035e06b41d4849b1992083c66540158e92205a009c3e10dae02d4005803f07da004c1ff918722c60c4c51789e913960e943b486ef077a12da009c061002a004c00c916317f90fb61f6803f24990fb601c803d07da0e5447e43ed816a0ffc1f986ef07da0f8436b917287ff1d5c18943f387da0f8400589df0eae1b7c36b8039007a23ec174919713c20a6417b823b0f8d0fb600583ed077625c21f6c00b007200f41de88fb13c10f8605a8a2522c628721adc6f11eb50c5e12290a88627458c4ff42658bd61f320e0c6dd038102d600580b513ea43c449c87fd23ee2892131c03b007a0e548ce9158816b002c3ba80b50fd627dc1bd89e1001627dc3aa806d007200f401f806f11f6270c130836d13be410c1d28357125a0c4c9424261807600f43b183ab20a5070601e803f26b502d63f581c121e224e43fe91f713fa1d5495780b4838343c449c887f077a4b7c3f589390ffa410c01c803d0382286447d89da838324e43fe91f7127621c461c8958816b1d8c01d8039007a02d41bd81c120a6271c47e8a1683830ec41d589c6816b00e401e8b6b13b60ec447e4087920642ec857400b80164a2c132875506b60f848578927204e59e44be400b84ca002c4a3812112e9002e132875506b6002c1f98087120e138a043c00b04ca1d541ad9565010d022649390272cf1021e04484e28017138c1308087001602263f589d680170984131800a810f4634aa883ad142e098c506400b87da1b441ad831704ca1d5427084e30f160a8401d8039215e24bc496892711de232c44d800b19b61fb42f1400f8eb6195a005d0270dce215c384870b087e086c06e800b016a204c4268895114207642828687001e0704278912d289e1162005c21b0016021c04481d907fe53344294857842e036c169886b10d221348ae81d9001602d2131c70309c61fb413143ed89c61d6c42b426189c61fac4d6831709c61c0c3f6826304c201b4035803b007201bc03883df07ce27344a8961b19a1098e13284e100d601c42f184b91c81098618b835b0dce1b64132875509c61e2c036806b007600e4017803f00de01c413089cd12a259dc7198cd11c023194497826704c6036447788cb1c3e269435c83e30876086c1f68e270802056c5014261862e00ec01c83dd138a09841318ccc938b0d6c1328755072a59dc497831707ba27141ed83cd0dce1b6401d80390d7228446698ccf00da00ec01c80150682050c6614a1186b609943aa83952cee24bc46588ef07ba0f6c36c84e30f1600ec017803f04ce388c70e8dfd134a0fb410c815b01b210ec5198a039132215443688032c1a1a1a4e2c03b0072314c1338c62862f251c01d8015002600f418b89c5030e37824e2c03b007a00e4664819d032a384c1ef8df8862f00ec01e83c11c2a4a2c1b7826500da00540a18dcd138a25d41a08316939b138c01d803d23390fce3ba83f2934b1b9c3844907807a00fca06426589c6280c3ae826510ae0d6c37384e30eba00fc01d949f0f9200f47ca86590d1a1b844e689c923fa273c26796ef134a5b844e8893f093e1ffc8c4485789c600f401f91870cb21b844eb426584ca0f8601f84e3230e26b2132c6d900da005401f84e30076280ca4f81450eba0d6c00c803d00e21b9c1f0839507520e7c7ca868d0cfa10ac1328709120e409c4d288172dde1d24509895484cb00ec01c803d007e0b3c168826504d2348c6728cc91a4a10bc021885687c30d6c37386d909c61d74036806b007a00fc037807126863e5434686590cfa0f8435d86bf12121c1c38482cb05820f04506849f0fda2852484c9090ffa1f12501c4e306b601b4035803d007e01bc03891870eb6538c51686570cb20f8436886e70cfa1aec35f86e11396280c4ff9043074a1d5c4978bb311960ed48984a0386b64a2c5078a9b268526961ad89a5133a26324d2c35b225a26924cec5eb133927164be957f12d526d682183a506ae0bd4ae944e3942248544939027125a22e44398c1106b626d43a78a03007a00fc90286570caa1cdc39d86bb0dba28a44ba9215125a22e41ad89b50e9e1da427183570f29138e4e283a500de01b4508836d242a24b41ad89b50e9e1da401f831390e20d5c17a84e3062613946464a298ed228ac4ff8a2d0cea0d5c17a962503e61e542f2834f0aca04ec295855d1451481690a892d117226d43a7835b0ed219f43c9835712ea284690a892d11720d6c4da874f0ed2280c01e803f00de01c43b1928b273e195c36e867d0d461e4c3c883530aca59b43a1874906f6283c2b492051421) (ReplayFast.packedGroup 6 0x2656023899491fb05c447e4a0d82da5b4a504c0471849281e17e92cc940b1d247504a03806a597a500c6ab2b1127fe1a48c0a93fb17a497749fb8dbe2b324e7c6c9139d1d7e04f875e93f31ef465749f782c606f24fac7571ab927ce3a892a093df1d3c9fe49ed8eaa45124f5c5eb245d048e0a6812293d310bca9c431785fa0c5a4f2c22b2a7501c6230807093c317f44fd44d789ae566a4efc5ff22a927761e2913a93870f144e1432f8ec60cba19ac76306692576266895c93b717f48bf49d785d20eb49f549d38daa4f0202cc43500b1274642c9088939f1afc8f943318ec60cc24e6c787280d272e3b194b48eb31d6498349c98eae37ea4e3c75327c1211e3b18846938b1d8c9f449c384962f724e0c00b08aa08d48ad49ad843a5272091c0fd024526761428bf2932b0384b6744e988ce13a24c6c3a9074a2a5a4c4c3a1237525f63fe887f05ee4f4c355837292eb4d4c8e149718eb24c6a4b5c049009e123c4e0896b0c06013c024845f09221bcc3718c85134226444b989b1292a24f449c88cb0ffa261c24f86d30e161c1c166867d12da4a64962897892d72704024804f091e17948248987133246f4862912d0f9a26a437187872b31259626685850a09258635d86bd0921257e1bd898092bb013c02585850f02157a4adc15d02b61e52446c04f009613544464959ac1e42eca4a475f801609643af495582164fe48f7495184fa0a3c245c48b090a1b32199c763066525360c99380928f150c93849438066037cb584921924259245b08567169d248659e8b390ada2d0a485c1650286051c2aa93c6816309a40ce80b081230244a944909801641aa483c00b295123f688185a891f705b4a5096d2919f0fac2178402919b119c9bd4885806203744024883886e00dc070815b1005215e01880d10ff5214e04985c10311205e266878123091f1e3de82fd282d19d603b80750d4519563a78757119d191e3cd87a7022514163ae851689e31144b5e44e981b25412271c0330062331a25bc8b910e61dbc1ab93a9069a19f45d1449b813224821ffc2a7054a3de21f9cdab1b3a0a8c6db43ed89a641e21f0c2d925aa0afc404889685a31b5411e82cd04e102b605682d104dd06460128190862f1d8c1d7832e8627054c0a88fc2853b002c3a187490c8e566c016426396c60ee458f42618ec60c0419a408982a604fa038c2570196028a037c4f10e4e13a2036c885110e234c49991130b7101ae12a82c0807f0f4c96e403d8df65404a1b94e28073002c02591788033035c062401783324e02009c6bb0d8a0a72005c01900261d8c005806b0072005c01e803f00de01b44f0939f0cae493436e8203141a271c1788a17059a01c450c868d12aa2c8405781fb1a5501c600c800b00da278401f8013249a271c01e939f0dba285c16686e90ec6195c33e874f219901b6009803f249a098403689c900e2276c04483a1129902268c79133205d01c600982f9007a00fc3b186570cfa006400582630d1a274a036c07104c20e7c03686e9059a24240098763011101b61cf8261076e463c443893300da1f02130c00b12e101c6009803d007e1b3c9cf406d807a00fc00987630cae19f49cf86dd0e521d3c89f8b6b11061a34477915f14a10066130801380262624005897100da0c4c03882cb059a25ac01c803d00310c4e0368975001625c4368897d076e4ec2036c06d135901c603689ad0fc61b44038897500160c4c4b886d1076a1d5c9d886e90016005c03783c304060d5c3b7953312162c8433e955886270ed400589f727620f0c50c4071807a00fc18987370efa01c4036806f0f061a8c32b4313a5621794af895030fc625d43ab806d135a26344ca969905ea13145ed4265898a16e20e0d1ed275101b63f5826500da0e5400981c1075a458c3f28a5513ba25945fa8a310db20bd41ab92a28383004c8b187e5143501b63f5801300da1f9452a406d807200f447e801304ca1f944ee8013074a002c4fc806d002e01bc101836d06ae3d8c0fd81c114a5099600987e51411063e0cf819319ed022601e803f2b7e195c3679450805f1d8c82940158b8a063a009c015077a022413082650eae57340094015802a004c373800b13d21d548fa808904c20c4c005802f0fda27ba189c00b13be004c4f2801513d247dc49688b90eaa005c01e803f00de27dc101835714964ea4a6e89f30cfa27ac3c386750d761952044c0150026002c18989e513d2278404491f6862700540098313141e1d54b14431380261b441dd803b074200544ad820f0025099600a801313fe083e3aa95cc816b0484299403b87760c5a017c0130dce005401786d1007a00fc49e893911961ff4b078a1d093e470c383874d2b9d00be30280150026002ca4a90f113ca27ac3ba89172bee27b200cc3ad0529005600580150032249c81390f113c9006600a80130da21b9c8578757003224f4465800b007a00fc4f289fd1f2a493433e96171391006601f803b002a004c857874f144e527c05a9495143d005600a80130e061f243f8802f00261b9c1079495001600ec01f949f0031083e24f86d1007a00fc49e88cb2dd21c1a017c01500261b4401d803f005e2d84a4f895f016a24e43fe91f90f8a28141d4924d13a102d600a8a3b0ee6004c4ce8902805f005400589ef00261d3cb1440158ec25bbcb7980150026)))) (q (q (ReplayFast.packedGroup 6 0x110c03f540fa3ea0f6419a41b182aa06c2a06d0190c1a40726c1c0411b05501e06a80db19654ff61fb851a944f010c51353f986ce1fc29f8d18122ca5a926edc14f02ba376a9f4c0eb260d4f9e9f3834106860f5c7bb53e79cea0cfc1eb8e94a7c31104a454d6f85460a9c6b753dd8aa605229e0c6e1273b1d6c3284ac58bd6179c56253938b5216ac28f84e12627243498980b2a6fb059c2d4516787920fa27c6c4e12a19101621b84049f171ee43dd86029d73147c75c4f69863e23ea75cd37d104227a268ccd19033a3ae27b0c76306421d2a768c2851da13d2e7a58f8b042e3d3a7a5c219043a3d2a7abcf611eae087c1088f689eaf3d847ab82151f193d861098221043a3d82852c1c32149030e0d891670185255e9c988ce929f253c1cf8956a6df0884ad344178a5a4dbc9ce8416a76f0ac41138202a7630c14502539f877a2bc29cbd45716794e3e53680af15d148be9178b10a71741142ed487d99f6068c43e53858f0e157a8b9c35703f645ca6f4c0af25f536de1e0922713f250bc6db4da7a79657b2663c19b033a331a67dccfb1bd132f66cb8da704ce32f255dc5e915754dee1fd846aa6b703c4b4f533183f627ba98dc6d120414c3e2048656a60f112c25c52f787624d12978d0e125e20ee453752f1a1c24bdc97893018fca29aa97bc3b714b14bc61da87430dfe1f843f18a6d0ede4bc4a818a62a5e329b43a785e50e860bcc85795f114ca131464350e185fa2972483c75721c105be0b780f5120d4bbe12586e10d994bb682f902705f20ee49f352eb8ec657e2971c241073e250294bd29721e14b7e082930e8017012400552cd88964e5a964c43129d94b160e281f0a5771cf43a48512a5530884019815727154a8e0ac815d02be37fa950c6c10d8e1242942c4fb0bb9496e04c809f058948ee0b885a2a45f0d5c5b5521580f255a2905c02700420972902c567292a17ac82e4cfd9bd63acc0cf8cfc9c7f3cc471f81931dd9465e011919696fb2df456c51f58396081a8f9c17b16454756aaf8b2695872af42f68ac2a393009c09851bb8332065470151b381d201fa8d8c7e30c052e465338b91163d456e8c2915b16c546766b38ef70332392a8cbc021060d4636026822b00fd26b60ad89aca31306940d18e0c896303ac8f783c1031512ae25884ab00fd456eb048b52a28b45146898f23034a380a8a2d15b0342451271dcd531c76067c7954b8b87722e2a1cbc397073a0ee454b51878f024cc28c2d18516b6179c5a851858bd617a45a3517f8d7e1aecb57517d877a2bb25bec3b916f9348e01b80350062348a5dfcbbf18360edc5ef4bbf87720ef45df517987722c028b9c77506992df61db8b7ca097127c82551638eae0e6cb15515bad0a38c28acc46308ca00b2846c45b0da6127c84685b6a2ab008c03a8202995f118c65748edacd21d8c03c822f29b2424a291c76d11da22e496c865f0a461e428a8c42507f1453e37695de8ea31d449db51459c06068c669513d86ae1dbc3ca513b834a343a203c4070b32146289cc3c12689438e8718202a267226c97b40118022100a898c07b24b5444e11882370665443e0d5861282ff1b4c24f817ea1e71b5c9ee91c6a1db487c49350e5a8ba145a86ec5850b022d825f0c6eb0dce2f8209ad4fb0ba6042409a4bb997720ee41de8baaa1b7092c89c50d9865e0bfc10150bba4c21032495c153086614b4b59457d82a615f44958088a1530e449da83051849423630981952b2125f61cd897c893b057c10e849c894f03843ca879112b6129a844c3ab140d24fe2f4893f0fa21f4c46992f0a0fb1b847c450798066055406f87faa0d7087cb6b505382da141ca85504f820214ac09f502f84aa0f04162493f927e24c42f492eca04b1ccc1ba50238dd659f27adc17b13113a8622d940f2385390682794f09c6752fc05b4e2388a612e270ec66d07b1384e36b83a92ce240f26fdc0af115a217c975846a9bf30b34a834de1881204b40164dcd8262009c0f84d33817a02fc01092e29a571b4487294948cbb357c699865d1ad1349e36b8d2a8d331a6494c4d258126061a672c031006a3494693852d19c936de1828a329b5703bc1784d9d8eae47526aec7812ae134ae018803725f50ebe370824f075e54d40f78bbc8017002c8a84d1180164c02661c00b2b6532be00595b0902b002c40a4c8d801651ca631c00b2415314e005941e984b002c9644c1180165722605c00b2a492ff600595e497eb002cabc4bdd80165102213c00b084d2f6e00590dc9783002c9f844b5801612d239ac00b0e691876005861c903b002c40e47a180161e820c6c00b0319089600582249253002c494487b801621ea5dbc00b28212e8e005923a959b002c5db4a5580164362529c00b271d294600592ba9493002c8d84a4780164722522c00b23650b8e00582e29487002c8ad4a3f8016408a49bc00b126d28ee005914e924b002c4924a3580164092519c00b21d928c600590da945f002c879491980162462516c00b21190a4600582909457002c83e402d801600b203fc00b00fd28a63de87bb0315289e0a996c8944b084410e8f6494430a6c128824f030d287e1de8bc0943b1ee4abb4a1b858e4e1250cc7410e8a1cec8504a178016114489e4a1583d652ea509c3a71a21284621e917c941f0f7488742fb8da60bea4e9c6e913a5) (q (ReplayFast.packedGroup 6 0x387a686cf091a1a06946fe431d899e0c7260bd30b0dfa305c24945d988be176286bd41d21ad3efe7518fbf06863e02ab4c19f034234da98dc3db066537766ee931b1aa20654773531b832e4c6a726c3d923ea0cca6b4ce4d033e35a2a5bc50726ee3e52712ce251e21347ea5b8d1e9a13010c74f4cdf99be34246fb418faad2063c0ca8ccc9a13067c68455b39dd238f40cc8d549a03064c0cf8d00aacb55946bb4e259a7e067c7124fa5a9a61c147d255b184b600b2ac3cf3f1fc6068c6b15579834634fa7aec2a91eb955562e085dea897093448c538983363aea929c81d2125492e3f187e70b4148269c48492a3470a946e15077879a1f820f2c7e703c9360e0b6936699f7010c6c14cf3808e010c73244f380ee01cc2d341e583ca1f8c2d04279a34637cc0ca8cda83cb079431487e3058e09e49b0827903ca18a43f182c70172025c2798cf30baa177a679c1e50c52526a13cc1e50c521c0ca2587e32af209e43c192529393296452e89c914b509e60f2944b2af233cc279850120ee1bdc27f87b905b233ec13c924a99f7555424181c7243133ce3ef957903ca18a4a2592090fc656c243ec87d19f6331c6798ddeaaf30794314944b0dee13fc28087b9079a4adc370865904fa16fc2ef5569831e3792a8bccf9033e379aa5bd5171aaa067c71e539980fa4e62a4dc5ff0bbd337e0c9819519bd512e0f28629289601ec2cc95b2a897079427f85010e061f8c9a2532fa65e23ea9a2c6e11d814cbe18f957683cb1f9c0f24283846a46ca0f2c7030fc61bf414181e5278a0b1c50d944b01710a0e0f286fd0f720a0c0b687e3058e5adc2d4844720ae123c35e932f24ea0b64491532f8dfa0794141816d0fc616a482b86bd2d6e111c247920900fa0b1c3dc83b10262009c10389dd12454c6e0d18d049bbb3ca468d819d1d751186678819f1bb90a0e3f182c703ca1c0c50d828324a61cdc3a087db0f0652dc87290b3265e561c35e8461268a033254eca9107362a7254acaa107362a52929ca1b058e1bf43dc92b1249e0f5493a849312a31b8449142838e061f8c50d82c703ca1bf43dc89510e6e1d043ed8783296e439485985a9265e561c03c86bd0d9651ec1418c191245372e7a28f110e0a3cfa4a8c1e5079a4ac2347c6fd279e561a0f2c7030fc607943ef95c90dfa1ee49e282c7143602e423094bf09220a4c14595c31e9d07963f181e502da56ca0f2c7e303ca05ccad941e5928e17fc2f295c90aca079433dca0b2bbd079638187e30fb21bf43dc83dd03ca12244a89551272a1a3cabc867a83cb1d842ff83ad031657241ee85650bca1f7caef94d313861c0c3f18a1b0dfa0794a928491275e19f49ca866f07fe2bd457f931b15f10ffe1ff83f283cb1f7c37e87b90e060a3c13e84610906079422a8dca83cb05f4ab481e52936494aaefd1432ba7297c24f8a66a2872994533914314bd572631b87e311f9357e0cf8d5eab7f089c8fa4f699ed2533aad9d4ed0b52113489555b1a722570c2d4427b84f60a2c366537782da42749bb88faab4f006c0c34fef9e8a35a40d18feeab3729a433f8a6cab2f38d40c98ee2a4eb1af493a55438d765852505d5431416382aaa1d5430346068466d4a0b9416346a68fcf2d1c1e069468f5591a9a63e9438295719e7e55c47794fa59e8a3be40c98e4c829b3e940a655898f72575aab4d5692aff383c68f81991d7d372e3258dcaaaf31b8486d8298a4a71c14740427d84fa494a68bc1991a2d55de0b691da98334adc37f8c18aae3064c7225569a3463932ab2c19f198155463b093aeaa7728cc24855398e0a3fbaa99c305005939fe73f8faf06963d8aa92c6bd2b2d542e8cb874aaa0f0e6c56c550582aa448aa80c02d145e0fe2a76c7af28e553363b0952ea96b182c7f64fb78eae59da66ac033006e00c466a4dcb8ec23b040f2851b210228ba6c7cd8f1f6d360e0238d82829b05346e581511bfd468602280431cb9363e06f8d8e9f6f363c07180db1a2d33260198035006233227bbc48f088e4cba7aac09909253d3e22391a09d2b3d547a74e819d023edc74a83431eed3a06a5a8e81067e39d2a5ac34106963d927b3c34106963d9a77ec34106963bf29f8c08b27e122ae10e82111df900360708043029e00344554d7b808635eaa0bc1cb00594cbe37e849322e3123c22e842a9f93038421f91709ce7010c7394da981be36a27d3c33f1cb9254e4a98da89f4b0554997495381c6505a061c083213e030c42082cd12a53e8e7d18fa5085e3e9a7d1c43b086a3e8a7a6c21904423d3242bc85722ca4cea739c047008a39ca6bdc045008235ea7a7cf4f04363f227aac21904423d52a54c04d044e01faa08c1ed28215286a78933f19ed522e1e983c50f5a0cb29f0c22127c138ae9518e2aa6f3020c9bc414d82ae05540a68e5ea66b10dc20151b3809246ca6c9c04d00fd07a60f483630659363e6c780d901c234ea6c7cd0d01ba3c3265fca3320c132de65b8d8f01a23432659ccbf1b26037406b8cb29b27345c0688d92997f036407080d3197d4cbe0ad814f1ba536a699a932f1b5132de06c80d3196d51ce22a85a8a8bb1b443a796ac8fab1dd43ea545785fe0c0440e842707f1514606480f8a89f026492d82bf0456429aa20c6fb24b52f063dc86f710b22f02a0fc49f08d14b1e96382d2a82f03546c95411809e) (ReplayFast.packedGroup 6 0x16443c0853b126a1f8c4b583cd07be1e943d9851f192220dc925959101264f2c5248d08a4975364a419406906f324441b9416a2f3034c0d94a118c1a28425efc73d17bd450e93695329c5705547154cc7832e331a827c3b722f100560508014880f13442034df982ba413a15cc6d51bf1026e04d82b8a13303b49254f4d843a3d320f4c3b103d1376e3b0930e9abb05546ed4cc3889610324edc58b1ab913c631984f089af276c661445d88ba135a155c6e9055541e63999652a0d7034c8c04bdd804e2f7282dc7572d51366e1258d9a986f1b4c61b4e418da658ea6dfc0e320d535de3ab934a98231b9493e4bf58f0e30422b1c7bb17e908963de82248a7714ec2c8858522de24d43f183df0f4a41243c085630a7a520c6488d092bc92b166348ac518f932465328a6914de29847b48dbe8ac71614824853b08fa12043f183df079a1ecc3c085630e8a136450693c519224c3413c4c919ed2390229dcd770b1e1c0c64894590a7539067548fc706823ff2648c5910a8e1b0441581428a771614824859122de24d43d987810a3e20dc2c283df0fc61e941e6859122de1ecc28f8e41196e16143c08c9120f209e429d8d089ed3299453785e914cd35de2c7870328b235da6dfc771246935de82484990a8614fc1ef83cd0b2216148b787b30f02147c6df88371aed36fe2f28565228535de0a692a89a134b2c0c54c9194de299453385e914be29bc5308a6514d21b9c3b8905a98df011c0208dbe8d8f011c68446c18d821b1c24b48378f1605b4a419325026642645ef830901f635dc7b48c6f1922054409f821d106e0d8253eca7d06f629c28b7c7af20e930ae15382d293ff2d844ff8c2a85a70354062916f05a539066ca8e0b1cd2346c720890ca5971ef496550798b3e38946b495651abe087c02082a7086a03148b2907919b638b40ad88569cef0d0419f8e769b7b0a946974dbb9b7a10d46dd52a999f635a47128cb70b3e087cae18d5f2aca10d415380c510ae206c6a392a919b5424622a879d0b4d2f7e3a3932e974f2e9c1668bdea017180c22f94fa983f1c0497f8c8497cb405c6b3846720150ae615c9090943f287c5f283b7183d2f9650f8be49abf357c72155e5a78a09e2a8bd5171de5577e35d86bf058157260aa8124958b064c63a4ac383d6554255dcabb15962b145604abb95862b1455d55a79fda3bdc0cb8f42a713569c9c48e0b032e37ca9c4d5a703424e22ad3ce391e52064c773559b82b6053c7425579ab0e34343828fee9e73297452b8f3914dd55a664f819718e954ce3d6820b05fe0cbaa8bced70e0a3be2a76cd251415530e52f8a5b14de241c534548b870a0f225f9cbf3141551fe0aa8e2ca2b345e45774e21a2b253ea6e8cdd106823882a0bce251ad21c14af28dcaa80f31bc654834119214e5640e83b3253654ca993c04f29861094a0b50c98dce1dd4864870a9aef322447d4cc19aee33040cc8d8ca4af03ac8f7524ba8e24eca631d5a718c547362ef85e31eeb133c2ea4d699ad23d1268bcadb073a2c5a65bcf75196d3406a8b81950326333a66bccd71bde340475b4cd79a2e34040ca8cd69a2f345c703510dab1a062a86dd2c50d99415e40e8334a0430c0c0164fa5834239127cfca6d14c2046c52e4f778392080a755cad7073e2c0a0c7c18f1d553dd606f94069ebb2b349934da98332066c6a849539b52254a7aad0db0f5a0a6260bc367065d1f861098f748d1f065c0c98e3c8cf71424997455180d201942d44405843a448a144c2892a110ffe10c840484f309e4a3f43f387fe0fcc7ae8f9e813b1c0c3f187e7058e027427ac4510971027692587e70fc61bf404e816d0a0e16a4a7684f520ae1af48e644f58fce02740b6924b29da14243dc87d9296d027638184f5013a1a3c3f387e327320b1c37e944308be47bc2469057249e0f143c195830aa219ecaa6468f8fce1f8c9cc82c703164f2c1e192b70d1e081c33dd0ad04aa495a0f2c4cf2c2102760f286d12b9213d460b8703013a21f43f387e3058e19ec1e2868f0fc219f481047e187860f141da887d2ab2522c4e4467b8fce079436895c909ea305c381809d10fa1f8c95b959b204102763f387e327320b1c92586fd07b60f741e692b70fc23ddc9ca87430e820274b0883b306661bf43f087410e6e4adc2ef868f0a36306485986cb091913d6ae487e70fc607942ff8f5509ea0b1c0c085e50aca555433d44f58bfe492c7aa93cb03161f9c3f182c703ca06043ec87df0bca57249cc87b90aca1c0c1ee8381075607c4aaa8fa5272a13d43b086592af22584a26866f2bbe57e471283ff15f2127c5784fa583ca17fc9258f5527961f9c3f1939903160eac0f887d907021ee427a8f949eab3d540b981670fbe17fcae487e70fc60b1c0f285df0bfe17942b280bf2bbe55a42cf4f558fc61f9c16394ed0bfe57240f285651eaa3e92810ca6d14ce40845314fa58bca02fc43e95de9eab17fc2f287e70aca0f742ef80bf2bf23e94aef47db94ba29848a68a5683af4f2c8cf818914663d5204ed10d0dfa57a406687db004a008c04e820320ae075c246468f8dfa1ee47bb8923019a1af401290572b061a3aaf4c7b9221a57a435f8922abf3577cafacf3f2bcb39140cf8d62ab873c741a08e68aaf3044c986556984f254641a091b49a1b3e64abc8f10999b3434ab48ccd0346))) (q (ReplayFast.packedGroup 6 0x59ac5a7465d806219744d145c782be4f822b8c5c70ae2159c5e845c7979615b45e2426b84d6171c47691012c2a28d40bb945f1236282cac38c41290654f494589cb0b3a1eb430689299e0a39a41a18f1c9237171c51a88ed2bf2440413586f32c2a24a4a17891b14b2489c6db825505c2077416087430e260fa424482292335246e48d8a6e92531fac0bb83c107aa296448d8c2914fe56c41348faa84d7171c51a88ed2202517c1358a0b287224a451a8183030a50bcb2a4929946a517cac386f32c2a05dc381944507a60f543898d8f1a1a3fbc10f843f062616743068d1b1cd200c4134948c8b3b56c40d18f4084d7171c51a88ed2bf2294c2ce910104d658522ced22707820b84945873d28b60fa2135c7eb02ee296448d8a7f15822b4c4c6856d0ec656c47a092130a2e09a4135812f180a3d4c17787170e3a50442ce491babf217943f586ef14be298c5368773244923b62e38a3503061eec476892908be4bfa476c8ed0b8e28d4529848122021bcc3f5847903ba246c620958d13961c6ca3487889237171c51a848103ba1bcc2e587bb14b2246ca1186dd0d9a59f438f83f292371bcc36e944491db171c2679101146a060ca2f925d0de612b425987eb08f2246c505960d11da508a48dc5c724ba12040ee84790fd612cc25686f30bca126448d8a7683bb09541e081dc94ef2acc5608ad30ada466493b491b8e2a29643778a350bca133c0c18c0128460d4cb0685170e9a1dd43e6893b127222e43fe91c315624ab455348ed8e2a51122e3c8ed2bf2246c53b86f52c36171c36e856294ef23b4b2987eb07925a14b36491b91da57e4b2987bb0b962a6c17086f527b2517c48d8a0b2a7a04141f4894f8dba274248dd5f90b961eec9ec82e1054217243f5891b0ec65854b4182e12bf217943f5894f2cda4bc43a58a738d4e1e224a7c3b514fa1b641cf92e91541246eb0a9683129e05dcafc85e528ea2a5453a891b245a15c46028e472b6200cc0aa82691b7e29cc81d8a76953723b4b298a9b28be45d4505953d020a59c20e6d65904ba073419756718f761bccb0c871722cd45d61e494972cd92a6e47695f905d22a6c36f85cb0f761bcc5fc954d2c32041450593c509221a9ca9b4a9baca65534aa589c891db59c4b2987bb08be1bcc2e984dd11da1c542b148ed8e821d2425984ad153623b403f83652d312a6e09b93891391246e3aa917512362a5253aca9b14e95aa6b4e8a9692371da42b8891aad4b112c22283f8ace31fac25993610de61eecb388a0b24955a661e49422995f0cbc5bd8749195e174a5c5ca9b17155a169a58ebcacfb08a47bb4b7f87522dfab29d5e9099e1eec37986dd2ca559c608287152c3159b67fc8ff70c1a3cc2974c74f25d159a62129500acbf1ddcb2ad63b0059594eb0c810524c158ee3b0840924253106a3a8c31a8be282a614cc41185215b42b38c30ac37117c2e9559b8eba484a08fc6d7023d0c4eacd83131cd1585e7f48f290c123fb2b0acfe91e5218347f155f9ac2a57e4304860b202558567a08f430c0e3cfab06d1e3212e4c7cac68229226e1e22b04c60d1ac5581e126802cabf3405c306901aabd3133c80585ceabcb0414b0c51198f764462ae1c1e32cd14fc606993f0ab633594a2f8ef4aacb561ca2f8ef285cb04b4097802d05ca48da97fc70f2b8543beb2a8c2e9d7b2dbc593811b1689383636f90ee95472a8c5694df58ec6135497f4dc186f6046c6174dbd95e6046c5774d8b8c960cca6c3d30b017a3e5c04b849288c3118473449c9a92e27226b9d5651b29341e33d93249977341c7068d1d03323af265acd7319760a8c1538cb4997736f465d4d739ade06646b982a3054e361a6b9cd8b054a3b1a6b7cd6f1c360a946b94d079a0e37d40ca8cdc9a0f067c0c98d0697030c3c1338b8095472a8c55c4115822a4a6cad883929547046c5514dbb9b7610ec2178dc0ab871c5436655918db25642adfc45508a21c82ac8c241189954ce3798496a95752ac78880db1a3552ae06f80d91a7d3a5674a94371ead4fbe0b6844d0a0e16aa89fc69312693746024804f091d0bae89f837304822b52172c2e505d601fa18ac3dd06292ffe862912c97e31a349e043158fc61fac18a4a89854e2a225ccc0af08d529360118a4c862b16442c287810a7615941ed87a50f5e0f7c1e6959117321ef45068b4107560e5496d892d113621c45358bf117fe048417a806f062a0fec0e8865697e30e541d587bd06de1d5496d892d1136581c49887ff124e409c438877521e2486c99b8b11135e05345ab81212a6613bc0378dd106aa18449f7860e973356442c2853b072a2fc41d895bf156a2e64a558c0c97e356442c2853b072a2fc41ca95910a7656fe96d892725da2c8aac8c53b16d954ce17a8758a9571b648eb92ed124d2fc65f88c0d0eae58aaa37c5e916ad30762f4860e97533074617914d1751515e211802ca82f1bfc12a95bf05914476368911c8af71b442bd8b768a770f7429d54078dce1b945b4534ba09e0ef4577530f886219a297fd4570981473e1f5842f0829377e8e7890d027e04046ef52a9946655aa648cc070bb914ee29d8c90a4fb2104a55526d820251ba29dc53b0b0a178a4d3c9bf2c1a269a925ca6d14de0dec52e4bdf8e061fc247dcbdf11f514ee29d8c918e0620de1e695030fe114ee82487af0b0a) (q (ReplayFast.packedGroup 6 0x57bc52d44b181861e8c13581d327fe4614ad394392c2e167477b8f431c963f1c06f80ff061a5472245c6471b89074e13581d30f460f541f186a1230a3aa41a08fc683a7030c13587a32c2e074c35091852b4e3bdc537837114ba0ef4a958a5883a71e8c061826b07a616748c295a71e86406c7548fc714c6251406f856b043a074a1c4d56918f9030e87e826b0fa61e8cafc92df2c2e0e2424595f9020a0f4c1ea84b1062652ac2ce8a29230a06249af8f431b8e028497f81a3018629aa1c4c8a128460fa489887f107124d9a450d08527f20d8c412c4ad0966425a3e9c26b0f461f4c505848b15763aa47a1901b1c96053c84f883f108220bc412890d0ace02ca3e9c7a3114e57e23d1c26b0c05191e6e1860d1b2916767d68fab0c123c42245cd671aca182468d43978d4e42ca1c4c75d259a21ec9eb426b89160e2413593891bba34cc26795fc84d709ac1cb96152bf2122c1c48a350b3a191cb4185e514ea1d543ba80868c8f0e5c1c487d28b3b2a7c1cf8a7a872f0e2413587bb08be53ec2e9873b0e820e5c2ce938889170e24135848b2712191c3d193f928c11e8e1c4848b04d64e2432387f10f4632bc19092c08f471eec09b813900520424083807b0f4610349e0464784d60e2424593890c8e1f4e80595f88c8f1eec22f94fb0ba61cec3a0859da2625362245c389146a09ac3dd83972c2a1fc424583e327f21e6c3d387b106d64ce45498a9b2792533c10f87052a2e372c7518e452026357402184411285122e1cb95f90bca09ac3f89615071228d4b0d874927aa19f49608a932d521b9c24583b507d20b644e4448b8fa624f449c88cb0ffa4f6c54c8127151d0e5e1c4826b08be53ec24c8a6314d629bc9028a608713122c135859d2c2a1fc41f183d327f21ec41b49339210a2a6c1c48a0b18524f145498b8707c250bc10183f3074e2ed21c4c59d2bf217243dd826b0fe2122c3cd87a70e960f4cb3683690f624fe41f196150c8e0e5ca17838913b21c0416090bf040e12243394397872e2282323c59d2bf21eec24583d32cda172c6a289d88b3b122c1358647298227142ce8bc506ce060c0c283e307a61e6c3d8942f005a5074240847f08f242fc33989d92985271650593f921091676323848b04d61674b0b83d327f25a0c3508397872e27522cec26b09161fc41b385c90f761672323c48b08be191c4e285cd0e9200fa4e2c45f08fe42f2323c26b0916191c3f88367210a229c50547779e860684725464789160f4c3238bc48d4329dc7fe464786ce1eec35089d907c2026432381868d431eec53b8ffd0b921676323879b0f4e542c0c34505a1de2daa245c26b09161a843f8859d07d259b42828185030650bc87e802d2c761ddc90a89d926ce2fca3bbc3e923c24a2cace94750d3e05d4523450589161674350826b0fe21d6cb3683e92bf217242e585e52c2a55344e287010a0a1ddc5f98a7f26ce321403d842b29964f7a3bbc9c50eee2a9cb4149d994b20ef45374397872e0e9454649d5877229c23bbc77707520e845c649c5a69659cc5be459d84d61a843f895f90b92122c3dd83d521fa27141e083850f464ce4558859d28be55e22ceca9b2672087cb0a81770626517c2ce95651b1e2a8421e89d913aa4502558ca5914d60b3452b49c584d6122c35087f12bf20f541da85c90b961794b0a81770792553438085051e72271453f8c85186204149b38d2500f655e4346842a8a0b1d6caa687bb0a0a566c2058105030e586404c89610c86532c3db4a7fa78a0264b218a0a938b2ea481f83a917191dde54f83b915a11a8613586a10fe20fa407b845f0eee173471193d48eef09ac35087f107d2122c16584990eee27145c58bf2938b17945358a6f0da243223edcab116d91dde966959a8d430f5424594c104d6117c3f88777283a173426e93d50d1a1a84a9b87db0782061c0118099197d1f6e22f85cd0e924714a0e83b5079208240c283870f42073c0f3947513891dde13587f1076a122ca6081770b92120423f8479256a1ddc1e08a7f0fb6282c5c5d13126cd29fe282959b020a4c1c0c380750046027c98e47778fe211e495a847f0b920ed4a60845f0792522c93291310eee4d9c84989c59416530a450c98d14fd1dde282959b21161934197448b84d6122c1f482d90fe21ddcafc96152cda1b842e485cb0f7622840c28183049e42f4a179241090e00b4ace83f90c962ef2450c6e117162ee40f78b7b138a586469280128eef09ac24587f107d20b9c71192cd27811a26b4e83a117d5122e1358bd10fe21eecafc86e10b9635141ea875b0792093c24585c929161e8c54d8183030a4b04b0a87770d12438cb2f8d3128ea310452c46898eee1eecafc85cb1a8a1d6c370878b0b920f5412f90e329160f243d1824f15363d5c245895326720b5c43588a10d1210fc22090129a8b1c049774d31a6721c148d18f808f471e8c3cb874a98834ce4614cdcb0e0a3e9214dc29b04960f22602c3a118030e9c5814a93a4de2a4c1cd8a9e97a30f5437087bb114e117caa192ef24ca0f225e5c4cf0a092f1613587f097174d2cb4e4ab187722c8a553c2d90da21dd448189390ffa23c45c54aa1a6722a8413496091a352a866b28269180a3c3a54dd40d1e892a566a28cef068634c253ecfb11ede0d0c7454a779ff21824798491b9d520d2c7c348ed9672) (ReplayFast.packedGroup 6 0x5027ecc6090c0e3c927dac4cf0a2d3a3e7f5852d1d1d368ea1a8da29f63066471c4fab9e82365415385709f4b05a48ed4d379c3e34dc0cc8ece8a5352fc9a845218a4214a27cdc6f52bc13e4e12790a89f0325c42b391329ebf17ac82594949eb340342968ea29ea715b489e4f459c8e3d040cf8d649e573f943068f2a9e871f945b54f3b859a15ea6edc68d1bb53ce626285e7190d3cb62b68f298ea644f2782cb9b231d3ba63b4874f010d2e9e5d384c521d92dfe1d08b7e9db31bbc2d24bab874e0e845d54ba7974e446a5c4d37b273926364c683a717113a2e29385311d153b467468fb31d9b0d0c7b84d41817a40a405f4d3f9e223b5c0ca8d3e9a6b3c74ab38e2c99ef38b478e819f1a8d2f66a778197034633da5ebcd351d9a06547834bd59a82455c78a4bb197aa2f5c5d88c4d17b1237e33f88de9d7f437ca8a49d3815e116c4e94eabad0247e274fc74f215d3a461d383a91705352ea198d4a9d131b5c6bb4b95a6524c0c97a8b949d071becacf42e785ce5a5a458c0dd11611a5e42f8c1484e71b54166823d04e51a56a9b848e883f1be420f86952b3d07fe0ff869729ed1e463a78790981f1d543a78c0e9bef1d3c3b682f71bee4a22732c1f32b25392e45d89f29c7b3f7c7ed852b1d1138ce1dc87751c6538ee0f794269c670be41d084709c4f1d3c4ba403b87421b44861803b1c1f24e43fe83ce9bef249c883892d098a4a7a238d2ed20fe11c26e5c8bb0a65371e29585271d3d37163b09346896f0bd425b4d5fa0be441c6af837782f640941bb4dbd82f616d435485b697ef2fdc4f748dfac5e237c15c4523ab020cec2914db5859a5172626c67f27512e8e9158ba32b192fde5fb95808b6b1f04493910702f616dc2da86b70e663132263c63f098e24526afd18f17a5357637c94f69aab1dec1cc4d318eae477a68ed24d0a1a4b3a689c4c5256533f633e890499bb19fca2e4cd38cfa4a5a668c7572c0128de3aa84bd24fe28da2e7c5e30b9d32be3bf875b27bd318e37f806a971734045c54c419abe3cea618c74f28124c0a614c16d2b7e16a25f5c6dd268e26f438690da97cf4d1c4de870d04f92f465e881970336383a5e8cdf703423afa347cee90d1e3cb25e5c961178b05b47a74bbd8ef60be448a4bb583fe4efa5d4c21d258d2e9e35287c49737221c4998b76971b33f48dd8d130326334a5c5cdff1a1e06647574b859c76462468e81a119b92b4612c8303039d2b2e2cd8599148d2b269b080b9012e3dd255ec2a705523d7a55dd0a7018d2ac676f8e310332352a555cd411c4e066476c43ff9f6a3f9c7488ee91fb2355471e815107fd2a9eac190b327f92a8665a8d38953f1eec35e86c32a252a7629585271cc92a6658e839b16152a465bb92db16812a3e3b190a084ef112413b918c8147096c0514a8d976e174a53fcf61052929ee019803119a129e638f93068323312c0c8925294ef36f457f40b181b60874058469d8d3a1a6c03f4a75889648a2408c44b29e51a4604596b8816309a440880b089371a4424d8f5894e31af436187208d231bcc2498f590d2245c24ffc08d1d5527562468f93091d24ae227918c9143110421e90188f5710cc2208ff48f3f3e6c6da82a51ee51dde3d5879f0e951b4eaa18bf8862f1afc3628720817703fc05d958484f73b44142802320d1078e3dd845f28963832061c0ef04f638ca046c3a52a0d004e0f1915b0186023400981e312561ef41b7818503065074016845f060650bc8e285cd244e0ed49cb874114ce0c5ca3a93670fd6570c039921509de02dc6868ba7041e2cf218bd04d167a546c58641e3811a030c4508013011a030c7a186d30eee078c7f692df062d078e0828fed030a507401681e328be0c5e6b381a314cd078e0f189d727f20c5a369cf431fda12c41278777211601cc9b08d67128653f40d18a5915922b2c55e8aab15220ef4369877325791dde7f6877714cd12c64ea84b0938b093ca7e49438f7a22ce16c92752a864bba009c08d002622cc495d5ad22b522ce0618013011a2286ad38a668b3b2f6c84940138026062a24dc449091d004e04681770186004c4a188b304c62b8c59e914d163d004e495808d283a030c45087f112860d9c2ce9299258207bc346869f103a004c24d49438186023449588a108be173426e9475128522863f888a1179524ae061892b0fd64e5a495c08d24b922ce26787630a2e22860828c628a4b05ec773408d811a149451a86028a4b023406186032bd22d8c5a48b1f167a2284833408da1fa030c292808d09124c2c24089c51fd23ca47468fe31aa23f7421e80e10a5a24ac55e8b9b118e02bc45949c5938a299a046d0fd0a4a030c5338b4915c60ea47f48f29193a3a346d9815d01a614b40db8fdd107e11e48b28fe329e203148c08a11011a274a4eac3a707522e124e2c3a915c5250ea768a668a4b43f406185e512860ebc3019101138a3fa464e8e8d16c6299c5a48b0d16be1dd429289c98da20e624e2ca67074e2c324a1c1770186098c5b18a67207e2c7a450ca6707422c7a3e9ca9d07420e9c5f347a3a42a0fa2350c71707d1191e1e095de8b3b34940888105209a27fa258ca91074a29e2186c75705ee3132135c15302be397a0e9c15b029e3a0a061c26b0186074c3d184b107aa0f8c3509617230a50e4ad38ef71f8e392c1b8830d14ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf6ca238edf2a31161e39c8587106d1cfe6f18e430c1a4e5a2c3c0010bba1ce41ee83db07660a347a583cd03161bcc2c394d31c162b1471f93c51ef2120c23a969f272e492400c4739800217740c593890b0f04dcabe81388003062c000858707b619ee2ef8ddc8b0f00040c585df2a3209e4a238e2f1e55000600083db0316177c9c48583a3c6008421080b8800331ccb318000812b062c4948b911f5d000663983b3051a097c1ee83cd03161fc438180950a8214fc2a196bf0b0603940788cfb254219ec7a5814d29a655c40008d9528da10c46f845838b06161ca3e86f307ba0f3403f913f0e721c6c8c68f0b29224a84b4f4739851a0f741e68239278a02e48a58023041502563f886f307660e5426696bf012a01d407280f122962fe439c944727491ce62f28739085208245df4739a70a58c45df40958fe21bcc04a871b0e7e511c92f87392d3d1cfe39f84cd0bca157c244914b0172008c7c18bbf92522efa04ac4cd012a511c9304c73831631cc2c3853f1b46039407892a10bbe4e242848f309b47177c9c49471026131ce30087f118e6366607782e9017d31ce0c587f11c3613341f483b51b4601d403980f11c6a19f42ef93890262009c6ff855f081e10a46cc96150ec22e4463991da9bff062c3c382071bfd38d63798bf90bbe35049c44e1ba88e37b62ef93889b470fa41da87f10e0613340c580950cfa1c6c39f855f081e10a46cc85df2c2a2e447588ee514223b8a6ccc68921a60e84590473f8de61cfcb4f4095a8fa1bcc05f80b90dbe2fe40118021012a11e4612873f0abd29165228392835f36646d141ad835e06b4ae54ddf9c9e3a1a6a6ce351a9a067c7924299a89a0a6267fccff1bda067c75a4cd999b256d26eac209041601e48e44cdf99be55fa670c73b0e8a1d04266957a815332c405482672d7235e2658ccb10d223382696cdd51d8a066467483431a59375e60d830f1cda0d0c7a34c1b9bae0d0c70d4bbf977e306a6eccdd90326395a6afccd5236a3ccc6ef4c1b96c23c1c49390271abe4be460d47e184421f8270bce171fb939fe1018de71c9e3f3a6f3d4f51cee33e678e81a31a8d333e667819d034a379a667cccf033633e2727ce7f06820cfc7374ce399c6068c0cb8ce099c7338c0ce8e4e9f0719bcac74f67941642141f449299f7e3e0c4944f318a8255da6cacf111b2a30ac7984e859ece39dc7424fc395125a427ddc3db07ca282a544cfb31f3236cc6a8821d1511382e705815b28fd382e78e81571c153a767dd8ff106823a727c1c60d1d4a3e0c1a18fc282831e04a23918702813ebe74c8edc9f1f3ecc76e819d1a8d3dae36f95749dcf36cc7738fcf1e961a42795ce711dbf0d04757ce6919e2065472d4e2f87ae38a61e68ddc9bff37fc5e88e99032e24a26ffcfb31e3a065c76e4bd597aa54446ff4e199faa3b7a70bc4cd0281343e70b8eaf1a1d385e0cb81a319f137566ea83431c31374e6e98e17069638a26a4cd491c5d37fe6ff8f149d5f06747574f0da3b2036c06a8cb89e0f4c0c5b04efb977e3c1c3094d9985463662743ce871f5d287e77d8a1e9b633dac7c782a51b613c2e15f86af26153c1e802874f143d3bee1ab8bb89c6f057c0ab8e369dab055c7fa4ed382d650aa69dcd3b1da606547864d3d9daa065469e4e159e163c1c19f8efa9c233f847ec8f2a9adb34b470c819f1dfd000601980350002384470a96b91ad9400e30684370862400a803c7bd2ba1401647187fd0f85400615391d89feb05446ea4fb19c0e1e3c5ea4fa788e6156a685d4752061332e6658d0a9ef30a0414986cc9e7b3744a2b848e9e6f1cdc39d855c9d9335447d88ee69c5b3ecc716819b1db93ab6450843f20393a6672d880986863b2a14cc24b10120a6273acfb91d320d0c7bc4e719dda31be79881951ab10066ab88c6f09160a9c00c8e6b8c1a391e72381931de900667058f41003200cca874e439f860d047524e2b887a10c48074461868211822a2c545232537c672181931de1378e7348f1d06823cc267ace2b1f4e405421d9004919b1334b75910a84ef09dc3378674800b011402180051cd6339c73a88cd1ce1336667a8cd9032a37c267ac19f0326340a665ccf5199606546f14cf5833e064c67a4dfd9bfa3ab26f7cdef1d913cd679b8f3d08723cd279bc43d086e3cda715c43d1fe9202696a8809057d382671592a31c113f7e44b920896ff0e9c5bf426b82ba09aa793cf271fbe3b927f2cfe51cc1382678d815702b638227fac437087e40227e9c433087240026cbd3651b2d3e9e21c8441200d3b7e21c8fd29c0f381c7934e31808601046c04e019e463b7c0c98e309a9f3b946a781991c6d05667d38e0102b23c9a7eac43d086e3f527d3c15d02aa38da764d5971e49396654a81951dd63b241a58e589cbf3e9c72f4e539baa394c0cc8ce89fd70f94a30887c9fd34d84173945e9bff44ec6ff4fe78f1e287a7f2cdd5033e33a27efc1951a9d3b1672983431d8904561d9939502293a1e74383431ed536661538d989d9b3b8c71a81991a9937f60cd8dfc9d6f08c40f842298452429a703ce37033e353a6f7ce07032e06846f74e079d6e066c7034bd19d9a3a32347cbd10d1d2f1e5b08349178d36466c88f2305523bfa6a4cf1f033e35227eed44728aa15726d7c047008236ba7edc43d066d050609c8137264a) (ReplayFast.packedGroup 6 0x2b120f5c0090002172c3dd93d90b8206ac08385e50932074c1eb96911df60e9c5dc41d387be00263f88107000200242e0829b14160ecc14d800100121704379810708be1eec0e9848108f231043818e2519ee087465b8a0b0dbe1c6c6b4843504be586413e810b1992053411b41d3800200242e081070536282c22f87bb079a08e412f87030b82389467b821d1b1e1bccafa86df14161724aa6845f0bf61eecb0c8859223209f40858cc9029a074c03b80f9058e42ec2449261272e07ac363914083a7053438182d710d6213406689cf03a60e5c8a084371d3900263f88107053621f400083b30de6063c5c5827910fa117c2fd87bb04be09f49ec911904a2093425484ad090211e42f18cb71716087438182d710d621340048cc904f221f438d83cd19be2e346138cd90b5213fc0a58237185636ea254ccc904be1bcc381818f043a21f46c78cd717f20b5c1e6886b10de224c3d58489019a0b1c66c843d141212a467f860d0cf634523d5cb8d20823e0c357c33f19950a6e3f886f300021eec14d86938dba56da14dc6f30002117c3dd829b1ef20fa214dc45f0f7652ba140c0df10b508e636f86f50d5e2efc6cd4109821237f40cb81a11bc908de16b914110d62134004c047008200246d78d971ae907ae8018f3483a7010c02080091ad635e49b28d7e82133c2470f81931d9d041e0838105030e027c00094290b82422c03291f10bf6004c3f891190765041e0008107026e178c084961a820f1fc438182810002041c1ef926b07ae05a4a428131235a039c0e98b7f1b9a000c0f5850d1dcd07ae93581690fe20f7c09891ad290a039c0e98dcd16fe000c3f88703199e3b9a0e9c7bb046e1b4c3458d38820f00043f887030502511c3dd8107041a074c1d98b7f07d23774a7494550b7e14342878bd104d607ac1e488690e364bfc15b823883d708c49a341d3820e01e40988021041a01d400087f10e060a04a2387bb04be1b7c14d83cd03d654946cd94fb019a5154286850f196e476c6918a250d2608e43388cfb11560b5c43391650f56074c8a047ab9b7630ac99f87ab1dd522ae67d8cb71f4622ac403881b294236946d083411af928963dd80791a72476a0e9c26b03a62892455c26b03a63c3a14dc29b07d1041e00087f105021eec08383b31bba16fc286850f17d521a61508d231c3222ac15e80059a46363c16a91d910d2457400248ab996e38c48ec41078002133c3f882811a2e0fa408394552c35041e3f887bb020e22ac8a593d908ee1a9a455c7f1020e133c68c961b0f7616fc286850f0de209f469186df0d9a094412f8703288e3d545f3909d1b2a0c5c33588ab1cb2289678d8f2f0682399a455ce731b1e09ac69d88ab142228947e99140915722ac79991409a7734ec5088e149b2b1c6c23c91369b1b0c5c335904097cf04c403296690059041e26787f11a32586c5f38107099e1eec287874b1a7317ec3c44be78f7604c40328e210b7e14342878be69a33093488c4d178dbe0f3414d49fb8f76117c9884281800235043f889fb1a820a0488c4ce187e624a457c4ccf8a1e26f2660c1051a4927ee36f87bb13f61bc4a8980f10d4d27eea4383e907921b7c4fd824b2b7108161028b24996b14ec04e4c7381e65212634ce591e352f467938d190346065c6814951a71e2cd24a0cd391bae32d4576467b8332381227ed20b026d0b4e56c8aeb06f62ba2149c64b052908160bd8b58803303b48934001831600043018f8b0fb21f7400c83df040a0a4c16980e7090a2504977895085a7062c00c83df07ca08140008f8b0c061f643ef83e70526287c4a0818b04be177cb488cc12a460a9c10e82d2852751e43b08fa4851754e47f14237820e009c14a84fd26e65332102c019262e00640008f8b01da180c3ee86e12a25006600c83dd031619ec00c83dd031637b400c80010c061f746a0828b01de0a4a00cc0010c061f9400c809d012b2dac11b8b4c803300640c58205288e0252561c70519ad081600086030fbe08141ed80190316120e2ef828d9e56546204ac5df04f100669e2820507b6000430187e50fba1f7c1d989c3012a3824146825f1f16062c7bc96bf090611d4a698e3f1e9630ac00c8b911b190a4e7c59512812b0ecc1498f8b0c0602547bc9513090601cc8e49218812b0ecc1498f8b012a19d4a894095a88e0ecc14680951baa08e204ac3b304123e2c04a84751ef102562ef8094840b000430187df0fb23e2c0c583e9040a377443e8feb0a1e2a260b591da840b000430187df031608146f6423796222c8c6fb8b56840b0fa4a308205046e2b0ca35420587d205ac1b640018c02000410296c101ce03d4076853f07ca0f5c1f383df15561fc438185df16fe2a247e742058c0208125dfd2ef286d2b161f98a769557550c93a8490943f333c555420580020f941eb83e7220649ac1ef818b0fe22b14102944713ee154c39a80e7208249d44a0c5df16fe3b22102c18b040a25042ee8e2d1d925a445bf8f9b143d0816379926b031633840b481bd235a04c407380270bbe3e3c1028429040e479450f8e74840b41049c28c1f24ea08145bf8bd0958b1fc400083df01da521c379818b12821774b4f8c6918ea066c64f49418ec2177c92f4837966e2c5c68b89408e730dec58b458796d62db41bd8b228003062c00085dd0b0e38bc6ee82791ce2)) (q (ReplayFast.packedGroup 6 0xdf43f283e5138a1c0c8f881ab0bca126424081dd2d223f0c4c684b12d2a45f43b4875311c2184a1bec3d702fb000408f8a0b06fa51d41d18f670916422c0329429020a17943f884a9242a478495d84e32dce3fbc505942928ea422c90a91e125760a84a1787c902960194842810502ee0dbca0b817d07e200b49478cb32b0e14a4a7a8b87096233e41df849f111226144c1936e8a53585429444e38c8636da254c001023e282ca3a837d0fe21f741d18f67091650bc845806500f201eca14810512864b745f78203257612a4aac9503000250bc859953a895342e437084091781122e898908a87470df43ef87f086fb047c505908b00f24214a23800106fa3d9ca1782e11cfd0df650587bd06f909a66868fef043e10fc65b865d1b7e4504b1e83a304d233e42e38d6488c31c3438989d086fb0414379894e85af1c3c38a89d0823f0f7c08f82d708c251d41be850f09f634243ec87f086fb1184845807905ae04140c4930d210a511c08b93cb023e00041be8383072a1ef41ee87f10fba0b1442c82030d9e39d41f98aed1cee11d617a8d7688c3555416b811f00020df43f8859f07ba0f6c3ee8cf708ea1184afa8e2519ee0874000837d0b3e1fc41c18d73058a0a9c1b68e0900823d1421e88571a36183457c447599ee3894000837d0b3e1fc41c184811ae60b14153836d08ea14545e38f452a0615c223ac0010fe20db423a90070c8635a47a2878f15fd0db665a8afc85af0a6c08fc00106fa0e0c3de811f28ea54fc2cf836d07b61f9467b860309fa57d416b8461a61a042c23042d7800254fc1ee94ab28ea38941ed837d051652f408585531c560b5a1b6c11f28ea00041be953f07060eb43de85cb03060f741ed92ff06da38946c78cf72bea35a421f82d70952122c7a2878f0c1a254468d448b96c21e3c7a242d799ee08742cf8703000207746b9828b00820a9ca528bc71c123d14800860d09c5047e381800107060eb41ca81770f7a179416b810521164214a148079023e4f2c986818903e2020405095550a520f7497f836d1e964ce42a196b9091514a65a98b2f1a622c3208fc2d700020e0c3de85c10b960f743f292ff06da150c2e085cb0a52363c845814b00e650a484294470e0600041be83ad072a1ef42f28ead1d2a047c8f78489054256ec37a95df0d8e17ec5df85832672476401a80311a51160e8bd8ce51471047e0ee811f2672122c54d8041054e25bc6df411f96c22be4597811f16c5150ea14908500020df4b368b611ffe3fe43c78fb88a53422c0a5807328524214a23800106fa0eb429491ef0dba56ea294cff71b1e1c0c75190131ac6370c74a8fa900862284018900085af00041be82d707b61f9430195550b3e33dc9d294bd08c113f623a92fe85af00041be85c103060f6c16b44a98b8235a47128cf7043a57d46c7800106fa06142e587030f7a52f40a683bb054256ec37a95df05aa2efc4358cc926de25dc1ab89b6877703342fd82c6823f1bbc08f436d8e1a1c4c80342d7851652943b08fb48517167c2308cf680333c5c1a18f008013008c00d802104a23092000c00100120a2c00c82d706da31cc6a08ddd0b7e0a6c3dd871d05da0b8438887170d9a4b149d384fc86db0024174829b00010b5e00480010f760a2c082829b0e221c5cb0c429b8bfe1fc2145c00907ce00042ff8001001200641268d990fe1093643e85c1141500661ee80098012093400c8583049a002421080bf000217fc3f88001051600241ed93890b7e04241e9825f0526108412687bb0e061b7c9ec9491053637bc4a982d71ed61a3c11787ad043e10fc1b68039029635ec8a080331ade25ba16bc7bb08421c34b4f429b8f761c3c294429380f601f41b6428b849a00241e983db1fd1093600480010f760f941ed824d210a05ac6ee8cc505161f648ed428b8012093484283e507b63774a30850d198a1fc4769934684fb3f2c5088f22849b0f6c1f28fbb047346dc43e4009800217fc00441eb840633820e9c22b1eed041e1458f9880131fc40008107001203b43dd86f32d3d06d6b5c86910106340a083c1eb0e060024083800103a6287c11c8b7f1a6e29ec10e824d1d9a038c0da80e713ee5b0476a8d4f087a09f415091d90086394a13ec6f30f761b7449141b596fe34dc76680e3143e087453d870304fa06d40208e371a9e10f480083d7156106d65bf827d1d9234dc76680e3143e087453d870322064e440da854309fe3b5471883d71562400434884371dc109f66b88cb903323622126c23903a607ac004810709022dfc8d681711a9e287c881926b0e6a3b5469b821d14f61c0c71883d70e3656cc220824d05423c3211cc1d303d600248818107000249d436f9543052a08e436982930c9209f42de85e30a3217ec9c8427d92d624da11cc00903a6454c0f581ab020e179424c91ad02e208e438d824d0d121f4c5d586ef265a0eec600424d943e2ac46a78fe72b6508e68a983c883d70024b0e8a4d000217242e0954d0012440c935810703d6074c5bf8fb303e208e413e96c101ce093213ed0bb1ea238e47cc8d511fae3f8c2338b80849b00042e0800903d60f5c0e98b7f0e06041c7e142398012074c0f580010b822dfc24081070e060f5c7e141eb800217242e085cb001249ac08387bb0dbe4f64a1081eb07be1b4c51082950c961924a02851b07ae) (q (ReplayFast.packedGroup 6 0x94c12b82bf05aa0134435887708ea0fb411b85bd1492180a1f6c18f1716087436286bf00020c242aa89e507da337c66c8e090f1e0d8211bc309031e21dc23a8cb7171608741d5876325d62a3ca688cc904c6154c66c8e0914120d8467f85750d2232f411b4475971608741a091b5196206540cf8dc881530a2c2ef800107560a2c8db83db0d9205f405484750e86155419996590042052223ad045151d02a614585bd00020eac8db83cd07ba063c1ed8b8b171a1fc438186c902fa0e542f280a90e861d9c19983a32cb2009482285bd00021d8c23a8cd912421e3c28c864b19bd11d616385a109fe4d1ca64933d139d02a610e83ab25d62df41a080a885170004145827906464e6ca8c8eaf079a0d04738428b8d8a1b2435f8001075621640c3810b020a0f341ed828a82fb0ec4000411f8b7a4a1208ac7bb210d0006242811f022a00040be83c308e905f6242811f00024ed408a87bd02fa44a405f80bd0e7a01d40f887f1021e1c3438994be82fb1fc4000824f02fa177c2df87bd1c191216242949b02f9121608f811500021ef4a3e83cd0fe20eb494d80bd0042096c61283bf8dba1fc20bec17d023e0454000847507860f541df4475a0aa48421dfc001023e05f408a947d146a1ef43f886f32d3e03c40768e3527121c4c7c98d4082fb0f740008115278a05f41e187dd217e0eb47cb83db0fca0f7c08f929b1a8202fc05e8d3500ea01cc010820302863384917853b058d05f600083ad023e04549e283df0fe20f6c1e683dd1f2e25ac94d81dd017e02f403a80730042025c54682030286180c670853f2081047e08a961d022a000408f87f10786517c1d68fe8823f0454a2f9555022a047c7f48115012605f424a916c82fb0f4c00087bd022a093c45387e50dbe150c9e281dd13ae1eb408f83bf0a821e1c0be43bf822a00043de89d705d2229c37986df17f22744324811282fb24a458683bf15f22d740fd83a71ec5047e0008115075a517a08ac115023e00040be905508ea440c935848522221fc41c786bf071a1cf494d81f10ae2194a242c3df08eb047c000817d20aa04543de8475222221f41c6873d0e860c148ed91e30f4511d608f800102fa4a6c08a87bd0fe21f641ee83db0fba12c423a825525fa42fc160873d060a476cabd8079040e1214344867b2a311a2623a811500021fc41ee817d0fba42fc3de84b10fb2047c97e873d23b6121494d944704aa0b0403c82072af60c14795867b8a1a01c45f3450f9e5e3bac0ca8d5688eb045408f800102fa12c43f883db0fb21ef41ee929b0cf62f5c08a80010fe20f6c2589447023e05f494d87bd0fb241541ca8d07022e11d433d95190abe01e410186d118d2197427d850f0e960bcc6bb8ad7059a2bb233dd4471e56157c03c82030907120c1a0833f19ce39440ca8e5c8907120c1a18d2f1e020654763465d924217f42ee455f8272143c8ed447595ce2c4491786d908e912c608a80010fe21f741ed83dd023e05f494d82791716063c5c6922f196a172c12a92fd235642fc258873d0e92157c28c85e28b971abc10592032432337c23c8ac282fb000408a817c8b072f64a7445718d464204688455f8c864fa45618cde896324942ef41158fca04521dfcb6106ae2c3208ac001023e04549da87bd138a4444258926b07ae499c1f3820303e20e341c7873d0e860c1435f86c51f4a56f450f9251128234b41df898c8963045408f8ddd07de045408f887d1bba51545e88001138a4ed425889210a1a1b74a3145519a1e49ca2a1d1170c05120e7318ceb032a395209ac76f0eea2dba08ac115288e0f6c1e683df023e04d48228482826b1b7409a452996a215b45b144e3a2fa2c5209ac6030002047c08a845f0de61ef43668135079a4a6c1d685e30a1e1434a3144b18a1e178a245cd8d0f1104d651f806502690fc66a18eda822b0f7c08f8279022a0fbe82285de822b1b7408a437f808e010c6ec8cf2822b180c22f83db07be047c5c583cd171a000494d9083022a051c03c82030d5d0456000860308be1bcc3de86cd06fe096c84183df023e09e42de83dd031e0f6c5c5821d079a2e3494d83ad0e06053408a8cd907de0fc46c7872119ae3adc901860d087a332466591a1054647621f8cb8d0e36337c3c7969516dd04562a885a1022a140427f874b1f3a0fe21f7c18f043a1c0c5b0878f19be1c6c75b8cd7199210f46c7899f22f50fb6adf937c87472bfc5b78ed915d10df605085cb0311047eaaa811e82fb0f0c3f8411f823e05f41be83e700020f5c3f883a3284202648f085ff2d150e8e935800107ae50bc8f887f10fba0fc40f887d907ca0fbc1d183ed2d2214a45c384b104060fcc2a1921909c6122c24f849113ce1b2c51983050715138e0bb84e30bfe180426f454387e612c45c381ab0bca11e4245849f0c023a445d68f81178514a67d98f991c7235446d98f512ac2099c1538b7087db00048f891090716027c1f6926089c712c493591030356179424c873508f2184c2af85ff11ca238c74888b921be51945d843f1a4ea42f21d1c7f107ae440ca81939086fb05f41f3837d02fa49ac08f80010fca0e8c4b583f10dea077412a91e109120b043a18db720561c4c90744a9874e0ea456b448b9c8a06946b143f1a84200043f283e5138a1c0c8f88fc3131a5a441dfc3a722f90e8e000811f02fa) (ReplayFast.packedGroup 6 0x1d8c51491b70316061caa693c51982172400e830104c2494c1178115023e1304a0783d303460a145f941a39e160b5a08fc5a10025045628b90e502e60a2a087cd6d228a36441548d71033e32e2029c18b26be426a002c7e5000a0f8c04b810f00a600142a882e1022a1eb42414115812e043c0008053000a154417082ed21b2120a087d555000a0f8c04b80010ec6001417482e100a6068c08783f7020a179435087110e3a216408a832f0f5a047c32881b51bce58520dac32f03ce1eb45b08349036a07245cb83a91bbd07269738de10ece288c52789f10dae0ef495f41b592d6004a08fc0010ec64ddc29c81b4822b216417f82fd04ba0452087c71f0009014e1ea8005812e014c6ee85e3012e001400083e900a637741fb8763064a14344de40a984fa0e8c9a58528800b025c0298ddd0bc6025c00083f700a6377408f80a90fca001416a958c800b025c0298ddd07ee14340008763268e025c0298ddd07de014c00083f70152025c6ee85030a1a00143898321023e1f9404b8ddd00021d8c1e485df1f16072415d85bf09161d2a002c58307a6154410e8bd104d61f94381832f0e8e001467a83c91a46363c5e88583054221a48ec804319c500166ee870d0e26177c6ee87030b7e1b341e48583043a2f4415082b710d200146718343087210f47be40a98002025c0298ddd07ee14343b1871b268d014eaaa8001012e09a4029909b0ec60fdc1f4831b01524a2c3f2953d02d623a49c3810526be484c087896b062e0c4c07c9124821f00043b1871b021d068e63e8c9f0346316a029c09707ee09a41f487e5000205ac18d9387020a28a41be8237030e4bfc04c829b2292014c16bc3f315de2c041bd8afe84d30fdc082809700021d8c381955514520df43f283d305ae1184ac3896b09620bf4945832f0f5a0c4c26b80130a96462c1344313812e026498683bb0bf6004a134cd7b062609a226bcbc5208112c6aaa83f7020a28a416b87e5031617ec14dc105030e02644b5809700262f2c14d43f7812e282caaa887c812f0f7c04b40538412080c013805287e31bccadb41b5836a1e22153c5c909bd045608a9620853708dc0e441eb8aaa1534ac6417d96c22cbc5b186d725d1026e15f8671183d025e0f58001012e0cac191817d079a0f7404d87b90f761fc42ef870318fa31d46448f4b19521a440ca8c5f2616316a04dc001012e0cac18f809b023e178c28680010ec61d2c3ec89bd0fe10a368a4849481370f741e681eb0002025c191809b02fa1d8c14d87dd0fb24cbc9cd828d261602fc05e8f97058a4554670429b879a07ac0008097063e0c8c04d817d0ec61fc414d939b0c061bcc2a584fd051a4c2c4b095b68537117c0f587f10136174c26a86dd03910a2e29c85a883d7025c00083ab063e1d8c0c58a290b921d2c3ec8a2900021d8c04b831f0756062c2e4874b273604141be8a4d236e556c191809b03d613042a083cd07ba1fc497f9149041633820f5c7f107ba28a400083ab012e041404d8763063e062c2e4874b27360df4aa691b72ab60c8c1e692ff229241041cb8bc524264d9c03d842b0ce2338204bc1eb2936025a144c7d9022507ae04b817d05164c2c04d8289017e02f47cb802300420f341ed87dd058a540c0398075058e05140f5409787ba025a0e4cf8b0a85025e1ed809b00020eac3f88097236e177c3dd81c8812f0f3404d817d05164c2c00087f122921d8ca2f80bf017a3e5ca6980972ae20a6c30190411c7e14fc2a9925f0e7d0a6eab885d329f6535426a93972cda39ac7d5428b8516177c14d828b054e0db63dd85de854f1f9400083ab051646dc04d85df039341140e4428b813600041d5876304f2062c51483cd0b3e0f74712828b0fe21f743ec8113030e026492d8d73054e29dc1b68fb4851709e40c58a290fca17ec0e4c6dd0a8502a63648539015106d60b68f4f28e619da054c6c50d7e30a204dc6c50d921afc0be95b700020eac0da8237051602a4364939b063e0c8c0be87630fca1f643a5811f2a32072404d848283934e6c11b84830d9200043b1874b213a1b2c02681c907e2095c0168a2f07ee53648988c8487e3072400087630d7e438a11bc6c50d921afcaf241b587ba00041d5817d015206d48db828b171a0f6c5c5823700020eac05481b5236e1f64364876307e24f1c0a484d70bbd11d65b5856d16990fc600083ab02fa02a40da91b705160fc41ed8b8b0fb2063c5c686c90ec612c41298257057e013423a8cb519b2197451785190e9610249ca44b1971a12142e581c909051216aea8b2287e31f94054428b8fbe02a20dac6c50d7e00043b182790fb25622054c6cb0d8a1b2435f800107561d8c14580a9063e047c3a581b5055a1fc48db848105ab0fbc53941b5879a00043b186c9051602a418f8485023e1d2c9cd8323075646dc0be839507ba1fc40da82bf09060fc20dad1b707de072402691b70d9600042f281b504ae122c16a84790bc604b4a8041b5836a0fc61f88495a696413c59341b58ece0e8c38186cb09160b4c7bb8499041a125428781b51a7a3bea24ac78d0a524d2cb0241b58a1e06d41a08d84890b140cae043ed8a06168216ac50d0bc502a600083ab051646dc0be83cd171a0f6c5c580a9046f026c35740a980020eac14591b7079a0f740c783db171608745c687f10e061b2465b80a90542)))) (q (q (ReplayFast.packedGroup 6 0xcce3b191130666130432286a3295a01ec8ff43c987a60f541e68c4b212616740bc83c906023c840c382770892027c04c86a30cce0b0a149c7ed0bc202b42f9829316d60fc426b850915261f6c6e084ef1fa1135e5b5874f0cfa17841ed850f0a0a1f6c26b450f86de0eb464684ef28be48bc6a443f196d61d3c2f0867d076a0f341f8850509af3704627857327522fa21f8c36f181613bc2e284d717090a4e3f685e1015a17cc14983f10a1e3af4284c4d5181641640c1942f0b8a1422287c7ed05263af42f080ad0be61fb41f88c0b20b20e1462983c10b8a07862f9920108ba28f40f043f3962a0d5c5b743ef8bc217cc1f742938fda02b41f886e70cfa17841f98655219a0b2c1f48293147a479a284c02d07f2112421391e721720fa21f9c1350a1d0fc63f685e1015a17cc1f883b3208a480451e86a3268a01e48b68f3687e317cc1ee83cd07df32341c083830b8a17cc64681852402117451e850903c31e84b1886a303c2073a056c7ed0cfa02b41d1437f9816170c2e28538845342bc3aa874f156d03e63b48abe815b1fb433e85e10f76181430c87e707e203e4056817907de170c2e285392a9a0fcc8a281790ec619f420b84610dce145c368968505a60ea45ca892f1196269416583e9045202640c3905706fe044a114ca4d0ec6513415f940f045219b4aeb4539a0b2060cac6942f005a1e2433583f88a2f48f46a2968487e74934a2f43ef8b3a21f464683e30212105c926836105a60b3453b40ad87e203e42f0839507b60f741d583b1015a29342f0867d0f76105c23086e705a62e5449788cb057229dca2782d32a9a1d8c40e92b906660dfe3c4866d03a24efc11d8e13106d02b65ed833303a2444c3b1867d082e118436887750dce0b4c5ca892f124e217c465902705a202b44d28707120629dc167836119b210f41bf85d52cfe1b2c36187890cda0b021bfccd91c1228640ba837f28a228aa1bfccd506fe52741f74361a78a02f405f82bf00462aea07cc3090cfa17843dd83b507a60f541e68e0918960cb4849859d02f255341e490fd103a1714150853902ea026466a8d8f199a2f5407c821d16ea536c67d842d10b64764890887906c21dbc23083a906f6303caed43f187e60fc428b4539a6c2517c33a86fb25dd135e9b084d728bd145e2f085c50b8619f420b84610eea1b9c2878fe90a2e0b2c32a90cc8a2f45143ba867d082e0fa41a9829323ce145c32a90af125a22e43c9852987722c9228bd059030650bc8a8802c8a1f0ed486189390ffa0d2432a91c289af19d437c90bc87e317841f985c50f760f741e6839509ae0fc41d944d7872a19f420b83ad0706135c284c701091a09dc16044d7972a24bc496885f1196226c24584b105722b7c56d903b15b912c65768af5016a2bca245cb3516262bfc61d8ae888c32dbc59b8b5120762d1220bcb6b169a2d0481d8b3287e717841f9887d278a0cc622f961109263d2426d86c50661101e33a8a9e87ef1da43c943f38bc21eec1ca83cd191a0ecc22f83f19a8a161c75e81352d0a1954aed43ef953a357a1ddcb2516861cb457f43a394da298c52f903b14c10e5e5698ac1156640ec55c429d88be4164181829c87132ddc557436d81323d2419843499652083c599433193f61a5218dc58111990c361cd830c862b3744954428d85ea0a32189cbfb06610bb607b8a7885af0eb44a142d5875a271215dc75d080d07fe37d81fe856f43148de890285531ca483c429b8a1252da146c3bd22e50a2e2198a2685130e9c82d427d97e64e22135c743264d09a6219841684bb0eb489c41eb80ca018c0de41c981ee11440c640bb810a02ea0dac62f2359068e2c58314828f154c0a3411f80d2018c25c4115812e000400281a3022a047c0f590fc822b000404b81a3000a045408fc7630f724e6c485938921261d0c54785fd0bbd045608a811e8347001404b80010ec6068c3de939b1216312a0d1c005012e068c0da81c90f76177c1c441c9812e00140d180010ec64e6c485832d21260c040a18073017e0a1404b8005034600043b1890b2736424c180814300e65a7c37a9166836b042c69241a3823e4e6c43e411fa36e4e6c50540058fca001208ac0930f721d8c1448186813700740328132800b045404b809b023e00120becaeb252e2b9208fc7bb0bba0e22002c09b0bc6001404d8097022a4e2400086f31a665a7c03981330052552a04dc115000a025c000809b01530bf4a9a91288137026c6cc80048137047c1b6811f013617ec2ef409b812e00043b18005278a047c38185e50c0616fc2de86f32d3e03c41639041072e14640be83e9026a0c6c3a5848b0f12026c88c82d307520a340548fcc82fb0f249ec8692823f00146cc8115012e0e2404b8001022a402c9c4812d000a4f1408f83c907d24e1cb4d82090345047e80593c50ec61bd408f896b02fa02fc03a83f10d7e2584161854b085247d20bec6df246e28cc9ec411f8dea4d6a08ac005022a00040498097023e05f44e5936700e607bc05b417d800a024c0be80ef017105f60028115023e025c0be907b27d6517a0bec001000a045408f8763036a025c3e3928b020a214c04987bd05fa14e49a885e507d20ed48a1892902f906d608f810506fa214c9e2809728fa229c26b8012823f025c0008c4b05fa0f4c01f9210822b001404980970002) (q (ReplayFast.packedGroup 6 0x2cac58d92b3168d01ee1998a6b07461fb419981d52906045c03d85e10c321f9c5698ab904520a4c497892d0ec623bc44d86570a660c8456095730982156c3b394eb159e103c65643a383aa520c19987ed0da2178430c83a309aa15743c38a6d14d208a43a790eb070a24b21d1c11714da298c5308dcb04510cce0ea87ed06660e8c3f38b6c8747178430c83978f922dac08b8b41166630b48fb892d113614cc5a68d0b0b0e25d4624436d8dca589a199c33303aa1fb430c94830bc20db426a8d0b13c215743c382999d7a2da414c928b03f62c021b6c33303aa1fb408b87e7166e2dbc5a88b451b9647da199c7ed03aa1864a4185e106661354685855d0ab61d9c3c3840f06da1d3c857892f125a249c4779027187a430c59881e912ea591a1b6cb4306c2083c945852886671fb403d81d50c321dd42f0830b020a4d9ca3a85c500e64d844ea840f06da1d3c857892f124e23bc8138c3d21860ed41bf94430d8a1c0437c922b06650dfe04c93ba86db1d8c3ba9483022e2d3c59a8b430eaa12f48fb892d124e226c81384eb120614ac926865715d2254419583a919d10d865a19695041d0c2e3ba811703c20c2c49689271136409c861852911da14cc1afc37b16310c2e5bb837f215d07560ea830b0fda01ec20387e724950c2e0ea8a6b0fda07542f087e70c0a18641b08ad3152e08a449688b9061613549d493f329d50c2e114892d11722ae44b1896715a60e5c56086830eda12f42b4835f061632ac7e48c7886c301ec3f681d50fce1864536924b06da1d3c36885e103c2060c0c286e7045224bc49689271196409ca2983b513b20d841c2ca4b14d10db6114892d1172298c52d88f914c10d261d1867f14d107563f6807b0bc207545b587e70692101c2828c2d0ed21f6c6e084ef258630221a4c7ed03aa02b65a08b33162248bc056433190fa336466f83db0f1e2e2a0eac1d500f61fb43f382c3080e3af2161cb15168a0fcc1d3812105ea1b446bb429996de27bc5b44277aaba2dba11bcd4d04ee347a0eac07b0c321fb430281d483d359e45258b2083ab08dc3e486e70bc204d419881d5053207a42e2929905a6517c1d49329125e249c477902721861f341da852906da335428f8cf50b5a0f6c1ee8e091b1e0b0ca208df48587269c2f788db101e201c41f81b71e2507a63b184d517b6088c1c285d5082e13049e281e904960b6436183d31c9a0b0a14cc7c9026a178426a83c9124e24c4813883d21860ed420b8177053227fc1d9945f06da0d2214cca4d05b2109c14c8099030e042c79b9448884f4f149b082bf00ea5b5220bc223070a17549e282d90d864b520eac331046e17840f085c507e21b44a2f8cd5030606141e0928b0a3e1b9c67a87bb0b5a0f2449788cb06c2075414e922683ab0fc41ed8e0903a90d863c38bcd084e2fb20eac3dd0dce1f2409a928b0792249c81387cd125e23bc3fe83c10bde27e438088db2bbe2efc246840f03a90d265898b4312a24b92198c7c906620eecb4295628663178411b81e1080e17843e4813509aa0f244978927204e430c1da834906c2103c9f9833086c3156c4aa848e8693060c1d6829d25b908de3ba87c90dce17843dd834902ea08dc3b1929905a60ea4994892f124e217c81390c3076a02fc11185c52a9a1c04249848d0132061c40e8113141e1e2433893bf047620dc81e81d12636098205fc0bf2a1201d41b0423791da1dd437387bb07de1f3422f870109264f1411190fd1a8a27fc1d98e070a563f920bac5e1251607841e085c521fa06141e4892f125a23bc44d89f90e023d2424680c9081e05d4aef81f3046e080421287a082eb07840c283c107ba0f8c16e942f02ea01fc20d87a0846f08dc22c8b67167e02d45a543f187824a2c1d68fe905ad0d263e483f107765a1453b874f12ea0d221f8c3f1080f0eac17e802f212608bc1e9803f245650bc35f8f9087e31dd41f790c32d2a1d3c857892d11360ef425843ef92721ff41e4c655215d0e16ae2822286db347c6a68fb10e0a0f8c666433396422cfc3968afa8663217c477848b187a0b3e5878ae5166230ec57d4237962627bc587422390fa335c66f83dd046d07563e489a707ba0e0c6c794b903e611644038b6715ca2c3c3418f4d059e0754111432988be568a13bc705199908de382818e815b0bd409083a71d1101ee2f080ad0fda186411b807b0cfa0e8a11bd48309aa15742ad878708921a8c818807926cd01ee3f380ad0fda18642f08293066601ec08282372a9a0db40c3407b85261d8c33e87bb17b6117caab83310e82136c26e94d9065201ec03c80730d46493437c848d04ee0f24322832f070a11821e4c6f90f7627ec491825715090e161ca83cd07ba0cac423841705a6577c3738a771b6a0eea1bfc3a1181d0cce3b187bb0756078417e89cb06fe170c2e2874b0f1219143329264852704dca3a84dd2c21078660583cd191905e69818b34815b1f9c0bc87ed24961fb405685e10be60a4c82285c520b214241c28c5307820782149c7ed015a05e41e683dd07de492a0bcc7e70bc202b42f984d50fda1eec14983c9066605e428483f1080e01ec1b2956f0d460cb4849810b0c8a3c843339618880f45b42ae855b0cd619d451543f18ec613545ed887d0baa1304203433389aa0f6c82283330e860c04790855d0892050c03c93f30d45) (ReplayFast.packedGroup 6 0x143c0ac8095023a05e4b1181d482f30dec58d4159876221f49e2858727060ed41f0934a80f71fbc1fd85170a46145c087892f115a2e4c0ac8927204e0b4c09a90c30a521ce46f481d4805f004428584f90a1a175c27087ed0c3200bc74b807b0fde0a241d38b1116262c548be9562823b2cd45898b591b3a2d3a087d2f502f101ee30287ef051204d474b811d125e24b449388cb1172409c03d818f021e2ccc5888b6b15fa1d4c4ba410f85120eb49f186d121860ed48be969520aa3fa4173875323de311c88f86e121c6043a0c7c51f16da2cdc4dd8b6f06420d4203dc289026a01ec0c7823685130eb41f89110831f0ed482a83f1081a135a08ecb77082d01ee1d68b6d052605dc1449322805f004427c850d0bae13843f6861907f600bc25486050fde148c03d851f17262e54497892d115a232c45c81590dce063c4cb8b2d16b2264c58593a906ae0bd47948e410d061a046bb811d066d063e5ca892d117224bc456851f27e6063c6f48b35160a3134598418f95b625a4574832115c905665998ae71bd22d5a03dc1350a462e4c5ca892f125a249c45688b9204e056403d8177081a0f0488880bf07b60f7465d8cd71716063c2f6922f16b22c2c38293a8881b08dcb4a92ab09b908de9c195dd15f905665a38b2b1bd22b7a03dcb93172a24bc4968927115a22e42dd8b5708c22cb45708b5916160bd479480af0e9e1484359846e805f004427c850d0bae1fb430c82fd09c200bc3e38159072a14148948c4b0fde4a2c66383d317c248ac8a2823b2d2a13749cf83a90e9e01ec5734159881a147ca2f82fd0c0a1fbc1d5928b141e15cc0ac8a7b228608dc6c78ccd135e15c2017c2fd005e0e548948c4b25160f4c8a285052d2a13741d492ab15bd00be017958c8a472cdc5ad852315d61b5c2c1402f881a0eac945853b28be1e2487e802f0f5a0f8c1e98e07170a3f9432d864b1ada33348a2852b054643d22c1c0af219e4bea2b9d113207115c66a68e071ada08447ed405191ae01422aac0250056118c48c4139826e552409c440d875602a443e4077aa9a103403b89d48aa7117cab5454daa9a554c9b3454b985e30848fb892d113621c44f98c3f0ab645b40b2853b1872300a2a1d16d0a8301cc4ea453b8756312a29cd50d07560bf4945958d0f120cd4849864b0f5a0f4c94e86768a2f0ea428b452794c617b45324523a6064bd4611451787422b62008c7ef0021143e5a88b6f16b62cdc262874f23aa3a82149cb5116b6131414945098faa408c3778afa8a0b0ea457544dd877a2bda26bc3bd15e9122e8e8852700a50e160f4945286431d3c857892d117224bc46586d123a227bc60895312b02011410884a1091501ee22d86d1215e3a8493d892e80230044535801100f6175c5ab87e70fda00445b5874f00f62ccc5b686d723864aac4978b4d099a17dc9f98b650c7a1bac543823b16d61d3c5b690eb076a161c9158761162248bc8d283a705ea045c6bb40118fda01ec00885d714ca175c53687e706371d3c8578927204e24b452f8a6f06420adca2984cd0bca4fcc1c2424989962a02123c74f215e24b445c86e50cfe148c4f740538ed60db2008c7e70fda01ec2eb801100a62d645ad81d50bae1f9c5ad824916b1014e3f385d716b22d1c5ad874f0eda42bc496892710e222e481390c3076a014c0eac37b1639014e3a7805316160e9c17a8504802301ec2eb87e70c321fb430281d50022091c266861904920b3e9f9874f215e1da44939027218607a449642498ed21d3c8578927204e430c1da86190bae014c16792dd049209548f0839307ba0c6c26b81888493133412444d78e02496a18dc10502160c6a124c7690e9e42bc4939027218624bc42f892d27e60922167c73d0e86385c8d2424994960b3a123c1d5166e091c0bb91d50512135c02990550e620bcc575898d0726274c12a8b00848f116c4dd89bf0e9e42bc493905f220e147c75085b70e66132c26484d7164e0e8448f824704921fe446e85f089af1d3c857892d117221c449788ef09ae014c58a83a7162a0fcc26e93a889af13341e08b012c5e0d469f98b68802313343f38b3516de4fcc5b38011164a05ec29484d68023133459a93f316ce1dc431e82b708b61b4400881770b620d44029839916250d4636883b5079a0f04b05890115fe1ca411d8b7306a1004631e86e7136626dc59a86d109c2135c1da8053162627d4755892f099613244568a8700222ba482a83f12d29135e3b8960b21861c9c75f89388917057c7ed401188b602bc36d8243047e004423741d589161d3c857892f125a249c42f88711172441c81384d70eea4aac8618b2b076a142475081d502ee014c82a8b0915be3a4461d8af504aa0e4c17985048a134aac3a790af125a22e443887330a120ee458d4509876a1d3c0298b09074e14169d4835709bb19f4621831089af441c245874f16a22cdc2628d131d422c9c0bb828900a6415458a8aeb015e30ec5809111017e0fcc1ed8c57138d0a260bb86d107a60f541e683c11602135c58a83f3074e0bd41448f1489af54d40548aeb09630b342c1448b966a2dbcb6e8b4e88c32d647748b5a884f04149864053a6920eac02995ee882f2ccc8fc8b1087934e6c8c343a38f7a56348ed41f783ee1982199c8f715d50c865328a5f14c65b74537429396b62cdc7558b1483ab))) (q (ReplayFast.packedGroup 6 0x23c5b085e50bc21b443a783a10b6a17fc5a9403b8fc6023c2f285e114ce2d8c37387750f9a24e443f87fd13ea2c340628b1f04c60e8493c803b0cf22b8a062cb630eea03143dd8a670bc21b9c04785e50f9a24e43fe89f5161a24f446588650da2268494583ab07a217c457c8a531ec20ef43bf8b5d11ee2b8c1279238818b299c2f08b630dce023c2f287cd12721ff44fa8b0d21be26845a9860321a2446c91a878102ee2e441ca8f5d1679023e2f08a67011e2c7c1d080c51e0a2be2062ca67011e2c7c1d085e1018a2b8c0a08b630dce4d0a0a0c5e10fc6493c1e292b716c21e145ae82471691031633c8a67011e2c7c1d085e1161a1d5c06283c50bad0316586875714ce023c58f83a10bc2175c3f189dd256e2d840f98ba516b9023e04783ad018a2be408cc3c107c24f1416b40c58bc203145b1808f14ce43c449c87fd13ea17ca062c08f075a17841e190ad0fc64adc57c8b6126622d72047c5e114ce2b8c1d4808f16c60f0c3f192b716c22d743728cdd13de0b2c16681f318c62be2047ca6715c60ea42f0829f16c2023c57c80c5161a27d44978697165d03162f082cd047a299c1d485f103a20b44138885d0e46409c1de90c2811f299c9458b0d053e2d843e48ae313422cbc05787011b0e023c59e85e32ada359c0a0947503c2456a047c5e125161b9c0478b5323fa143c5a4408f8eba1784533928b161a27d449788ad015e24c441e88cb125a1d5c1e082a10dce0ea4368899f133626842d684cf191a05dc50981a90eea0bd40d5815505f6045c08c9413036e20fc4209165101e03142f7851f098e43f431d808f073214bc7f28cef0f324b2a047c6b50d66190404787f48c7714842958c54853f17843e48703053d17ce1d78b0c8a1f143c8c345e18bc22d8c3f28b5e8bc32d7c3f585e116be2d842f9837b163d17ce5b08a67075e2c343a983a70f8624bc49388ef204e18ec32245e196be17cc5718a6707522d843a791d3124e409c2f08645a1e22be22f0cae314ce0ea45b0874f23a624bc47785e1163e18ee36e90830dea09541e081dd05c211dc16095bb0d4e07cc33e891116b917ce3f58b5e8be30eac17e8c168bc32b8c533839d24f2221c49993288baf098c5d98b628ba74e6c3b281428a7b040c29e8144824b255c09245cb864a50da18fc31f0e9517260e193408b870684a8e453d8a9214f49d1445388a646322dfc10b24a116ee88691f0884f170421345b78c1a3f122d8c60b0c123ef2155c23d059a0aaa2cfc1fb15fd1676590817b14d1068e0d195408b075a9ca1d87b68ae70f640e190a72b3d15c65b3811b167d15361d0839f14ad152e9e390b08777089c1dd454388a24daa2a0c43108ce48844f44539a222489c16c83c124b65a2a138c6d923a6218413845258096469a291d1e92b39143e2878a2907de1e043ae8113288e477451487810eba044c4b2949f099a205c11281850bbd143e266944712ca58442ef450ba25a24142f291fa89f3125c9f4848c89af1e04ab94461802218ea206c3a120de0904b3a837911a6596a1f8c3bd0eea57aa1f7c7810eba13343a543eb8e9213ec84943bb8f5a4362093c2f7024d0e5e3ab9043074a4c22093c75707364c240934389903e4cea1b0c3a10a490d46128960686931d3ca0543318c2a004218dd443091e1be4ac14315ab06154a185c5ed16110b9e08b853a85a71b7c84742cf9466591401642c389b2080418a4299a7b211dc8a54293a8364ea2144c4292462435424786bd00e6248a11bc6e91e7508a63c08a492b19075671e818f9d163a3a0bad54d0aa90046316801082b30c845b4411d87f611a207cc8b90eaa2fda056d0f115f902563b182fd148901ee1f58414805f0e842da40118fce00bc008807b0bc2543404a80ad13b6492a056c011005e01ec2f08095015a54343f686190fde04740c78927204e03e422f848d0dc61c04a4b87ce815b54340568ac113b62a8a056cab90eaa2acc1fd87ed02b22b4a04ac01100f654342f080ad0be6156c2f085f32a1a02542f040ad802200bc03d87ed015a18641b7950d0bc21fbc0f085c50b8605d4277848d0df20d245364175823a03e40ba418f8f7e08a46164175aa1a12344ea86e300e61f349b389390a721ff432a87be815b1fb4008807b2a1a178401783fb15722acc56980ad158217cc9fa855b0f0e520c8fb87ef03c224b4a75818311724ea48f4853b152d02b60568ad282b357ec4f9411d8da21b5c557407b8bae00bc3f687ef00f629aa087d2f5071101ee532831b14d900be3f3802e80ef2d545ab824716b100be03d8011005e178430c810f09aa01da087c61900f60044017950d0bc21fb41fd810f023a05642478077278a170c1fa833082b31fbc2a6830b072d01dea86845f00ee584208ec5530775043e59b8b6f168a2d44056ce4b23ed01ee01785e10c3201ec2e181e080f701ec30c8011005e54342f0855b012b07842e2854280f7004430c87ed005e178403d8095026a1fbc29c8655015a42bc37383ef02ea24b43e7964d22fa5bc41b04095aa1a0fec5b787ef03c2152c16182990ec60bf4260853880f754342f081e10b8a15049b3402f8fda186400885d70a1a13e401787ef00f60e845918b25164e2c7495582cf163501ee3f7807b09c218140878927204e02540c78587026a430c1678528812b043c49390270316) (q (ReplayFast.packedGroup 6 0x1a2633e95508cf71d5c3f287e30fce29ac5368fb70ede0bd41ab892d10e222e418893a90ea2074433e955114c10b3e52e87e50fc629ac53686d10e9e1f04496892710e6417c093918f14b1049e3f3803b0fc629b43f28a6b13ba07cc093867914b5049e08d876f05f21b441ab8237024e0d3c2b69312800b001416744ab800a12aa062c0050189143e002850e85a300141684009800a002214fc005053d19c6002908888c300142304229800a08a20bac00502e9004600280108aab00142aa41e1800a07820e4c00503910256002809482df00140b7466d800a2b2a335c0051745199e002869c832300140c84665800a580a330c00510490b9600282e480270014009465d800a494a32cc00520ad195600295008ca300146db4645800a32fa311c0051bc1187600296ca8c3700143af4617800a285a2fcc005138117ce002931e8bdf0014b3345e1800a32322eec005283116de0028bfc8ac700142b145b1800a2f6a25ac005096916a6002861c8a4b00143d0418d800a0632258c00510f50f360028bb6878f0014503439d800a2b321b6c00514a90b8e0028a5285b7001489242ab800a2942107c005149107ae0028a46823f001417140b7800a290a04dc005147501fe0028a3480d300145194067800a28c2032c005145d018e0028918809f001484b402d800a00b2026c00500fd012e00289088033012c77e80188097397c73140498b6216dc7e0401f8eae46fc00f87e51665007e9e889270eae46fc3f19107225e1acc26289c716690076372867f06da5004383401b8daa0aaa002c049009e012c247804d003e252c00d801d0076264400289b100ca018c033806929ca180c69585c107420e9c1d4864513010136027804913be007c00e85de803f006c00e803b000a26c44c8804b12d602742d4849f130d0076025806500c6019c034801d0bc2539200ec04b0be6266400289b10dce006c4c891fd130d006e00d804b0bf1006e00f894b016e257404d81eb000a0194031804d003a006c03380691362262c08f8189133212fc1079081078e26a44b9863d0ef207ec66596372a6a27244bc420f809617744b5411f816e17ec446401f816e2574025801d0036007c4b581872715007e300804b003a006c00f80491e7902de02580b70c02374205bc0050fe1012e05b8623023e0b6c0258972823f047c032806700c601a410794e50dce02dc4cc898723fa14944c842db841e0194033806300d2539405b898720ca262c3aa89748097012c02780492db64182107c7e7016d047e00289b0816f001408f404b800a047c032806700c601a400e804b0036061c1e194e5000a26c48cf83b5041e41944c5404b87ae019400e804b0262186a025c4b11302019400e894b00960ec42f7813307420f4c16d850d2499012e30d83cd003a252c031801b016e12c46ee9357000a252c4c0896d073a012c30b811e881b05ec206404b809e012c2ad81d5132112c6002894b00ca018c00e801b00ce26c41e089730c3604c4a9a83ab016e25b417884b08c370f342f7c94b28fa21f22d4c04f00963d6480940058fde07ac00242db809a012c768400585b6467c002804f00921bcc22f849686b71e24ac640058fde0b6c2d4804f1296012c002835b0bca007400d8187135244043b886eb248625b22d4c7e500ca018c033806929c90b6e3f282db0b521fbc52742db9296012416d896d07524cac493902725da43c44c081dd12e50b6e4a5825f05b625cc87889390ffa4a244bc85ef2a6a257c4dc45a98fca252c032806300ce01a430d85a9076a1faca7289b921d21d3c1bd893921d626043fe86d9251219164b6953512f117be4bc869912d916a63f5804900960194033806300d21f94a7286051296013c00289b906f626042d493b115160e4a2d4c9b90c0a0194026804b00d226442d485eb0ada17bc753834b1f09186e30d89a88a4b18cc31185248c7741743e642db84960b6c37a91aa8bdf013c0258ff31d3614b47fd43c7878e17ba30dc04f009a1a2c89b45f98bee37422f9c5f51ba117beb6d917f2bb117862fc8dd08baf1ddca1545b5a3321f122a5c7eb14d513b63bc914e859f41140c2818308be17ec3dd86f30dba1b344fc875f04b2108c16792572a6512ae0889021030d001e003893508aa439c11587870df2566425584ed02ce01fc2a5848f019227322a5c4ab09da059c49a854b20ea439c115800b0d821d84047454b8f5e24d2255c935099a45bc26c874521ce1e1c37c959900e612ac2468a330402123435e8923091d12ae49a871b2261001e49a845521ce08ac3c386f92b321cbc2c684ab00fe123424780070d7a03244e687ad0e76196227cd0b309f10316062924c8a9352c43e142d78dda0b5a287c763103a1d2a263c42925690f869f6893487330e84a5891d686a309041cf8b9b06e50cc63bd8f3885f709ac48742d18ec60944168835085af1de40fd887485a3427492942cd87624a6492692c106c640e211bd3d323da3ca20f1c3a9046d002636f87bb0012078a14fc61b066109c623388b0836f143484c41a98e0240ba051c1850145050610e82210e1103162048350811f152c2a492708077023c533803b16c200040628b6306f62c7c9458af91c4e2cba062ca67011e00ec000939716c217844d080c5163e0f0c923928b17462b8c57c878311be2d72062c03b14ce) (ReplayFast.packedGroup 6 0x56c63f822d009a46cc0778c5d18b2010401893ab0106055cb6687f282b7088401a8157296650e46388c65044e4d744a640b787c6322c2218c9b089a17e405b815b19461f841168c8118fe49c40a8c0350c7a05440ab827f1149110e079816307c6322c64c805b0c8218f421e844329520134640820d046a08b40228ca318fe076c01a88f3116a21b402f880d110a035c0fe8c5918ba0a84a474443887a058c31f863d089e110c6518c9703b6549c4794039889603dc01c453d88720682113c64129f1076e31e878f0442110434341a18c7e1394201415d88a24dd20adc227016d055e2a38c97008e016c0a8843525a5055607080df1932320c113861682a318fc31e851f0a8e325c21a84148297084410a8c830bf2328a02dc15118ee053c635815518ca040c0ad8c8b02ba326c02d814b18a218fc31e94390a7a4db428f84e10a0e325caa38c9482a30f94645815702a231949cd8c6a8337076c63f41978336065c0d08dea8c7723ac52c462f830a12aa316c3c30cd518663b1934703ce188a2f7c1771ee90b4636482d08b6718bc00845958ff2524a2c5c7010a730eb429c455d8bee05949f944d389a60c143a542e786a60b9a138c43704e10c2e1858b0a8ab31534a378c448a9b17a401d454b878209545da4527a87249c450c926085131bdc3dc87870c0210a400390d522620a22292ce0f2929145651e8b208a170614292437b86f62c0a0cdceb30336380a256c1131a490df637c9632869f1d8c94c81ef28f608d414a42cfa26257e215cc72b0b6501260248f1b1e32181c78f425d8b1611820f8d10509b617bc171852482cb17dc003c429000d049e0b38616821f043c4939027024e29bc1be82b90cfa08042b2816514d2049c53782cf14d61b9c12e8a570db2043c493905f204e24b445c892f11961dd4b3d9383120629741da928b14b63ca4536877f03fe2f340f885e50eb600f47c486570b2a1af427f91c51ed10ae6100856502ca29a40938a6f059e29ac373825d14ae1b64087892720be24b445c892f11960ae43838a590eea59ec3c88a5d14da4a2c01e85952ba508060b28a69095a1a340938a6f021e249c813837d02ca29a425682cf14d6097452b810f124e417c813892d10e6049c53786fb29ee07cc10087752cf64e0c4818a5d076a17949458a5b286e0bd42858353069e04ec01e8f89230e376c35e83db0a4e4a3c292450b82ca29a465784ad824e29bc1678a6b021e249c813892d117229b4b1294530bca12b453185270bd6117c01d941514c215a44ec924b1e524a2c52d44ad824e29bc1678a6b021e249c8138a6d28a60ed40b28a69125a22e43c3924b0ce20a4c52d4165824e29bc1678a6b021e249c813892d21d20594536874f1495059628581650b1616140938a6f021e249c813912d2bee3da20b2c50b0f02049c537810f124e409c87483b5225a179449788ef125a12b452e87bd0ce2296c3ab875b260a12ec2ac855d175e103c90d816519fa5672285c12714de043c4939027225a298c0a0c5eb028112b60938a6f059e29ac373825d25c6295a167c12714de0b3c52c9353021d0b3e2858a69059e0b8435342cf8a1629a408789310ffe249c883892f115a049c5378499059e29942a584af007630742b284b3095a297c2ef91c725c249142348a63097629841fd913f21ce10a49c2851502c2364a167c127059d152e09384af1ed1142e0938a6f0dd61dc437a810f124e409c49788ef05c21fbc89690e90bca3da41da845f0a96154c285840f0cfa198cadd81f32bbd152e0938a6f021e249c81387ef225a3da4167c45f0f761fac97f8255249509760878927204e049c537837d024e29bc0878927204e152c52e83b9270629ac36f924b04ba092c3f482ce8a97043c4939027024e29bc1d690f1023229621bed0f114b1097612e8a6d024e29bc0878927204e43ec2a5425d824e29bc0878927204e1e2c3b496250f9a29ac37786df14b2097492542cf824e2a947b441f58c3218b4318862908c1043e31d803b03ea29acb078a61024e29bc16789451292297c93b91c314da1c8c3ab810f122e296c1ca8a6506ce0df45318c61230e43849cd92a50a990df62f5837c8c7759043f68e9f14d90e6e3dd941d29ce4714267874b014212aa167c12714de17940fa8a6b059e297c15b85f514c90b3e01d812714de17944a28949059e17ec5318a5f06fb525449e88cb0ee61b9c24f8f5f27b62b1c31d80df02ba087c2209122859f049c53785e514ca0adc52f41f594be1fac93b8a6c82831fb401d41278fca1f8c5358a6d0da21d3c3df82cf125a21cc0a081f514ba0e7c0938a5683eb050437f82cf072a1ee4a96928b244e42b40888a5b06fa0e949778a5682831f945358a590dd20e6c1e189310ffe24b445c892f119623bc36887e700761f8c536894512921dbcb178a69256e17940fa8a610ea245acb24860f0c22056c0a086810946448a0fac78307861f8c53682cf0cd6296c1d293a914ae19f40fa8688873724bc46587e514d61b443f187e7059e29741cd839f14b6295c0f78f9f0d12574c38342cf8d1619ec3ef83b5059e295c36c87e30786493c5368a5d14b21d3c17c8c328d171f9c01d82cf14ae1df43c2878314da298c534874f23a624b445c90c70cfe4c0233dc7e7007657c4958860114ca298c8798a5e859f0b3c923867b14b5))))) (q (q (q (ReplayFast.packedGroup 6 0x322c13f8c7e815705c444c809100721384436801718d618f407a84510c6a01342d5820d0f161a1c651816f014f46340234091802e31ac21c84370876326c64c8ca302e203d4229816f008f3204022c343191500e6445882d10aa22bc448889d006e005c63580430c8218fc31e803918ca03f405987f3008a316404180ab014e31740738413192e122423e8ca11932129430286072d82326a022c039111620b400b8c6b18ca02cc31f80371122010c32080fd0fe60114b0e8c70808b31940cc808b008900e64488037002e31ac02186410c7e00e407d81050fe6011c63840398072326c9dc8c9c80f7224400b8c6b0086190431f81010fe6011e0458085008b3174020d3c518b100e601b8169111604c401c8ca10c4a010201cc8551186005c635805b0a5600e42bb4041802e31ac021805b290a31cc0678c8300be087410b8c8b064a31fa01cc60502d2011a00bc05b18a2190431f8017192a00e40208ca1008a319408194390a3e024464b936d0aae153c64d843900f6100c44c885510a2230c2bb860719321114a16873506123d84106819a80f70114632810300f600e2048c039008a3194a1c851f0206005c64a863d239e227c42a88cf00f713849d94045807201046508163002e325402d863d262a147c022889f1186473c64b8547193610e427285770c0a011e30391ad1931011601c85bf18e203fc00b8c95006e190431f88550a7a326c2a38c97008e1fd4045808518ba024462c40418072058c00b8c950c7a051c9cd9315128e325c632851f193610cc03d82b5034100e663b939b18ca00e464d938d18e2064c087403980724e6c6328017192a016c21c84e50342215444588c3105a15dc9d0851f21fa31c201cd39b18ca005c64a863d007232640ad8041193610e430484e503423284448888b113a20b49d095c918e203ec87e93dd0a3e01ec64b4041a736319401c8c9902b6181400b8c9500b631440b38451216249c42a380fb192e15e4092401780823264093801718ee00e6306860b1936251c6504017824e18140228c712736319401c8c8318a2058c98a9251021a051465181510402322c427864b105231fc00b96bb18b1051698a851f02c6049c9cd8c65006600e464180411932038c31f863d043e10fc38281570d0a326c4798607113a328420a8147192d049e9cd8041193200e4641863d024e058c98a9251021a051446b884f0402328c10f843f0e0a1a12100cc6518a20544645821d089d05160939251021a008498a8163008a31c49cd8c6518a220a40a28ca302a2322c3258c7f002e06e6a948c5882a313642eb864b04c105164638127262a147c9cd8c65006600e464180411932038c02d821f087e055c64d96b3025318c464e4127808a31c49cd8c650072320c02d8c770326049c42296d0824f010464c863f11460524938851f0a8e53fc64b4045a736319401980391906010464c80e300b616fc8f5938d21fa31dc6458c9b0a3e183410e843d046a2324463885110da2654890822703b6325c0228c7f1946172464040418082326c0938c770c6a112c9358734824f4e6c632815b021d035641d8c9c80b311f462e40418aca010463b939b18ca056c100405182b606c2020c44b0072320c02d86410c7e058c39a85bf01ea0834638931524a24e6c28f802101f6043463280330082322c30e8a2d19463204220804500a2317406a808b20d90146320847d00b2325a020cc650042083431e8041194608c42298c7f19020c3c42482a1054a033462e404198ca008428f8c510c7e18f422081db11e623d444e884b082a089c64b8c7f0c9e2f7201cc041089600e4645805118ee058c39a84b1041a08b46518c7f024e326c0ed88f51096089c9cd8c64824f058c6288129028a20ac9aa4051808200e46458051287231940ad81511936049ca59820d045a31c463f938126ba089a0a8c041035632742b2801105d9014602080391916112c0948c9b00a21814176412981ee059c09384b1295208341168ca31902054463f4039846600e2028c0410896014428f81ab037208d42208129194508d62b2805b2d66004464e412998ca0b6c020805b18a2190402e8433192e11ec321864b18fe089c187884b02522104270917910220ab462e41b98aca0104225805105b6147c02d88c922d22144436884303b6328c11a8057037108d663282db035608d402a844f844e110e3258c7e80a3147c07b805b02c21994258804d2952322c651820d045a320463f815119361e3c220805103b50b6e02080f70896056c63281610cca520c2588c8b09c2141c6518c9b03b614442bf415b833e064c05bcc59114e31c2020c0b718ee056c020851f05b64e6c632819f032631649468c7085b731dc64c8c9b0c1a10f40708235993631dc02d8c9d00222314b594149993a042e008803a808302dc63b8c9902b6326c30680e100b6190431f943918ca00cc16d8c5d0082052407d810b18e2064c045823485b750e463280b718ee32640ad8c9b087a03841f18c8b029200cc013810b276e31c46408193008a084ca8242358fe620fc0d9415b816e31dc1f18c8b1932016c62886410c7e059c226815b194608d414182db18ba03bc0208c590062020c22194b3028a50e407d93cd18ca21f42ca84e10b4d110e31f851f0a8e325c9bc882129fd056e0b380e100b6190431f8221087e) (q (ReplayFast.packedGroup 6 0x54a462c808300f5017e00b8c6b01fa10f4295860728ee15f4094964880bb326430685650356052202cc01718d614b42448c9680a318fc31e852d082900e60068c95006f143464e400d8c7e00e40068c9b087214f4200840318ca138464e80371932119c62c909901fe31da01bc039001a326c29e8c65006e05a431f84390806327427080110bc501163048ca0806f00e40068c9b0a7a319431f84390806138464e81b518ee005c635936718e2040431e8269192e11f423c8c5d194214ac419400d807218fc0068c99006e31dc31a8045080613842f18c9c808b00dc0488c76806f003464c80370c4e327201bc04518ca003464c815b08a2005c6358037191605cc3d99392806f016462c80d9001a326400b8c6b008a319407e803700a210bc64b847d18ba0ff493e4059808a31940068c9902b6114401b805b114e5164638805900a210bc64b847d27e2317202cc6f318a2037c0698c8318ba1c6423b80c280a3056c00b8c6b0086016c20284f11905003601c8037002e31ac021805b0c7e18f421b840108ce327462c80511916015463b80e1001a1e2c3d78ca30442209a006c0390c7e4cd42708437080232742338c5900aa31dc0288c8b006e005c635804300b60034638928d26c2320c924821d0c0a5272006c0390c7e4cd42708437080201146328c9d08ce316402a8c7701c20144645801718d6064c02c85a10c0a50fc1aa800c80b3064c00b8c6b01c218fc31e851f0cd245dc64b860b0a7e328202ac0ed04d9014631f8039086e10042338c59193a014463b80ed0c56449a028c1730c7e00e499a8c9d09c2014465184550f6a5b92028c0e102e618fc01c84370802119c62c804518ca4cd464e84e1006e005c635804300b618f433e80510f16209c1068215043e086c6408c8318fe03bc40a857280a3005c63580fd0086190431f93c518ba014405c80810fea206483540518c524922022c039006e016c628863f02da0114651843b0802100c270805118ee015464580591932119c0708c5902664c945068d33004e00840dd8309064a097c05c84f318fe280c03a8787040e320202cc01718d6010c02d863d0392320c10f80df00be22d402bc6870f16150a02ac045194608840288c770c7e00e421d840309c210040b68037002e31ac0218c510c82360c0998a0d18e203ec02a8c9908ce220c62c87f5278a022c62e405588a218cc2d187810b55014631f8039008a328c21d840309c210040b6909925e631642338c99193a18d49c5815c808b05b401c8c510c7e011420184e100a23264506863f0072100c270879d0a8501460288c970c7e00e4022840309c210040b68c5108ce31649b38c71278a283462e8eb92121014631f8039008a100c270816d18a24d64506404580ba10dc2178c99192e01640b684b11906115400b8c6b00aa190431e80f118b2011464082a5071207f2022c66f09661ebc33a4039912221548b28841007231dc022842d00ae10e421b843b19363264651805118ca019407580f118ba53c462c4065802e31ac0b680558be6029a022c03918ee005c63580ab19360154632816d00ca037c07081551906326464081c90089019602a8c65006e222c0558c9b002e31ac021805b00be0194641821d0422087c10b8c8b1902328c63f87b505220c942104065802e31ac021805b111600dc02f820d0156326c02a8c6502da185c64c80ab19360154632816d007231dc44a88131122227401b8065192e02cc0778c5909d231c4071d4df1939019631f863d0825015601b888b007231dc0558c9b10aa2104448882f113a005c635804300b6190431f863d01fa1fcc040890d0a3e015402f810b00ca3174641808318b203bc0868c8b031a111c071410d802e31ac10c8213068231fc64090a51925015601c8c77111620b444c8851002e31ac02a80df01b203846418c591932056c0e4812319160c24113827b18fd042e00b8c6b121a147c021805b00be0194641810b19260acc63881930361042e074801718d60d041a58c8b19020ac414887ad1946086c63f406598a20874108821f042e322c6408ca318fe4d3c0e186492a3e387418c80650e9502ae01c8c77111620b400b8c6b0aca02ac63280fd09ca57240ad8c99193a03fe306810a815718f400b8c6b112222740928c97006e222c01c8c77015631c444c886d10a2010c02d80ff00e605ac64581db1946043402f82190426087463f8c811906070c33782af0682324a092c52d239d0436320805501be03646418c590302267412f81d918fd03fe01b8891007231dc0558c7110aa230c07f84e1021a316464e8093020a31dc00b8c6b00b64d4464c860d0aee14ac4298ca0821b00e463b8565193a00440868ca10c1200ea086c039006e31dc44880ab18e245942138103a9e2317207fd36718e102ae417801718d6010c320863f24da04046fc852d0fe6328464b808b00f7122462e4039806e024401c84e10156326c2728c6502d24d9c03d8c708157024444a88131116224401b801718d6010c02d86410c7e02ac64c80ff019e03cc07380ed00be320c62e8c590296087410b9369010632046458c7f04be1fcc2e580fd18c903fe0558c9902e20244448889d006e18fc31e80b301c7104c64b40b39116226400b8c6b0086016c31e8447102a083402f80d701c631746418283295206341168ca31902) (ReplayFast.packedGroup 6 0xe477740419de63b5c77c9517043e45ea01bc2b1019a008c9db400b8052011477980410066377400583231dba0cac76182190612341475d80d92736396c0a7804300620d0477682bd008e008c01381bf019a01cc07481331a7e138413380370a3a3bd4425850711063bba023c0291de63aec6828031276e480c69f8ef92a2e099c21f968e808b010401480331bba002c1918edd2736396c075847d06823bb415e80cd0046082c90c9656808300a40198ddd00160c8c76e939b1d31002e01480332736396c005802123c63b744048033001600840988079004601c4101400b8052341475d80d900664e6c72d80310016478c09881371dba01cc0b684e1019a3bd40208213043a3b2c1588ed6808300dc779848108fa3bdc7788609051500de0a78043087a183414583371de214ac2448ef6801700a40208eef001612047798ebb006e3bd4306843d006603ec9cd8e5b09123bc4296813909c251da020c029001612047798ebb006e3bd430680331a0a03649cd8e5b091200e6778852d0a8100de014800b1bba31d401988fb0c3e1e6404b400b806603ec0148d051d7603649cd8ef7007200a401993250a0e3bbc6ee8c7511f603ec9cd8e5b1d76053c0218d0500621e6400580370c0a182c779847d2d6e3bc428f842f035900de7778d05006200ec31982711de5002e6ee8033005231d447d8799264a141c777816d1a0a08340058ef308ce2cd4582835d006d00e677b8e5b1d76053c77a86090a5645840444029805238a41eb802980664e6c014403787b65462014c02907b600a41ef80392a320d046374029806600dc9cd8028806f0f946ee40299f1e00dc014819d06823f3a01cccf1032a39a201bccf1033a3a32019c27900660f7c7648da9033a336a019cdf31a0a045c05281a51d920f7c13c402999e235641a08d46804b0f741f3887c802f3e1475383431f89003631f8641002e31ac0148c6501fa00cc021800d193600dc04488310fea010431e8269192e11f462e8045011602da006c041004a31740068c97002e31ac0148c650c7e18f42408ca10a6210644478839121900960128c59002e31ac0148c6501fa00cc0218038801b003406a8c94808b005c635802918ca03f40198041008611f462e803981a2020c0534025801a3254055800d192a0104661802526a20102014c00d192a0104225803902da141c0228c5901e2330c02680292976531c0329298808b01140068c950072141c0208047194610d49b88c96808f003464a80390a0e05b401980410896005c63580430c8218fc03280eb18ba020c023881b0fee03ec099404780aa0102022c045007200cc0068c950082112c00b8c6b0086016c0279165008e320c06d880510da0144651806500ab03ac0814051808a003464a80390a0e05b4020863d00ad011e01c816d001a3254020844b002e31ac0e480f72952011a027c045007200cc020800d192a005c635804300b618f447987fb01b2036c63b8c830c6a17e49f78ca30f161a1a022c00d192a00e40b68041041a185c641821f042e110c65140398082003464a801718d6016c64d8037007232743d49499192e00a42198051276622744478c77118220e49368c710022176cb5985c1008900de020801700aa31aa019c00d192a00cc6328037009d0156295852d194211e464b404f801a3254020803318ca00d463f803118b2015464d80f10c7a268c225801718d6543450a8a750c96325c0279385194614b46458caf0f1e290202ac0f1089605b42838a15009901060068c9518a218f402c8c9b089a010401989a318ca05b42838a0d0efe1e1c2d340419932015463b80e1001a325400b8c6b00b618fc03d8c5900be3284305804118ca03f40cf90a30366138441f889d25920242020c05d0081017e02c8c9b00be185464e405f8082016464d800d192a327427f94df0b82319402f91b10b41017e02c8c9b1932005c635851f0a7e017c64b407b808201ec072936080f7010464c801718d6317402e8c6501fa01ec0418c59193a016464d8c99001a325400b8c6b09fe4d84a868c9700be14c428f8ca10c2a418a02ec05901c6326a020cc99002e31ac638810100823174045807a808331c40208081010a4f0c62c404180aa31dc00b8c6b0202010c02d86410c7e1fd44208041032a427a02ac00d192a016464d844d1932005c635804300b6190431f817100ba31c4080805518b200c406e80850fea1fcc41180c318ba039c026820d0166200c632843126c63e3464b40c3802e31ac080807a816718fc320801718d60174638810100aa31640188043010a1fd464c80dd001a325402c8c9b089a016c03a820d1006019421f8ca280ab016464d80551939017602c8c9b001a325402e80ab89fe327202ec00d192a016464d844d002e31ac02e851f2476188465085310121017600b8c6b001a325402c8c9b00ba319464c805f0123543464b405f8c7e18f4987405d8a0e4bca02cc05d18ee32640068c95002e31ac021805b0c8218fc02f8c65193a5b1c28681b7276631c462c80fb006202143fa807b1062317409f801718d614ac02c8ca080f7035c00b8c6b0086029a02fc01718d6010c01980fd00be328403d805918ba035c04880a78c8218fc74940918102020c0dc407b80be328400b8c6b01fa00cc21e80430c8218fc31e890d0cd220c464b87f50102))) (q (ReplayFast.packedGroup 6 0x27d4496875702422dbc0698b2507864adc5b39295097618f40808b61169e02742f385210a5e2d64b08818521fa02f44a88cee81a71ee4368810116c21c0c1cc8aff249e1bfc3a08785169e179c5ac961108be05dc97780d280cf04845b7810f0da2048c5bb892720be019c1d883ab15d22c941208399205a2bfc0bb968d0409019e0808b61021e04845b7812316ee24bc477892d0da21c0c0938b2505f20e6457f924f078a1d9c3c1878516ce2d3c04e83130dca56bc2f3818f16862d64331831d03ca07cc033812528be352a093c12302022d84923928b078657cc5748aff256e1e140f18b6722860274303859f1edd048e1d483a12c710486080870321f1040638181f50fce2dbc37386050da2043c080874d0e4e1c8c39287570eaa2c4c5a1812116b22cd422d91fd169e4374266872f0a260fec09190c3076a049497d88a9220e23fc959823b24562c92092c0a512a20ec4370834e8247116c368893d127222b486f87fd08de54540ce8b76824304043aa90651685040608787e70da207d45b78125024e0eac589810116b217d409181e1169e060c8329047168604dc25d812118ce3552093c1250fce2dbc093928b2d2a5732093c7e7024a04d408786d103ea2dbc3738b1302020e9c5ac8bb3282601fc1da85e5285e435c03d4125821e1f9c5b78b25074258aa091c10f0fce2dbc1848101020a2d62086c45d0059042e1428daa820b07d4824406d8f861f1439387290d5601b41bc4103835e36c2069cb6b16262ba436880d2814f043405340dda7364e9429340c58ec60c7a033cd1d17760c041f180c513c501362fb842902ca57b42ad93bd08c100fe3f2804d0fd60bf4945870f0e3600fc1eb83e5247a426c9498c4b065e096c97980dd0cd61eb43c484250ced00fe3f787e5009a019c00985df007e508c3f280670fde013400987150e1e040c0f085c524c9040e94582fd007e0cbc3d687e5009a1fac1718d9506b500fe3f280670fde013400987150e360bf401f83d306c6426c949942f0bbe186c2f1810b0cc20cd2026c2fd009a0e4408180670f7a45b4082404d8e3e1fbc1278f97009a0e1c82285df1c5e043a026c103024612d435f81250e36049c203844b0099049e3b183250ca504968d694228247040c03a96c5270d043655e8d9f054636b2085c4091f21040e1b287eb00ce0bf43de8c4b065e058409781690256040c0e28105a5fe13f47d34103895e1c5438d870f00f201a41698f912a1a156c08a810e80cf114417e8067212605cc19a822f0099028620483f880cf11440b68067009b12cc026406785fa05b43f587630f7a019c365825b04b202842a1812d0a0e1952050c4510a8a4dfa033c2fd072204143de8363065e4bfc0ef80a100ce0622080cb130202040c59285ad031604341d981f506c1040e0868ae92512249c8138757242e2d3c496892f074e1f242d6813505ea43c40858aff0782244c09186ad0dd6488c08141238db21d5c90b8b4f0bee048c16583e705c22dac2bd849908c216242c681ea82471c0412a83c111de2d3c4d989b703520b0406581f3041e016c5b3863d260a244422c84cb099216bc21a84110d72227c121823f0fe904369448927204e16b408690f10b162bfa086c3a701a22c92085d217100248d45a7912d02072d0c3978b6682032c4c3e4854d00021d5c1d39289242e20048968927169e2d9c02d84bb026a487a07fc4cd143903f643880fb9872043a07bcf5b021d03be1d4810e81d324b449d903481cb22dc44d9027125a40d2071c203214e40ba06cc24f01b2587464740d987ae0e3a04dcea91f0e0d0c7e3404181b22cda012d5e7248100562b88b2080231fbc01d83e70fd61fbc08a82e900220f7413e871f05de57e4a84816d1bba026c0208d82802300443f785de80230f9c3f580df05c200445f787110e3e510a008cd99004a00541f39455002200ec3f580df05d212a438f83dd1c21005600a80e328720f9c17082e907ba0f8c1ea95090aa20eec24140e38fd60f9c06f801503ea038c01d8c9109f6177c097809b050e04b417082ef07ce2b242ea85550b624e6c3658465005a41cc2ad81cf08e60c9402483d50905038e28183ed180e5ad200aca2907ce537c008803b07ce537c00881050fd6037c17082e907ba0f8c388871d0e2e1c7c70888590952005417e832f0c32178a00ac859039a005436640df853e045206ec1c52cb200b432e81052bdd036e5418b6c81b32cac2f68b2c81af0f34ac640d595d62b842f68ade81a7090418640d187720be43ba847081871dcc5d340b78fce00ea059cced1ac214b46ad40ab81be1012053cf7b1f420a946dc409189b60fe2045c74903e102260cb8e00810b28a4b0c408385362832020c761008102063a995a480f7019c285407180560df2032c77903ed017e16e854a80bb1ef4269405b800e4fca02cc6270b65015e49a90e7045610a400386f9092e0af4101878721aa01cca514035806a0ffa02ac6df05c901461d08dbc809f1dbc4da40479e2a39841a18efe808b16642cd804c8083102c33393468073374c60d8341067e373a01bce851ce900c6602810e805356ec3f8400ba78a002c1eb80290066002c0188ecb2736396c1a58eec8063039c01b80e7290a3414b6f80312736396c0738169290a3b5c06d86391de618140218153087a01048c6892b0892) (q (ReplayFast.packedGroup 6 0x1df43eb83dd0046006400b860b1d02530450d913100ea422c01c401782a6056c0538017013a2bf20adc153292247bc03982c72116392403ac10f02a6067c54a40238412082c03e80750056008c48980cd0856171424b41518f061d0c91383c307161b2c36286bf0f0a0e343f2877d0e821cdc0a8815b091a42cc20d8ec082b7495cb52849721663b020a9c56d004a11d20a8c38b071a186c2ef412987864b7205bc129016d052e1d480af1a9504a63c1877d0f0a1d0c1e192dd0fca04a45d08b9d173e1d3c368867f26622de4ae3928b072a2e0c0e087c082531e0c3c28b4b0252043c995892f11961e140a5867f02fe2caa0a5c14b0c7a043c3be87e5265624bc477885f07521b641e187830f0a1d0c39b8bcf047a1bb48af86b90cfa115c0a881d1207a2caa0a8c6050ca6195c35d86bf0716025c27c414b82521f943a183c30f0a1bfc12a95c707ba0b040f989ef169904a63be8785169d0136094804c810f17a404341218e9e42bc60995cc81eb19e494c8cd315dd03ce00987b6818303047528dc71d510306060901b0a62403a060cdc7202102f694d952b071e0e34362825b060a2fd2058c399021d0226060863720c6140c16387a50f32414c07680f5011202c45f287e30736456a044c089016318dc06082c70f5e1e647c58082811318dc06080ed01ea418c28184f7058e1ebc3d987a50f3203cc3f183df073616ec0208fc7203e405c7f68ef71ace3eb438280b080f7043c28b8dde80270d9c1ed87bb0f361e9c3d987b10fd60f4c1f283e30fc61fb41b5807b2436048400985c10b7a50940a88089251e415405e410995ea2bcc580895915f902f605e814a81130dac3dd921b0242004c0a891970112043a071cb1b1a562c8a044c5c1049a1a3c044810926a21f6c3828dee80f71eec1b587a724361ecc3cd934d00f6133c3f683e50f661f8c2f1801280f70f943d987ed0fc61e6c3dd836b0f4e486c9a6801307a65094071855f02a60784a17807b0576178a071c7bb284a1e6c3d3836907c60f4c025815b01921eec15f81cb01c6117c010830682b7012c3dd942507ca1ecc3f687e30f360dac3d3921b269a004c1b483e30fd61ec40ad81c7241a1eb4a9794c502ba123c22f94812a864f3a0aed49101d6550c93a848c82b71eeca1283e50f661fb43f1879b06d61e9c90d934d00261fac2af815b02a6178c1b483d3285e080c94794890f661e6c3dd836b0f4e486c9a687ed07c60f9428c822503aa05749f48e11007505760818af482a7054c8cb84ab03ca173a0adc7b102b641f44ff415b87c607840ad945f114e4f147ef415b991e055e254810e82ab4e242568a0a82a71eec26d919082a31eec544414fac2a1704708414b90fa043a0a4d111116627fa0a3c59d16a905161e28a76827f00947a14139962a0e94575413787ce029c1e5879f01b212a2099cae7075e2c42098c3d3032104ae1d78aea8253157487384290bee0b0a093cb5b01a3034458e4125894e46e2091c1fb164104862fd95a882371dfc038410184d619ca069d02724c6202a013c8b910e24ea4a6b80808043009c010811300c502d6591811b168100ce381803316b602d483287f0816b00945a28ebd021e1d3c36887bf125a22e4438889b125e23bc61c8b150ec60bf49458b012c5e2da42608b510a660b9ca6e4067874e043a019c0250e9e1b443df8927204e514c49688b910e224bc42f88ad021e00cc03384dd2516292c5858b55074e30e49d486fb01022cec33e853903a23e545708b2d07f602bc50095450e0a11aa033c0250e9e1b443df8927204e58942f29453076a17843de810f125a22e4438889b125e22b409a845f00ce43f405a928b01a62c241ab82f527520e9c61c83110cfa2ce40e88d451f2a41945958adf07f600ec24f8b9881a722e43a785eb007641940808f2905ea148429580d2820322e43a78b07097a537419c8341122a034e0fa8c6c816b43c457a85eb0076419457980b50a6653741738aec80cf04145ef4033804a1d3c36887bf124e409cb129453125a22e445e889b00ce00cc51e81e88067117c08785e5026a00940bc85eb007641941af9685016a14cc2b484bd29ba1c041bd8117068214dc2079061091a4f14064805900660c9c1bf4067acf22c72012c101021e0094000809700ce1f643ef80d3164a57bc1e3958d0cd60a9a069c12115d2043c01280670fbe1f642f2840d01a50486080810f004a000403387df0da248f459283990cf22bfa069d5f116b1019e0808bde804b043c368802500ce2dbc09a90fb010e24e43ab87fd1626475c9958b25075e2ba2033c10f00ce2ba4995892f10be0ea40698aff182a2cd2069c10f00ce2ba4995892720be24bc1d48025249e1d9c3c1878516ce2d3c31e86e501a62c4c9458b2505f20904206954f146e40b45ac84570bde2d0a069d24f0f062d9c3728785169e0f14087810116c2019c574932b125a226c49788cb115a0ea401286d1061225c45a18b3512a202fc24f8ac702fe11b42358d671aa60b2c33e845707f647341d9838318323e52033c7b9004a043c36880670dfe0f1416c89c3049630649e2952525dd019e57f8399164a491c1e183ad24822c4c95b90c1074e2d9c2cf8f72804b04845b7810f00ce034c59283c302460eb437e8024824704845b7810f00ce034c59283c32a06019c58982f5021e) (ReplayFast.packedGroup 6 0x2642c3802101321f6c0828a3d16ca41143dd87810eba243c2c29187102e03cc90d82f30276472c207867d22620b5c19490d317c502668228021020a13543f887810eba243c96580888043412408285fd0f0a493c22f90450dfa00844f0916d12aa44c42494021a7ee040c08287e316d641140bb86fd08be00ec2fe81750e9e1e1492784850f76159428080ff00420bcc255808501321b3c24987bf0932249c498905f0ffe183c27788bf074218ea081c1050bfa1f8c0818177180d040e61693f7003230342fe8785249e2f241db824513122ad2060c8b71136202c49680c081a703a40698915124e030200cc1030032044e0a88b6c82071d54591810312721ff49578ae7075e105c087410380322db40818775266e2d5c30281130eaa0394591912d015a2d949458b11021e28f44b88b4c822713bc0164089860a1e0426a85fb140a4164112829c8033040c302875509c226bc4d587e316d60064b24876f0786022402495030bca2d5c5a691c1226a451c471891d0249040e087803b09c2040c3f68018820700ec3f6803b0fce1d545b580ed2dea2c42076cb6d251602b449c87fd2d12039e1d78ae681b70eb408c40a38c02015a028c051021d0046008810e800f456c003961e8113005c958407388464ec202ecb27162a2bac3ab815c806b2d945b6912d12721ff497a8b32805b15645b64003821e0f5c00186372642017426780db0bfe00b447e875d1f1605c40de80ed01ce46b404483e70f321ebc1ef890f1aba00d48db8a4d0226146c5538307155601ca01ac2bf006a1254550403595de45641d08ab0800718dc990805d01b617fc01688fd1f1649c40b881bd01da039c93591ad01120f9c1f283d707be133c22f87990fd61ebc48791f503961be4acf82032daa109406382c5289a143c13584ab258a158c0a480031a4213fc7188ab11d9a00d438287da80bb18dc47e91b101b500b606d863711fa46c431b926b11fa4c8406d8171037a032407380ed005a082422f85ff099e028c24386f300ba06143cc890f014212aa02ec3e5011214ec081805c814718dc99080db0bfe117c93588fd0eba05c40de80c901ce03b4016820907ca022429d91ad09222a9c2e080a302070f94044853b0c6e0f9c1eb905507be00ec254810302cd028e3f5805d96ca2bf45998b6d16220ef4483402d8eba1dfc038805d0fc6180c22f890f0606028c01640db8c6e23f4990875d02e206f4076926b235a02240b087e301b6456c08d877f0df201740eb8162823705c48d681bd01ce123c47e93210eba02242ef8aa681b7039c24783e70936032493883e5011214ec3f186370636046ca53803b01b6059c09b8169166e2da424f81fb27ce3d920b4c5eb16560ef458489071695059e580852515e9036e06d813715f90596317836c82c305c431b81bd01ce46b40b0954d0636062a0b0c63711fa05c40de80ed01121f8c0b0915b02c7177c8ce41618c6e0794990410d81960432098cd811cde0a9473d409385aa54d491e809325be04c20aec39f2b21050e057810e81bb0e7c6a88361015e2cb2064c2df019206a202bc60500b610a40038057099a13642ad81430bb2494416740598b0217dc8c3805904ba18c40ae405980b203720aec9650c4a0f220adc9f516ee4cac58a83a115d60ebc59341558f7a1d8c17e83ef01fe00ca0a8ce33021d04a628b810e821744b404fc9390ffa4a24087408f8f861f14391903280f705ecb1f806da15601b2039c073209a1d1c3b1810f0e860f5c0aa84ff0bc501ce82687470ec6023c18082ff06ce0cb43d7807307ce5b04935809f01ce193403d82bf25a2393412b9431005901ce3f58072813f0f9cb60926b01ce3e44a26807a80e70d9c19681ef07d254240878367065a07bc5ea91450a2e01cc189815c80e70d9c19681ef021e4134180887d030e02643a187630e8e05540c585c10a2e1f8c3f6914504c61f6c04f83e903da0bfc502807302a20bc465785831c2211ec16440738ec605441b3832d0f021edc32591a50d3e0bfc657858303da07bc3f6810f00e6174c999812900e6042c1f380e7057e01ea085c3e902aa07ac085823882a30d9c19681ed0fda1e0408785850b1e16443d7815102b60fa40f5810b092a45120aec3411fc9056e19681ef07ce5b0c28b85e3020d01ee3d6807a82a31d8c094c3d70bc60552075c02d025a197202ad299249a07bc4f1869b0812094402a865881af17b406140c18e4a4a0a05bc8cb11de1c0c37e95a10c020a24590801d8ed6007205ad3fb238501262ff8048814f47342e8409d8786005c00092b080fb17fcb50962c80ef035c26f95ee80eb005caf94049802e158201cd0df0ffa42da017c02f021d00de5958f2d160900ae0128b6a80470e840874019816a2daa00bc7e700760f0c05b87830efa1e143a080170fb21f9400c90fd21ae49544898023287600ac2f380768057246c7fe4023806e081c03e93990856030200cc3c30fca005c3a180b70f061df43c292fd071a4a6c10583df07b6043c01b8153273649c47238f40802f1f641e180170bc2177a00bc15107560f0c3f280b70f061df43c2838307be0f6c00b86ff07ba0b141608c190032008c9cc820700560c544894023809248bc012824706ae2c3a00cc47701d613e47118f950bc5005e0a8878521fa0f7c1d583c30fca1d0c09480b70f06)))) (q (q (ReplayFast.packedGroup 6 0xed494d911f029201d62ef800a80d32d5449a84290cfa4ea495a8b58803f00ec018810f2512249c81390f1125a00f403b87bd254e43a489684bb076a17942a68075122609540648701003e1e040798baf060a2814034841d13f2177c0508f4903ae002a00fd289124e409c878912d00ea43a41da865b125a21c43e4801f2d2600440b78c39286e5a9c0b98b3a80ef1dd41d6803d00621d5c03b810f074e565407980010bbe3fb203bc03d006200ec06d8075013e43c201ec0310eae043c1d39289124e409c01e80db0eea43c408180738082565201ec0310076043c9448927204e24b445c83a70eae1dd48788073007a565422f80ad01e6001408c96951ea62bd201ec03b0062043c9448927204e43c42f5803d15ea0104002403d8076117c2f28031021e4a244968073007a4a9c25d85cd0cb603241da85e1030a1c0405c89f904aa1f2c2f58775125e232c47787c9015a007c2f18077244e31841ee8b2b02e252e49ed94372dd101de22f85e1030a060c181838102ca0224940840916562b7c0a58e650ca900f61da85e50bc2061422f89f9030617ac3e480ad003e00f45a5807718c100f601e877f256a1a3417d4073807600c40879289124e409c87887750eae1f44ae690e90bd6117c03980ad13f101ceb288afa806300ec0658aed00e600c40ba8b0b21e224e43fe893d119622b4377839502ae093c3708b0524ee2c4c09d849f158e4f6c165867d01be2e220bac0cb00761f2427189fd160900c60188072819701cc0188073021e036c25440738076032c589807302a22c0a039c77502ea03cc37380db15ae460c5858d2b0b4a2c242f28c6100e605920bacaed160a4d4c97a40cb86f6043c9818927204e43c4576817507ba06a406583c104aa1e2c000874f0f922f7c582817b072605dc0c08183161615348ef4181831202b4552417b86060c141c08069239a002a0bad303124e409c8788aed0f161f241df865082d70fec0b5408d85ee02341bc40df814a323a03fc07f03c2037c08741058cfa0582051c1052bed01063818040806b1c0c01a40938e06028a02bc70300ad0066049801882e720d400c41538e06054a02ac0550031038e38180e282131c0c084403f807e006206fc0df003105c638184f88013002400c4005800a00620b7d11500310046008801882db0a6400c416b9b8a006208ac115003105a63818a9082c729c400c4161862e00620a4c1dd0031050697f80188277446400c41378e0613d2099c9d700310496af1801882371a9c00c4119a1060062089d3d90031040e880801882032fe400c40f7a3520062079c7eb003103b637a801881cf1bcc00c40c38de2006205ec6df003102b636e801881431c0c25c409d8fca006204cc7ef00310256390801881231d3c3ab8b12808300640208091013a026404a80a10bca133402d803b079e24bc4658afb15e205fc33e867f004a1d843c0858501e5028603a8bd28133006402080990121027600c80410122025404c95f715ed026604a810515ed02562f4854d012a2bc45798755215e249c813892d10e22964a9081770fda0094a2983b52bde30e4576409592de147c270872f15e2016457d8321004901de1c080888083005c5808af50282005c04a85ad00ee010204ac019002e00ca048c017160101de2d6807722b61d3c015407796024f9457a40758bd22bda00fc5e90065005e087801f002e56341e18075020619c403b406d8e860402028c4d10141012e37b907680571fbc015404988c60242021c043035900860628a7e803f1f9c3f1809c8033007c3f3801f0fda07d40898b2316da00645a080210b5a01245a685810e5e2d940258b11245e0bd404c8afd0e0214e45738397022e4e92025c01f0fda2dac3a78113164603b40874049803e1fb45b5874f16da485c01040358b0a1d749fc9540805b17a49438039124e24e488382b90f99007e00f80210b5a00d40169503076a17943c2924f07861f8c57e8b2316d609143a780f6806b008401d8049007224e400f80350f86249c883804b16da24fc89690d1076a2d940bb87db003e1e1c00c8b41099a016c04a810f098e0002025c04b2cc22c8a025c0210f86249c8838050809300ec00f80351efe249c0248b6d0096008c591404b80322d040818067162101261ca8021220e409c868893f225a05dc1b883b516ca02f4591403580322d0400f80210e9e1d5c5b58b110b0a0d9c3f18caf16662db45ff8b64803f2d3401d801f021e2c8c01091f3074200d200fc02100762d342f3810f003e2db446880c30eae0ea4099401f969a00ec01085e700322d04081801f162100d60369466804304640258b57099e00d45b5874f00420124056810f01ce1efc49688b9169a2c8c7a982f907420e64b1685ff16222bf40bb924f2b221d0c3c182cd15cd02b602480350b0d012608c803516d61d3c01080e700921efc49689271172409c5a68b6d1ea602b49458b10809301245ab40e781ce00ea08cc6d71665040e00b862c81cf2d5c832804b80322d0201acb5702060dbc27780191682133c3f18b6d021e00d4945958d15fa1dfc1de850912721ff499580e6806b2c4400c8b41021e0e9c3f18b6d06de13bc01a9289124e409c05681ff0192107c0258045195d040e3f18113164503fe07a8e3b16410266878893b10e60a34781402196ae00645a085fb0042) (q (ReplayFast.packedGroup 6 0x245a2812f07d6140c08783a302b61dfc4978b6911de07ec2768e790a5a3e12004c7552c1e22ec98c40078fc600243c086d10ec6001459387bd05fa4a2c1d583d10ce20aac973957316024b7c9cd83b507aa05dc5a28b5b2bfe27b42f2800710c6323c1998b6880130014004801f0eaa583c49687e316b60be425f9295098e2da200fc7e3001200145ad8b4505f200d4266810f2abe19f40ad83a1125e249c477910720be4a441bc85e50d621adc02d88170b722da4207872b0cbd002601d80050fc600245a28035021e19f40ad892f119628f45b4817f166d00263b184d705e61f8c00287552c1e249c82f904502ee0574575867911d62c02002c1510076002400f8023005a00c41d587c901e6001402a4031821e1f2494585ad02aa059c267958d00661dfc2f883d106ce0eac17e910521e224f449c88ef0ffa4cac1d781e715ca03ac31184ed081e0122016c023003e16b4004803b0f9200b4019810f006200d433e810f0b5a1f2401980ff162e145c97a90cb27b500c601e80e2805b03cc01d8009003e1d8c592802d021e2c5c3a787bb238625d4497892712622bbc813883d08be28f48228113164205dc56c8517225a02b40578aa5034e08ec3058dfa805b2c9401d8b1b0ada17ac3a780110012007c3ba897b12fe03a447080390c1e22e43088b2109321e443ca895b03560384061867d087e088404a81630202448c3678517022a4ba41f880a70682538487e8e7c80470024011802d00620ebc0778adc806300ec004928b0f921d5401880612c520422030c0f30062007c00483950f92015601f80112516046c1ad91430116079c5684031803e002417e85ad0ec61f2426b8033000900b6011801f001200ec58c802d0eaa0c240188b1b0a2a00e689689390ffa4abc07a8ad880631dd43aa80e9117a039447090f713d6414498c813d01c2170a011c775003e00ec0118b190eaa4b6c4968927117a409c018912d0fa22c8451e8b1b21ee12f41a380d28063008c01d801f005b17acafb8b1a80471dd400f80092516008c4968927113622e481390f115e61d54039928b21e22bcc1d582fd01e62bfc65280a315e9008e96d8169260603cc5a1401f82a2008c004803b005a153406b8039003e24e4493893f225a441c1da90d102ee57bc58d8b2121f60492016cb1d25162bdc87889390ffa0ebc570932b021d008e0118009005a00c4087803d81fe145a018c009251600b42f887ad07a24e6c17e80310a9a0d9c1ca87c901e644740bb93b50722096c11486030bbe026a018c009005a0d9c1ca87c9163a0bf494583d10be22bdc9cd87ad21e203cc49c86d10ffa23c459d8155021e456c30183a901363474570402d801200b458e8b5925162bdc87889390ffa1d3c1d792af15c100b61ca8009007615340168031164a4aac58d40318f9204d4945803102ee40dc473874f2d2900c63e4813500c200f401f8011266e046c018835b0e9e0e745a1402d8f9204d41ca802d00aa0186a9a923d02ee0ed44734055a5161f2409a933700aa2bcc56e8b43077a1b643a795aa80ab4a2c01e87c9026a1f1c018874f2d2a27f459a4031807e4a2c17e80110f9240dc0bb95ef07220ed40b095ab0cfa1b640be8ad4805b00f43e48135266e0e5458c81290022015200fc54d007224e404740098f92007c01680091532049a004c03b0062007c004806100c61d5c3e1892d117201ec51e8b1b1ea603cc59240639a5628f48b18b1a80c3019c0184009803e00244ff807700621d5c3e487c3124e409c8748495007601dc0188757003e00244ff87c3124e409c896808708be1eec2f286eb00c21dc431e870100c61b34367808916362b7c17b8cd102ba12ecb094089807600c400f8077001227fc37587570f86249c8138061225a021c031845f0f7643a41da85e5125e23bc01687c9208a02342a980890f0200cc0a0408d8e021dc437587c9081e107433181f305820b2400883dd07ce07ac23e8bdf0b223842031c45f0eae1f0c493902721d244b42f2905f125a21c449788ef0ee21bac11d86bf04a6095c0318177011a2c6c04f840f0cc6197c19f83450cfa043c188875903a24e9c58c409f8eae1f0c4939027225a179422f825304ae018c35f892d01121cdc3c080271649022626a963527e9021e00f800913fe00b40684009805a007c018800922c62c72004c0770062042c03b87710c7a007c018803b0bca17ac22f8087001241142ea86d1163612ec66840878076117c2f585e50f7601dc00f80310f92043c944892f124e232c81390e900f62c6c82480890bc6021c58b408982261252043c49f27b6304433e802518c216148c381110a4501ee8b1803080ef007c0189163164101a624c811c805b00ec018801f0eae153401687bf124e409c49f80690a52153491f84bb007600c400f854d00d2019c3ab802d0f7e249c813912d220e434446885ad021e051c03d800100b62c6a034c06700d201ec08740698eae00b43df8927204e44b44688b1b164243ec07b403d9dd20092016c6a50d52019c016401f807a00c43ab803b0f92043c944892d124e22e4883902721e2007c8ad860321fe43ec1da8069168e3d4c0798b5880d3043c01d88d121a22bd40bb8255029244440bd8392803f00ec018810f2512249c81390f10eea441c49688b9007a1d5c00f80690a9a434449f808702ee) (ReplayFast.packedGroup 6 0x2049d4875103a219f40b98b44800f00140018b15000e03cc5b7813507e60024575813920860034496804f015a009c3b08b448013001458a8b37017a00145ad9277125e24b445688b927521d445a2867d0022039c04a849902d611a2003c03b000a2d6c0018b1527a22f7c4978927115a417c0038b272d46463c0068b0100120b6459b849f2c9e029437092d6801300145758b370482000c0028b1500764f4449786d121e62a1c5a884c7280d001e0028b1500762d6c9e8892f115a001c5758b37093e050cb274007800a2c549e889310ffe249c883892f119622b408783a7000a036c58086e900762d6c59b85df211a127c56385e51fc60b2c06c8c8f2c2e03c409b4003800e000c0028009164e03cc5b781350e9e007c49688b9003600140038009164e000c94580f316de1d3c00c801f125a22e444d813507560bf429d832f27361eb400e810f25ba14146ef401fa55e04aa00ec3d7000a007408783a90255007629d811707560bf4882803b000a4a2c58080f316de1d3c4dd89bf002246bc023895b003a2d14b24853300de1d448b58a7d09d610ec1ac9249098602ac02180cd0261007601d83ab007e01fc096814f021e4d5c08a94b51fc50066002800700060024593928b160203cc5b7874f026a0eac17e810f00322bac1d4823d265624bc496885f1172006c19781d1207a2cda00dc3ab007e00441a983d30f2604149154009800a001c00180f316de1d3c1b78ebd026a0be408783a1260615244938b01220e417c056800916b647541bb815d076a4bdc57540098076043c00280f316de0e84981892720be1d3c1b787bb001200a424c801b02ee411459b8b510dae15b42da85e503c9006e1ba815d076a05b4575400981da00ec0028b6f260624b445c874f0cfa30c43c990c70aca0d4c5a89045010a04440968d8b2691001e04e80038012000c012801b0ede001c01d801f02a63a7c00b80250e9e24b445c87910cfe00745908679078a0be45728f3902ba2d540bb807c803f00943a786d116961b9433f80b51655006e0048007002e000c012874f00761b443c1801b215e007c01092b70bca008c0178b1a8043001c3c1801b003e000c012874f215e002401d83c5021e005c368802300422c6a011c0250ede24b445c88bd0e9e054c1548f3880430e6457a401b800e000c08792690f060f4c2ff804b078a01c41ea83b50dee005c01286d11d3e24bc493905f00420e6400d8ad905a2278a010c5ff078a0ed400b814515de07941d088d4803f001c00b80030da22c74087818b07322bdc33c924f078a177c05f8ae1012e0372004c007002e000c012874f007642bc49688b90012540cad0809317ee00763688afb01622c82004c00700760024049950280131d8c00384bb143a000c012874f215e24bc46588ef002e009436886fd0c0256842d480b7003a02c457d4007800600943a7803b0da200144df89bb006604d474f892f125a23bc46588b9000e147c0048b6904ee501c4f7958123a2014c032870703f2057c19d8575094641c496c8249100500260018005006604d400380251d3e1d3c36887870012007c64384bb2b1a00bc593401f800600140198135000e1e1c01d85e500ae016c33884cd1d7900260018005006604d4003803b0da21d8c17982f9164e0eac2ee85b70f8e015c0bb8b450bca57fa003c02500763a7c49688b9117a16b43a7800516a2456c0a984c51e725bb419e8534800700ec3688309000a0d9c00387e316a21dec00f8b2705f2000c5a287552c1e159c25e80091e720304497892d252a2ef4273811710be2da435a83fb17e232bca71841f15d62e3c91d927103a22cdc0ae814d04ea384c05d4003800e1f8c002801f164e2d441b3803b0da20c24087815b0732059c493910728ce2d6c010800316d219e4267803b021e00140ad89310ffe249c82f892f1196217c1d082f9137626fc3688aeb04820d4481683b502ee584459b80bf0bca127c0bf964b0c2616d42e38d008007008400280070fc600ec087801f164e2d440ad8927220e519c5ad87bb0ec61dfc8508763000a1f8c01d810f164e2d440ad8927220e519c5ad84cf0f761dfc3a583010da20e640b381ff20be24b4439892f11961c041d082f90ef60d9c3c583090d1a1edca7b806d0cda000c02281f3018e053406783b506a242d41a68b370d622ea45634021800e1f8c002803b021e007c5938b5102b6249c883946716b6133c3dd86d10732059c1d083670ec604b409780210efe107c06281eb0d1a1dfc22f87b71d064d5c2e68479020d008600280070fc600ec087801f164e2d440ad8927220e519c5ad84cf20be24bc46583a10ec62da401083b106562bac120902d02ee586c59b850d2b9e05fa010c005000e1f8ca1c803b021e007c5938b5102b6249c883946716b6133c3dd86d10732059c38089bb137e0d9c3b180230e960bfc01085832d4e020a010c4cf0f76043c1d082f91bbe0ed41ea835115d600849e2925880470e84368839905f20d9c5bd87970f320f6453e8ddf0ad615bc1da83d507ae0d447ab92330502011a00fc005000e1f8c5a8877b06ce00ec17e928b07560f442f88b01022e1eb4374801f220a00245a2890f021e117c3bf815b16d224bc0fd88ef0cc6103c0f3805101d5007e1e8811707560c4c3f1800525162c045a8836700761d8c8ad86030136))) (q (ReplayFast.packedGroup 6 0x441c001800120ca2d6c6898b2708b609940bb800f00122c541d3800b0df246542f2892f10be2bac6c380af1876354458083dd0351003e0fa8000801b001459b89bb0006138400086050a3e016439781590055002608783ab2bde02a471740078fda2dba002c00103ea000400287ed0055001600280071656000c000906525562cb2003c00500060004004872f00b22cc4090802a800b000400487ed006600043f6802b0ed21d3c001906500121b9c368860527ca0adc22d91c30bca24bc49688ad119622e46938005194e19f434186810ec2001c4c7800d08c215942c985970f2a003c2508705002231ec78886b903d6047c57a823d01a900463a780010c0a256ca1e400f9e7e26b4385400d800600043f6802b0e9e470c49788ad20ca1264234964f07f644ac0a180d4800f1604903806908c1001600184e10002181400487ed00561d3c9f291c3125e22b46938321124e409c477892d056e179431b83e70c720f7c0878007009a4e944d3939b000a4ccc4ba83850cfa489c87a400780120adc000802b0e9e4f94001906509c218144c780050cfa041c1d383a906164a6456f40058e9e470c49788ad1a4e24b445c88cb27ca1da436889a5155a0d2424e83f68007000404c8007000200140158003168a2c5474f80fd1259000e0028033000200140158003001a048459f400d8006001c5838001000a00ac3a78e9f242e24b459c88b90525000e2d68001000a00ac3b48007243a48d474f892f125a249c4658871204e430c1da8121001a43c4020800f01f6000a007c769246a17942d68001021e244c61c8b0f0aba10a449a84d907ea0434322400780020014015874f000e00240198e9f242e24bc49388cb204e04843b480091206003494590f10081003637386d1000205e400a83e10099002604c8000800f000400280070b5a00cc04c4007968a2d6c25f8001000a00ac04c8e9f125a03e45b488b911361d8c75e82fd25160eac6528b511b4e16da002c7ed0001000e58a8b07161248745854001800a00043f1813e8003001400b8003000227fc01d874f000e2c0c56b82f923a609040ae892702ee417c1b9918f076a2bb4ad0807d16120cc4585400780060014000803b000e005c4ff800f0012540c006400980120edc56a86d9046e15b4a818af4801f1d3c0028017000600044ff87c30076001400b80012b42003417a8003000e1d3c3c589ff125e24b44568871117202049d48f291ea6074433e892115be05740bb807d02e63e545a3803707f6507a006c74f001d00263a7801700125684006800f95b22c6c82191ed1ea500363a7897d123a3d4cb378ade80130bd43a78009212a0baa004c35705ea1dbc00b8aef15b2410c4968873096e048c1a64007802e27fc04e83c5076a1d3c00b9677125a249c45c905f27520bd425b867f05d62c82000c005002e000c0038091021e3014000809d004a3a7c4968009001a4adc1da84b6801b009474f892d117221c4012801701024ea40e8867d0cfe4ebc3b0801480133a7c49788ef002e2c0c2a48aed078a277495b81f32b162c3a003c7e3000b001c0018005162a0bd40068aeb0272410c497892d10be21c400481d1286e02045b78b37021e00440578e1302ee0064137823b00ba2c041658647154900260018005162a00345759043125a22e443881390012000c0028b15001a001c0878aeb208624bc456803b166e02bc46585ad0066127c61b846b0cfa0fec0074011800e043c0018005162a00345759043125e2cdc22f885f0272029c000801100322c041e0810f0006001458a800d15d6410c497803b166e04e442f800708be029c000801916021c040088255125a226c8228b5112e22d1405787bb2536004c1ee81a9017e1204244801b00d6081c1c996a700f249ac3a180f3299e088a00dc0c90eba00145a88003162a00345759043125a22e44388139000e1eec01d877f2142017c0228009093e02ca00cc0af04e603ca009d04524224444940928f071e52241c6814b0d8a23640e9806c8023000c08780010bca00ec0028b15001a2bac82189310ffe249c82f892d117221c4497885f0272001c59383b304824eb400480132a8a0ed424f82cb221e0fa2006c00500062c54006801105ea1d5c002803b021e0e9c944892f115a0064593854916020b6414b8295112e1b3c05e80a5278a4b5459b83b5093e30d4b2e40198eae04cc00280db16021ba45ef86d100762cdc05a867d20f9004600680070006001458a875703a22aa458087ad08be043c1d39289125e0044465810300321ba45ef803b000a2cdc24f80b5158e19f41658d5d16d207ec7b88f6d191e42f4453847f2399006636b8b36802300145808003162a2c9c24a9665110203cc1f9400d800e000c0028b150eae0e541d68b270a922c04125800d051e2a92006c003000a2c541d68b27072a1d5c2a48b010e0200141d68b27072a000c58a87570a922c0412583dd2d5600141d68b27072a000c58a87570a922c0412583dd278a5a1a003c003000a2c543ab8b5b000e0e541ee800d075a2c9c087818b0f8615244938b01220e417c1bb83b500ea500a006c0050076000c58a875705ea2d6c575904306622d4401d800500062c545759043000e0e544968871117200245ef83db0db21d5c3ad84c70346501c33e80b5166d00260028003162a03cc5b7813507e6) (q (ReplayFast.packedGroup 1 0x2d44001800120ca2d6c22d826502ee344c5938761232a24bc477892d09162da40078009162a0e9c00586e1004d002e0878005166e00345a8815b124e) (ReplayFast.packedGroup 0 0x10fce000404c80050002001c0878005166e056c4939107001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40595 : (runProg 6 (evenMask 217) (s40595,get4 s40595 0) p40595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z199 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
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
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h27 h46 h62 h64 h78 h79 h91 h96 h102 h103 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s40595 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3341,Z7797,(R u1 Z4 1)⟩,⟨Z956,Z4278,Z956,Z956⟩,⟨(R Z1735 u50 50),Z5402,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u103 Z2444 103),Z7072,(R u103 Z2444 103),(R u103 Z2444 103)⟩⟩,⟨⟨Z175,Z3593,Z175,Z175⟩,⟨Z1110,(R (R Z4772 u78 78) u102 102),Z1110,Z1110⟩,⟨(R u103 Z2012 103),Z6409,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2683,Z7242,Z2683,Z2683⟩⟩,⟨⟨(R u1 Z398 1),Z3803,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),(R (R Z4936 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2174,Z6773,Z2174,Z2174⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7414,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4068 u15 15) u79 79),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1479,(R Z5076 u102 102),Z1479,Z1479⟩,⟨Z2269,Z6907,Z2269,Z2269⟩,⟨(R u121 Z3028 121),(R Z7619 u46 46),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3390,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z990 4),(R Z4482 u102 102),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1799,(R Z5704 u102 102),Z1799,Z1799⟩,⟨Z2487,Z7109,Z2487,Z2487⟩⟩,⟨⟨(R u65 Z219 65),Z3645,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1129,(R Z4823 u78 78),Z1129,Z1129⟩,⟨Z2046,Z6557,Z2046,Z2046⟩,⟨(R u114 Z2707 114),Z7278,(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨Z459,Z3861,Z459,Z459⟩,⟨Z1322,(R (R Z4974 u15 15) u79 79),Z1322,Z1322⟩,⟨Z2190,Z6796,Z2190,Z2190⟩,⟨Z2908,Z7442,Z2908,Z2908⟩⟩,⟨⟨Z664,(R (R Z4096 u15 15) u79 79),Z664,Z664⟩,⟨(R u62 Z1510 62),Z5162,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2289,Z6971,Z2289,Z2289⟩,⟨Z3088,Z7657,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3470,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1032 53),Z4609,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1838 4),Z5815,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7148 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3725,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1177,(R Z4875 u78 78),Z1177,Z1177⟩,⟨(R u57 Z2091 57),(R Z6727 u46 46),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2743 117),Z7310,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z523,Z3886,Z523,Z523⟩,⟨(R u27 Z1347 27),(R (R Z5017 u15 15) u79 79),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2221,Z6829,Z2221,Z2221⟩,⟨(R u121 Z2937 121),(R Z7479 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4120 u15 15) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1581 96),Z5232,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2325,Z7020,Z2325,Z2325⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7720,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3534,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1077,(R (R (R Z4741 u15 15) u78 78) u79 79),Z1077,Z1077⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6101,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2635,Z7192,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z352 4),Z3758,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1217 96),(R (R Z4913 u15 15) u79 79),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2136,Z6748,Z2136,Z2136⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7354,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4034 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1420 u32 32),(R (R Z5039 u15 15) u79 79),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2240,Z6869,Z2240,Z2240⟩,⟨(R u121 (R u114 Z2980 114) 121),Z7576,(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩⟩,⟨⟨(R u114 Z894 114),Z4198,(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R u96 Z1649 96),Z5303,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),Z7054,(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨Z3263,Z7754,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3355,Z7810,(R u1 Z10 1)⟩,⟨(R Z968 u91 91),Z4310,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u114 Z1746 114),(R Z5528 u102 102),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2461,Z7077,Z2461,Z2461⟩⟩,⟨⟨(R u1 Z182 1),Z3609,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1116,(R Z4780 u78 78),Z1116,Z1116⟩,⟨(R u103 Z2021 103),(R Z6480 u46 46),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2692 u50 50),Z7250,(R Z2692 u50 50),(R Z2692 u50 50)⟩⟩,⟨⟨(R u65 Z422 65),Z3827,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,(R (R Z4943 u15 15) u79 79),Z1288,Z1288⟩,⟨Z2178,Z6777,Z2178,Z2178⟩,⟨(R Z2881 u64 64),Z7424,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4082 u15 15) u79 79),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1490,Z5087,Z1490,Z1490⟩,⟨Z2273,Z6922,Z2273,Z2273⟩,⟨(R Z3050 u91 91),Z7633,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3417,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),Z4554,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z1808 103),Z5760,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u128 Z2492 128),Z7119,(R u128 Z2492 128),(R u128 Z2492 128)⟩⟩,⟨⟨Z236,Z3671,Z236,Z236⟩,⟨Z1146,(R (R Z4841 u78 78) u102 102),Z1146,Z1146⟩,⟨(R Z2055 u39 39),(R Z6588 u46 46),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2724 53),(R Z7287 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z466,Z3874,Z466,Z466⟩,⟨Z1330,(R (R (R Z4992 u15 15) u79 79) u102 102),Z1330,Z1330⟩,⟨Z2195,(R Z6802 u46 46),Z2195,Z2195⟩,⟨(R u57 Z2918 57),(R Z7449 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4104 u15 15) u79 79),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u62 Z1520 62),Z5189,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2293,Z6976,Z2293,Z2293⟩,⟨Z3092,(R Z7674 u46 46),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3488,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1043 53),Z4658,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1854 68),Z5843,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u114 Z2601 114),Z7164,(R u114 Z2601 114),(R u114 Z2601 114)⟩⟩,⟨⟨(R u103 Z317 103),Z3730,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1181,(R Z4885 u78 78),Z1181,Z1181⟩,⟨(R u57 Z2100 57),Z6734,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2750 117),Z7327,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R (R Z3975 u15 15) u78 78) u79 79),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u27 Z1355 27),(R (R Z5022 u15 15) u79 79),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2225,Z6836,Z2225,Z2225⟩,⟨(R u121 Z2944 121),Z7502,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4142 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5273,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2334,Z7037,Z2334,Z2334⟩,⟨Z3211,(R Z7728 u46 46),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3546,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1090,(R (R (R Z4746 u15 15) u78 78) u79 79),Z1090,Z1090⟩,⟨(R Z1945 u46 46),(R Z6156 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2646,(R Z7198 u46 46),Z2646,Z2646⟩⟩,⟨⟨(R u68 Z366 68),Z3763,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1223 96),(R (R Z4918 u15 15) u79 79),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2158 u46 46),Z6754,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u53 Z2810 53),Z7360,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4049 u15 15) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1438 96),(R (R Z5050 u15 15) u79 79),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2245,(R Z6879 u46 46),Z2245,Z2245⟩,⟨(R u57 Z3000 57),Z7586,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z901,Z4214,Z901,Z901⟩,⟨(R u96 Z1653 96),Z5336,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2404,Z7058,Z2404,Z2404⟩,⟨(R u128 Z3307 128),(R Z7759 u46 46),(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3373,(R Z7827 u46 46),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),Z4386,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1787 u39 39),Z5551,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7083,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z202 65),Z3632,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1121,(R Z4792 u78 78),Z1121,Z1121⟩,⟨(R u103 Z2026 103),(R Z6520 u46 46),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2697,Z7255,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z430 65),Z3833,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1310,(R (R Z4948 u15 15) u79 79),Z1310,Z1310⟩,⟨Z2182,Z6783,Z2182,Z2182⟩,⟨(R u128 Z2894 128),(R Z7430 u46 46),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4088 u15 15) u79 79),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1498,(R Z5131 u102 102),Z1498,Z1498⟩,⟨Z2278,Z6936,Z2278,Z2278⟩,⟨(R Z3073 u64 64),Z7644,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3424,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),Z4586,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1825 4),Z5787,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u128 Z2496 128),Z7128,(R u128 Z2496 128),(R u128 Z2496 128)⟩⟩,⟨⟨Z249,Z3691,Z249,Z249⟩,⟨Z1161,(R (R Z4846 u78 78) u102 102),Z1161,Z1161⟩,⟨(R u103 Z2065 103),Z6714,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2729 53),Z7297,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3878,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1337,(R (R (R Z4997 u15 15) u79 79) u102 102),Z1337,Z1337⟩,⟨Z2207,Z6813,Z2207,Z2207⟩,⟨(R u57 Z2927 57),(R Z7457 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4108 u15 15) u79 79),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u96 Z1537 96),Z5200,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2308,Z6992,Z2308,Z2308⟩,⟨(R u128 Z3096 128),Z7692,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3495,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u117 Z1059 117),Z4694,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1862 68),Z5914,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u114 (R Z2607 u113 113) 114),Z7175,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩⟩,⟨⟨(R u4 Z335 4),Z3737,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1198,(R Z4900 u78 78),Z1198,Z1198⟩,⟨(R u121 Z2117 121),Z6738,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u53 Z2755 53) 62),Z7334,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u4 Z554 4),(R Z3986 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u27 Z1367 27),(R (R Z5028 u15 15) u79 79),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2232,(R Z6844 u46 46),Z2232,Z2232⟩,⟨(R u57 Z2949 57),(R Z7527 u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z864,Z4162,Z864,Z864⟩,⟨(R u96 Z1638 96),Z5282,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2345,Z7041,Z2345,Z2345⟩,⟨(R (R Z3234 u61 61) u64 64),Z7738,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3566,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1098,(R Z4754 u78 78),Z1098,Z1098⟩,⟨(R Z1950 u46 46),Z6253,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2659,Z7219,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z373 68),Z3792,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1231,(R (R (R Z4925 u15 15) u79 79) u102 102),Z1231,Z1231⟩,⟨(R Z2162 u46 46),(R Z6760 u46 46),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u117 Z2833 117),(R Z7379 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4054 u15 15) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1450,Z5057,Z1450,Z1450⟩,⟨Z2254,Z6891,Z2254,Z2254⟩,⟨(R u57 Z3010 57),(R Z7593 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z911,Z4228,Z911,Z911⟩,⟨(R u65 Z1689 65),Z5378,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2426 u15 15) u39 39),Z7063,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨(R u128 (R Z3311 u126 126) 128),(R Z7772 u46 46),(R u128 (R Z3311 u126 126) 128),(R u128 (R Z3311 u126 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3384,(R Z7838 u46 46),(R u65 Z23 65)⟩,⟨(R u4 Z984 4),Z4410,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1791 u39 39),Z5568,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u128 Z2483 128),Z7097,(R u128 Z2483 128),(R u128 Z2483 128)⟩⟩,⟨⟨(R u65 Z212 65),Z3639,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1125,(R (R Z4814 u78 78) u102 102),Z1125,Z1125⟩,⟨Z2030,Z6545,Z2030,Z2030⟩,⟨(R u114 Z2703 114),(R Z7261 u46 46),(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨Z446,Z3854,Z446,Z446⟩,⟨Z1316,(R (R Z4969 u15 15) u79 79),Z1316,Z1316⟩,⟨Z2186,Z6788,Z2186,Z2186⟩,⟨Z2901,Z7438,Z2901,Z2901⟩⟩,⟨⟨Z657,(R (R Z4092 u15 15) u79 79),Z657,Z657⟩,⟨Z1506,Z5153,Z1506,Z1506⟩,⟨Z2282,Z6961,Z2282,Z2282⟩,⟨(R u128 Z3084 128),(R Z7648 u46 46),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3430,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1018,Z4593,Z1018,Z1018⟩,⟨(R u4 Z1833 4),Z5797,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u128 Z2500 128),(R Z7133 u46 46),(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z3710,(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1167,(R Z4867 u78 78),Z1167,Z1167⟩,⟨(R Z2082 u102 102),Z6721,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R (R u53 Z2736 53) u61 61),Z7302,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R Z492 u78 78),Z3882,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u27 Z1342 27),(R (R Z5012 u15 15) u79 79),(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨Z2216,Z6820,Z2216,Z2216⟩,⟨(R u121 Z2931 121),Z7468,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4112 u15 15) u79 79),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u27 Z1566 27),Z5207,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7006,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7701 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3506,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z4734 u15 15) u78 78) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1877 53),Z5989,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u114 (R Z2611 u113 113) 114),Z7183,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩⟩,⟨⟨(R u4 Z345 4),Z3752,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1210 96),(R (R Z4907 u15 15) u79 79),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2125 121),Z6743,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 (R u53 Z2762 53) 62),Z7343,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4002 u78 78) u102 102),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u27 Z1403 27),(R (R Z5033 u15 15) u79 79),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2236,(R Z6852 u46 46),Z2236,Z2236⟩,⟨(R u57 Z2956 57),Z7568,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z887 u50 50),Z4175,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u96 Z1644 96),Z5289,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2395 u102 102) u126 126),Z7046,(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R u128 Z3243 128),Z7746,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3585,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1103,(R Z4761 u78 78),Z1103,Z1103⟩,⟨(R u103 Z2008 103),Z6329,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R Z2663 u113 113),Z7224,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨Z384,Z3797,Z384,Z384⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z4930 u15 15) u79 79),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2167,Z6768,Z2167,Z2167⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7393 u46 46),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z607,(R (R Z4060 u15 15) u79 79),Z607,Z607⟩,⟨(R Z1472 u61 61),Z5064,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2265,Z6903,Z2265,Z2265⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7601 u46 46),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u27 Z932 27),Z4250,(R u27 Z932 27),(R u27 Z932 27)⟩,⟨(R Z1706 u113 113),Z5387,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u103 Z2435 103),Z7068,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3323,(R Z7787 u46 46),Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3351,Z7798,(R u1 Z7 1)⟩,⟨(R Z964 u91 91),Z4282,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1736 u50 50),Z5414,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R Z2450 u79 79),Z7073,(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨(R u1 Z176 1),Z3594,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1113,(R Z4774 u78 78),Z1113,Z1113⟩,⟨(R u103 Z2014 103),Z6453,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2684,Z7243,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z415 65),Z3806,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R (R Z4938 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2175,Z6774,Z2175,Z2175⟩,⟨Z2859,Z7418,Z2859,Z2859⟩⟩,⟨⟨Z644,(R (R (R Z4073 u15 15) u79 79) u102 102),Z644,Z644⟩,⟨Z1481,Z5079,Z1481,Z1481⟩,⟨Z2270,Z6910,Z2270,Z2270⟩,⟨(R u121 Z3036 121),(R Z7623 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3412,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z992,(R Z4488 u102 102),Z992,Z992⟩,⟨(R u103 Z1802 103),(R Z5706 u102 102),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u128 Z2488 128),Z7110,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨Z225,Z3647,Z225,Z225⟩,⟨Z1134,(R Z4825 u78 78),Z1134,Z1134⟩,⟨Z2050,Z6561,Z2050,Z2050⟩,⟨Z2717,(R Z7279 u46 46),Z2717,Z2717⟩⟩,⟨⟨Z461,Z3866,Z461,Z461⟩,⟨Z1326,(R (R Z4975 u15 15) u79 79),Z1326,Z1326⟩,⟨Z2191,Z6798,Z2191,Z2191⟩,⟨(R u57 Z2914 57),Z7444,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z666,(R (R Z4101 u15 15) u79 79),Z666,Z666⟩,⟨Z1517,Z5165,Z1517,Z1517⟩,⟨Z2290,Z6972,Z2290,Z2290⟩,⟨(R u128 Z3089 128),Z7660,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3471,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1033 53),Z4610,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u68 Z1848 68),Z5818,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u114 Z2598 114),(R Z7154 u46 46),(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R Z304 u39 39),Z3726,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1178,(R Z4876 u78 78),Z1178,Z1178⟩,⟨(R u57 Z2093 57),Z6731,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2744 117),(R Z7316 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z3959,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u27 Z1349 27),(R (R Z5018 u15 15) u79 79),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2222,Z6830,Z2222,Z2222⟩,⟨(R u121 Z2938 121),(R Z7483 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4122,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1583 96),(R Z5248 u102 102),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2328,(R Z7023 u46 46),Z2328,Z2328⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R Z7723 u46 46),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3538,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1082,(R (R (R Z4742 u15 15) u78 78) u79 79),Z1082,Z1082⟩,⟨(R u117 Z1914 117),Z6121,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2639,Z7193,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z353 4),Z3759,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1219 96),(R (R Z4914 u15 15) u79 79),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2140,Z6749,Z2140,Z2140⟩,⟨Z2806,Z7356,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z577 68),(R Z4045 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1431 96),(R (R Z5041 u15 15) u79 79),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2241,(R Z6870 u46 46),Z2241,Z2241⟩,⟨(R u121 (R u114 Z2981 114) 121),Z7578,(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨Z895,Z4200,Z895,Z895⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5309,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),Z7055,(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨(R u128 (R u96 Z3297 96) 128),(R Z7755 u46 46),(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3357,(R Z7812 u46 46),(R u1 Z13 1)⟩,⟨(R Z969 u91 91),Z4311,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u114 Z1752 114),Z5544,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2463,(R Z7078 u46 46),Z2463,Z2463⟩⟩,⟨⟨(R u1 Z186 1),Z3613,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1118,(R Z4781 u78 78),Z1118,Z1118⟩,⟨(R u103 Z2023 103),Z6493,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u114 Z2693 114),Z7252,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u65 Z424 65),Z3828,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1291,(R (R Z4944 u15 15) u79 79),Z1291,Z1291⟩,⟨Z2179,Z6780,Z2179,Z2179⟩,⟨(R Z2883 u64 64),Z7425,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4084 u15 15) u79 79),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1495,Z5105,Z1495,Z1495⟩,⟨Z2274,Z6923,Z2274,Z2274⟩,⟨Z3052,(R Z7639 u46 46),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3418,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),Z4570,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1815,Z5773,Z1815,Z1815⟩,⟨Z2493,Z7123,Z2493,Z2493⟩⟩,⟨⟨Z237,Z3674,Z237,Z237⟩,⟨Z1151,(R (R Z4842 u78 78) u102 102),Z1151,Z1151⟩,⟨(R u103 Z2061 103),Z6653,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2725 53),Z7294,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z469,Z3875,Z469,Z469⟩,⟨Z1331,(R (R (R Z4993 u15 15) u79 79) u102 102),Z1331,Z1331⟩,⟨Z2196,Z6806,Z2196,Z2196⟩,⟨(R u57 Z2921 57),Z7450,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z758,(R (R Z4105 u15 15) u79 79),Z758,Z758⟩,⟨(R u96 Z1527 96),Z5194,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2294,(R Z6978 u46 46),Z2294,Z2294⟩,⟨Z3093,(R Z7678 u46 46),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3489,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1053 117),Z4669,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1857 68),Z5846,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u114 Z2602 114),(R Z7167 u46 46),(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u103 Z323 103),Z3732,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1182,(R Z4888 u78 78),Z1182,Z1182⟩,⟨(R u57 Z2102 57),Z6735,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2751 117),(R Z7328 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z546,(R (R (R Z3976 u15 15) u78 78) u79 79),Z546,Z546⟩,⟨(R u27 Z1358 27),(R (R Z5024 u15 15) u79 79),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2226,Z6839,Z2226,Z2226⟩,⟨(R u121 (R Z2945 u113 113) 121),(R Z7508 u46 46),(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4150,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 Z1635 96),Z5274,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2336,Z7038,Z2336,Z2336⟩,⟨Z3231,Z7735,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3547,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1093,(R (R (R Z4747 u15 15) u78 78) u79 79),Z1093,Z1093⟩,⟨(R Z1946 u46 46),Z6193,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2647,Z7202,Z2647,Z2647⟩⟩,⟨⟨(R u68 Z367 68),Z3784,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1224,(R (R Z4920 u15 15) u79 79),Z1224,Z1224⟩,⟨(R Z2159 u46 46),Z6755,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u53 Z2817 53),Z7365,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4050 u15 15) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1439 96),(R (R Z5051 u15 15) u79 79),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2247,Z6884,Z2247,Z2247⟩,⟨(R u57 Z3001 57),Z7588,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u114 Z903 114),Z4218,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u1 Z1663 1),Z5339,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2407,Z7059,Z2407,Z2407⟩,⟨(R u128 (R u96 Z3308 96) 128),Z7760,(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,(R Z7833 u46 46),(R u65 Z20 65)⟩,⟨(R u4 Z978 4),Z4390,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1788 u39 39),Z5552,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7085,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z206 65),Z3633,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1122,(R Z4795 u78 78),Z1122,Z1122⟩,⟨(R u103 Z2027 103),Z6533,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2699,Z7257,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z431 65),Z3835,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1311,(R (R Z4949 u15 15) u79 79),Z1311,Z1311⟩,⟨Z2183,Z6784,Z2183,Z2183⟩,⟨(R u128 Z2896 128),Z7432,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z653,(R (R Z4089 u15 15) u79 79),Z653,Z653⟩,⟨Z1499,(R Z5134 u102 102),Z1499,Z1499⟩,⟨Z2279,Z6940,Z2279,Z2279⟩,⟨(R Z3074 u64 64),Z7645,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3425,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),Z4589,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1827 4),Z5789,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u128 Z2497 128),Z7129,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨Z250,Z3692,Z250,Z250⟩,⟨Z1163,(R (R Z4848 u78 78) u102 102),Z1163,Z1163⟩,⟨(R u103 Z2066 103),Z6716,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u53 Z2731 53),Z7298,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z488 u78 78),Z3879,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1338,(R (R (R Z4998 u15 15) u79 79) u102 102),Z1338,Z1338⟩,⟨Z2210,(R Z6814 u46 46),Z2210,Z2210⟩,⟨(R u57 Z2928 57),Z7461,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4109 u15 15) u79 79),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R (R Z1551 u78 78) u126 126),Z5201,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6997 u46 46),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u128 Z3097 128),(R Z7693 u46 46),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3496,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1062 117),Z4706,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1863 68),Z5957,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u114 (R Z2608 u113 113) 114),Z7178,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩⟩,⟨⟨(R u4 Z339 4),Z3739,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1203 u32 32),(R Z4902 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2119 121),Z6739,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u53 Z2756 53),Z7337,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z555 4),(R Z3988 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1394,(R (R Z5029 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2233,Z6845,Z2233,Z2233⟩,⟨(R u57 Z2950 57),(R Z7557 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z869,Z4170,Z869,Z869⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5285,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2346,Z7042,Z2346,Z2346⟩,⟨(R (R Z3235 u61 61) u64 64),Z7742,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3575,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1100,(R (R Z4756 u78 78) u102 102),Z1100,Z1100⟩,⟨(R u103 Z2004 103),Z6256,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2660 u113 113),Z7220,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u68 Z377 68),Z3793,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1235,(R (R Z4927 u15 15) u79 79),Z1235,Z1235⟩,⟨Z2163,Z6764,Z2163,Z2163⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7384 u46 46),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4056 u15 15) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1469 u61 61),Z5059,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2258,Z6892,Z2258,Z2258⟩,⟨(R u57 Z3011 57),Z7594,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z917,Z4234,Z917,Z917⟩,⟨(R u65 Z1692 65),Z5379,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2428,(R Z7064 u46 46),Z2428,Z2428⟩,⟨Z3317,Z7779,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3385,(R Z7843 u46 46),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),Z4418,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z1792 103),Z5571,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2484,Z7098,Z2484,Z2484⟩⟩,⟨⟨(R u65 Z213 65),Z3641,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1126,(R Z4816 u78 78),Z1126,Z1126⟩,⟨Z2041,Z6549,Z2041,Z2041⟩,⟨(R u114 Z2704 114),Z7262,(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨Z447,Z3858,Z447,Z447⟩,⟨Z1317,(R (R Z4970 u15 15) u79 79),Z1317,Z1317⟩,⟨Z2187,(R Z6789 u46 46),Z2187,Z2187⟩,⟨(R u128 Z2902 128),Z7439,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z658,(R (R Z4093 u15 15) u79 79),Z658,Z658⟩,⟨(R u62 Z1507 62),Z5158,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2284,Z6966,Z2284,Z2284⟩,⟨(R u128 Z3085 128),Z7649,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3441,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1023,Z4594,Z1023,Z1023⟩,⟨(R u4 Z1834 4),Z5798,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2502,Z7134,Z2502,Z2502⟩⟩,⟨⟨(R Z277 u102 102),Z3713,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1169,(R Z4868 u78 78),Z1169,Z1169⟩,⟨Z2083,Z6722,Z2083,Z2083⟩,⟨(R u117 Z2737 117),(R Z7303 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z493,Z3883,Z493,Z493⟩,⟨(R u27 Z1343 27),(R (R Z5013 u15 15) u79 79),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2217,Z6823,Z2217,Z2217⟩,⟨(R u121 Z2933 121),(R Z7470 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4117 u15 15) u79 79),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1568,(R Z5223 u102 102),Z1568,Z1568⟩,⟨(R Z2321 u61 61),Z7009,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7708 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3509,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z4735 u15 15) u78 78) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1879 53),(R Z6016 u46 46),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2613,(R Z7184 u46 46),Z2613,Z2613⟩⟩,⟨⟨(R u4 Z346 4),Z3753,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1212,(R (R (R Z4909 u15 15) u79 79) u102 102),Z1212,Z1212⟩,⟨(R u121 Z2126 121),(R Z6744 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2763 53),Z7344,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4010 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u27 Z1404 27),(R (R Z5035 u15 15) u79 79),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2237,Z6863,Z2237,Z2237⟩,⟨(R u121 (R u114 Z2974 114) 121),Z7573,(R u121 (R u114 Z2974 114) 121),(R u121 (R u114 Z2974 114) 121)⟩⟩,⟨⟨(R Z888 u50 50),Z4178,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5293,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R (R Z2396 u78 78) u102 102),Z7048,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u128 Z3244 128),Z7749,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3586,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1105,(R Z4764 u78 78),Z1105,Z1105⟩,⟨(R u103 Z2009 103),(R Z6333 u46 46),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2665 u113 113),Z7228,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨Z387,Z3799,Z387,Z387⟩,⟨(R u57 (R u27 Z1250 27) 57),(R (R Z4932 u15 15) u79 79),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2169,Z6769,Z2169,Z2169⟩,⟨(R u117 Z2845 117),Z7411,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z609,(R (R Z4065 u15 15) u79 79),Z609,Z609⟩,⟨(R Z1473 u61 61),Z5070,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2266,Z6904,Z2266,Z2266⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7602,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u27 Z935 27),Z4258,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1712,Z5390,Z1712,Z1712⟩,⟨(R u103 Z2438 103),Z7069,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3327,Z7788,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3352,Z7803,(R u1 Z8 1)⟩,⟨Z966,Z4286,Z966,Z966⟩,⟨(R Z1738 u50 50),Z5416,(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨Z2454,Z7075,Z2454,Z2454⟩⟩,⟨⟨(R u1 Z180 1),Z3595,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1114,(R Z4777 u78 78),Z1114,Z1114⟩,⟨(R u103 Z2018 103),Z6456,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R Z2689 u50 50),(R Z7244 u46 46),(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨(R u65 Z418 65),Z3823,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z4940 u15 15) u79 79) u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2176,(R Z6775 u46 46),Z2176,Z2176⟩,⟨Z2878,(R Z7419 u46 46),Z2878,Z2878⟩⟩,⟨⟨Z645,(R (R (R Z4075 u15 15) u79 79) u102 102),Z645,Z645⟩,⟨Z1485,Z5081,Z1485,Z1485⟩,⟨Z2271,Z6912,Z2271,Z2271⟩,⟨(R u121 Z3037 121),Z7624,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3413,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z999 68),(R Z4498 u102 102),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z1803 103),Z5757,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u128 Z2490 128),(R Z7114 u46 46),(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨Z228,Z3649,Z228,Z228⟩,⟨Z1135,(R (R Z4839 u78 78) u102 102),Z1135,Z1135⟩,⟨(R Z2052 u39 39),Z6581,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u53 Z2721 53),(R Z7283 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z462,Z3868,Z462,Z462⟩,⟨Z1328,(R (R Z4976 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2193,Z6799,Z2193,Z2193⟩,⟨(R u57 Z2916 57),Z7447,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z669,(R (R Z4102 u15 15) u79 79),Z669,Z669⟩,⟨(R u62 Z1518 62),Z5174,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2291,Z6973,Z2291,Z2291⟩,⟨(R u128 Z3090 128),Z7665,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3472,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),Z4634,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1851 68),Z5819,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u114 Z2599 114),(R Z7159 u46 46),(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3727,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1179,(R Z4882 u78 78),Z1179,Z1179⟩,⟨(R u57 Z2095 57),Z6732,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2745 117),Z7322,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z3973 u15 15) u78 78) u79 79),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u27 Z1352 27),(R (R Z5020 u15 15) u79 79),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2223,Z6834,Z2223,Z2223⟩,⟨(R u121 Z2940 121),(R Z7484 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4126,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1588 96),Z5268,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2330,(R Z7027 u46 46),Z2330,Z2330⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z7724,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3540,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1087,(R (R (R Z4743 u15 15) u78 78) u79 79),Z1087,Z1087⟩,⟨(R u117 Z1917 117),Z6129,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2644,Z7195,Z2644,Z2644⟩⟩,⟨⟨(R u68 Z361 68),Z3760,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1221,(R (R Z4916 u15 15) u79 79),Z1221,Z1221⟩,⟨Z2151,Z6750,Z2151,Z2151⟩,⟨(R u53 Z2807 53),Z7357,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4046 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1432 96),(R (R Z5047 u15 15) u79 79),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2242,(R Z6874 u46 46),Z2242,Z2242⟩,⟨(R u121 Z2982 121),Z7582,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u114 Z897 114),(R Z4206 u102 102),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5311,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2401,Z7056,Z2401,Z2401⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7756,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3359,(R Z7819 u46 46),(R u1 Z14 1)⟩,⟨Z970,(R Z4374 u102 102),Z970,Z970⟩,⟨(R Z1760 u102 102),Z5547,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2472,Z7079,Z2472,Z2472⟩⟩,⟨⟨(R u1 Z188 1),Z3620,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1119,(R Z4785 u78 78),Z1119,Z1119⟩,⟨(R u103 Z2024 103),Z6501,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u114 Z2694 114),(R Z7253 u46 46),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u65 Z427 65),Z3829,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1300,(R (R Z4945 u15 15) u79 79),Z1300,Z1300⟩,⟨Z2180,Z6781,Z2180,Z2180⟩,⟨(R u128 Z2890 128),Z7428,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4086 u15 15) u79 79),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1496,Z5111,Z1496,Z1496⟩,⟨Z2275,(R Z6928 u46 46),Z2275,Z2275⟩,⟨Z3068,Z7641,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3420,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),Z4574,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1818,Z5783,Z1818,Z1818⟩,⟨(R u128 Z2494 128),(R Z7124 u46 46),(R u128 Z2494 128),(R u128 Z2494 128)⟩⟩,⟨⟨Z242,Z3675,Z242,Z242⟩,⟨Z1158,(R (R Z4844 u78 78) u102 102),Z1158,Z1158⟩,⟨(R u103 Z2062 103),(R Z6657 u46 46),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2726 53),Z7295,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z476,Z3876,Z476,Z476⟩,⟨Z1335,(R (R (R Z4994 u15 15) u79 79) u102 102),Z1335,Z1335⟩,⟨Z2198,Z6808,Z2198,Z2198⟩,⟨(R u57 Z2922 57),Z7451,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z771,(R (R Z4106 u15 15) u79 79),Z771,Z771⟩,⟨(R u96 Z1528 96),(R Z5196 u102 102),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2295,Z6979,Z2295,Z2295⟩,⟨Z3094,(R Z7682 u46 46),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3491,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1056 117),Z4671,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1859 68),Z5851,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u114 Z2605 114),(R Z7168 u46 46),(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R Z328 u79 79),Z3733,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1186,(R Z4894 u78 78),Z1186,Z1186⟩,⟨(R u121 Z2112 121),Z6736,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7332,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z3978 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u27 Z1363 27),(R (R Z5025 u15 15) u79 79),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2228,Z6842,Z2228,Z2228⟩,⟨Z2946,Z7510,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z854 65),Z4154,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u128 (R u96 Z1636 96) 128),Z5278,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2342,Z7039,Z2342,Z2342⟩,⟨(R (R Z3232 u61 61) u64 64),Z7736,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3550,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1095,(R (R (R Z4748 u15 15) u78 78) u79 79),Z1095,Z1095⟩,⟨(R Z1948 u46 46),(R Z6217 u46 46),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2648,Z7206,Z2648,Z2648⟩⟩,⟨⟨(R u68 Z371 68),Z3787,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1226 96),(R (R Z4921 u15 15) u79 79),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2160,Z6758,Z2160,Z2160⟩,⟨(R u53 Z2819 53),(R Z7366 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4052 u15 15) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1444 u91 91),(R (R Z5053 u15 15) u79 79),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2248,Z6887,Z2248,Z2248⟩,⟨(R u57 Z3002 57),Z7591,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u114 Z905 114),Z4222,(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u1 Z1666 1),(R Z5356 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2413,Z7061,Z2413,Z2413⟩,⟨(R u128 (R u96 Z3309 96) 128),(R Z7763 u46 46),(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3376,Z7835,(R u65 Z21 65)⟩,⟨(R u4 Z980 4),Z4394,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1789,Z5559,Z1789,Z1789⟩,⟨Z2481,Z7086,Z2481,Z2481⟩⟩,⟨⟨(R u65 Z207 65),Z3635,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1123,(R Z4796 u78 78),Z1123,Z1123⟩,⟨(R u103 Z2028 103),Z6537,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2700,Z7259,Z2700,Z2700⟩⟩,⟨⟨Z436,Z3837,Z436,Z436⟩,⟨Z1313,(R (R Z4951 u15 15) u79 79),Z1313,Z1313⟩,⟨Z2184,Z6786,Z2184,Z2184⟩,⟨(R u128 Z2899 128),Z7434,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z654,(R (R Z4090 u15 15) u79 79),Z654,Z654⟩,⟨Z1500,(R Z5135 u102 102),Z1500,Z1500⟩,⟨Z2280,(R Z6942 u46 46),Z2280,Z2280⟩,⟨(R Z3075 u64 64),Z7646,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3427,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),Z4590,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1828 4),Z5791,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2498,Z7131,Z2498,Z2498⟩⟩,⟨⟨Z251,Z3696,Z251,Z251⟩,⟨Z1165,(R Z4864 u78 78),Z1165,Z1165⟩,⟨Z2073,Z6718,Z2073,Z2073⟩,⟨(R u53 Z2732 53),Z7300,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z490,Z3880,Z490,Z490⟩,⟨Z1339,(R (R (R Z4999 u15 15) u79 79) u102 102),Z1339,Z1339⟩,⟨Z2212,Z6818,Z2212,Z2212⟩,⟨(R (R u57 Z2929 57) u61 61),Z7462,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z4110 u15 15) u79 79),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1553,Z5204,Z1553,Z1553⟩,⟨(R (R Z2318 u46 46) u61 61),Z6998,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3098,Z7695,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3498,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1064 117),Z4726,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1864 68),Z5961,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7179,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨(R u4 Z340 4),Z3741,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1207 u32 32),(R (R Z4904 u15 15) u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2121 121),Z6740,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2757 53),Z7338,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z557 4),(R Z3994 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u27 Z1396 27),(R (R Z5031 u15 15) u79 79),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2234,Z6846,Z2234,Z2234⟩,⟨(R u62 (R u57 Z2952 57) 62),(R Z7562 u46 46),(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨Z875,Z4173,Z875,Z875⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5287,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2347,Z7043,Z2347,Z2347⟩,⟨(R Z3237 u61 61),Z7743,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3579,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1101,(R Z4758 u78 78),Z1101,Z1101⟩,⟨(R u103 Z2005 103),(R Z6280 u46 46),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R Z2661 u113 113),Z7221,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u68 Z378 68),Z3794,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z4928 u15 15) u79 79),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2164,Z6766,Z2164,Z2164⟩,⟨(R u117 Z2836 117),(R Z7388 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z595,(R (R Z4058 u15 15) u79 79),Z595,Z595⟩,⟨(R Z1470 u61 61),(R Z5061 u102 102),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2259,Z6894,Z2259,Z2259⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7595,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u27 Z922 27),Z4238,(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R u65 Z1694 65),Z5381,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u103 Z2429 103),Z7065,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3319,Z7780,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3386,(R Z7844 u46 46),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),(R Z4474 u102 102),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z1796 103),Z5583,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2485,Z7107,Z2485,Z2485⟩⟩,⟨⟨(R u65 Z214 65),Z3642,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1127,(R Z4819 u78 78),Z1127,Z1127⟩,⟨Z2042,(R Z6553 u46 46),Z2042,Z2042⟩,⟨(R u114 Z2705 114),(R Z7268 u46 46),(R u114 Z2705 114),(R u114 Z2705 114)⟩⟩,⟨⟨Z452,Z3859,Z452,Z452⟩,⟨Z1319,(R (R Z4971 u15 15) u79 79),Z1319,Z1319⟩,⟨Z2188,Z6790,Z2188,Z2188⟩,⟨(R u128 Z2903 128),(R Z7440 u46 46),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z660,(R (R Z4094 u15 15) u79 79),Z660,Z660⟩,⟨Z1508,Z5160,Z1508,Z1508⟩,⟨Z2285,(R Z6967 u46 46),Z2285,Z2285⟩,⟨Z3086,Z7650,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3456,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1027 53),Z4595,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1836 4),Z5801,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7135,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z3719,(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨Z1172,(R Z4869 u78 78),Z1172,Z1172⟩,⟨(R u57 Z2086 57),Z6724,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2740 117),Z7304,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u27 Z509 27),Z3884,(R u27 Z509 27),(R u27 Z509 27)⟩,⟨(R u27 Z1344 27),(R (R Z5014 u15 15) u79 79),(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2219,Z6824,Z2219,Z2219⟩,⟨(R u121 Z2934 121),Z7474,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4118 u15 15) u79 79),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u27 Z1571 27),Z5225,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2322,Z7014,Z2322,Z2322⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7718,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3527,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1070,(R (R (R Z4737 u15 15) u78 78) u79 79),Z1070,Z1070⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6061,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2623,Z7189,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z347 4),Z3754,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1213 96),(R (R Z4911 u15 15) u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 Z2128 121),Z6745,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 (R u114 Z2780 114) 117),(R Z7349 u46 46),(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4018 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1409,(R (R Z5037 u15 15) u79 79),Z1409,Z1409⟩,⟨Z2238,Z6864,Z2238,Z2238⟩,⟨(R u121 Z2975 121),(R Z7574 u46 46),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z890 u50 50),Z4186,(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5294,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R (R Z2397 u78 78) u126 126),(R Z7049 u46 46),(R (R Z2397 u78 78) u126 126),(R (R Z2397 u78 78) u126 126)⟩,⟨(R u128 Z3245 128),(R Z7750 u46 46),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3589,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1107,(R Z4765 u78 78),Z1107,Z1107⟩,⟨(R u103 Z2010 103),(R Z6336 u46 46),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2666,Z7235,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z389 1),Z3800,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),(R (R Z4933 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2171,Z6770,Z2171,Z2171⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7412,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z618,(R (R Z4066 u15 15) u79 79),Z618,Z618⟩,⟨Z1476,Z5072,Z1476,Z1476⟩,⟨Z2267,Z6905,Z2267,Z2267⟩,⟨(R u121 Z3026 121),Z7606,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z940,(R Z4266 u102 102),Z940,Z940⟩,⟨Z1723,Z5398,Z1723,Z1723⟩,⟨Z2439,Z7070,Z2439,Z2439⟩,⟨Z3331,(R Z7791 u46 46),Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3353,Z7806,(R u1 Z9 1)⟩,⟨(R Z967 u91 91),Z4298,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1740,(R Z5525 u102 102),Z1740,Z1740⟩,⟨Z2459,Z7076,Z2459,Z2459⟩⟩,⟨⟨(R u1 Z181 1),Z3596,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1115,(R Z4779 u78 78),Z1115,Z1115⟩,⟨(R u103 Z2020 103),Z6473,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R Z2690 u50 50),Z7248,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R u65 Z421 65),Z3826,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1282 u91 91),(R (R Z4942 u15 15) u79 79),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2177,Z6776,Z2177,Z2177⟩,⟨(R Z2880 u64 64),Z7423,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z4076 u15 15) u79 79) u102 102),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1487,Z5084,Z1487,Z1487⟩,⟨Z2272,Z6919,Z2272,Z2272⟩,⟨(R u121 Z3039 121),(R Z7627 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3415,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),(R Z4502 u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1805,Z5758,Z1805,Z1805⟩,⟨Z2491,Z7118,Z2491,Z2491⟩⟩,⟨⟨Z230,Z3651,Z230,Z230⟩,⟨Z1137,(R (R Z4840 u78 78) u102 102),Z1137,Z1137⟩,⟨(R Z2053 u39 39),(R Z6585 u46 46),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u53 Z2722 53),Z7284,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z464,Z3873,Z464,Z464⟩,⟨Z1329,(R (R Z4978 u15 15) u79 79),Z1329,Z1329⟩,⟨Z2194,Z6801,Z2194,Z2194⟩,⟨(R u57 Z2917 57),Z7448,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4103 u15 15) u79 79),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u62 Z1519 62),Z5177,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2292,Z6975,Z2292,Z2292⟩,⟨(R u128 Z3091 128),Z7671,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3475,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1041 53),Z4638,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1853 68),Z5822,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u114 Z2600 114),(R Z7163 u46 46),(R u114 Z2600 114),(R u114 Z2600 114)⟩⟩,⟨⟨Z310,Z3729,Z310,Z310⟩,⟨Z1180,(R Z4884 u78 78),Z1180,Z1180⟩,⟨(R u57 Z2097 57),Z6733,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2749 117),Z7323,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R (R Z3974 u15 15) u78 78) u79 79),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u27 Z1353 27),(R (R Z5021 u15 15) u79 79),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2224,(R Z6835 u46 46),Z2224,Z2224⟩,⟨(R u121 Z2941 121),Z7492,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4134,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1594,Z5270,Z1594,Z1594⟩,⟨Z2332,(R Z7031 u46 46),Z2332,Z2332⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R Z7727 u46 46),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3545,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1088,(R (R (R Z4744 u15 15) u78 78) u79 79),Z1088,Z1088⟩,⟨Z1937,(R Z6153 u46 46),Z1937,Z1937⟩,⟨Z2645,Z7197,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z365 68),Z3762,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1222 96),(R (R Z4917 u15 15) u79 79),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2157 u46 46),Z6751,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u53 Z2808 53),(R Z7358 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4047 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1433 96),(R (R Z5048 u15 15) u79 79),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2243,(R Z6878 u46 46),Z2243,Z2243⟩,⟨Z2999,(R Z7584 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u114 Z899 114),(R Z4208 u102 102),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5333,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2402,Z7057,Z2402,Z2402⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7757,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3368,(R Z7823 u46 46),(R u1 Z17 1)⟩,⟨(R u4 Z973 4),Z4382,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1765,Z5548,Z1765,Z1765⟩,⟨(R (R Z2475 u46 46) u64 64),Z7080,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z199,Z3625,Z199,Z199⟩,⟨Z1120,(R (R Z4787 u78 78) u102 102),Z1120,Z1120⟩,⟨(R u103 Z2025 103),(R Z6517 u46 46),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u114 Z2696 114),Z7254,(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨(R u65 Z428 65),Z3830,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1302,(R (R Z4947 u15 15) u79 79),Z1302,Z1302⟩,⟨Z2181,Z6782,Z2181,Z2181⟩,⟨(R u128 Z2893 128),Z7429,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4087 u15 15) u79 79),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1497,Z5114,Z1497,Z1497⟩,⟨Z2276,Z6934,Z2276,Z2276⟩,⟨Z3072,Z7643,Z3072,Z3072⟩⟩⟩,⟨⟨⟨Z35,Z3422,Z35,Z35⟩,⟨(R u68 Z1010 68),Z4578,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1822 4),Z5785,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2495,Z7125,Z2495,Z2495⟩⟩,⟨⟨Z248,Z3690,Z248,Z248⟩,⟨Z1160,(R (R Z4845 u78 78) u102 102),Z1160,Z1160⟩,⟨(R u103 Z2064 103),(R Z6673 u46 46),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u53 Z2728 53),Z7296,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z482,Z3877,Z482,Z482⟩,⟨Z1336,(R (R (R Z4995 u15 15) u79 79) u102 102),Z1336,Z1336⟩,⟨Z2202,Z6809,Z2202,Z2202⟩,⟨(R u57 Z2926 57),Z7456,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z773,(R (R Z4107 u15 15) u79 79),Z773,Z773⟩,⟨Z1531,Z5198,Z1531,Z1531⟩,⟨Z2306,Z6985,Z2306,Z2306⟩,⟨(R u128 Z3095 128),Z7688,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3493,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1058 117),Z4672,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1860 68),Z5870,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u114 Z2606 114),Z7173,(R u114 Z2606 114),(R u114 Z2606 114)⟩⟩,⟨⟨Z334,Z3735,Z334,Z334⟩,⟨Z1195,(R Z4897 u78 78),Z1195,Z1195⟩,⟨(R u121 Z2115 121),Z6737,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2753,Z7333,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z551 4),(R Z3979 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u27 Z1365 27),(R (R Z5026 u15 15) u79 79),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2230,Z6843,Z2230,Z2230⟩,⟨(R u62 (R u57 Z2947 57) 62),(R Z7518 u46 46),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R Z859 u113 113),Z4158,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u96 Z1637 96),Z5281,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2344,Z7040,Z2344,Z2344⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7737 u46 46),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3551,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1097,(R (R (R Z4750 u15 15) u78 78) u79 79),Z1097,Z1097⟩,⟨(R Z1949 u46 46),(R Z6220 u46 46),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2649,Z7217,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z372 68),Z3789,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1228 96),(R (R Z4923 u15 15) u79 79),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2161 u46 46),Z6759,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u53 Z2821 53),(R Z7373 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4053 u15 15) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1447,(R (R Z5055 u15 15) u79 79),Z1447,Z1447⟩,⟨Z2249,Z6888,Z2249,Z2249⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7592,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u114 Z908 114),Z4226,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1680,(R Z5360 u102 102),Z1680,Z1680⟩,⟨(R (R Z2423 u15 15) u39 39),Z7062,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨(R u128 (R u96 Z3310 96) 128),(R Z7764 u46 46),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,(R Z7837 u46 46),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),Z4406,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1790 u39 39),Z5567,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2482,Z7096,Z2482,Z2482⟩⟩,⟨⟨(R u65 Z208 65),Z3637,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1124,(R Z4798 u78 78),Z1124,Z1124⟩,⟨(R u103 Z2029 103),Z6541,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2701,Z7260,Z2701,Z2701⟩⟩,⟨⟨Z440,Z3840,Z440,Z440⟩,⟨Z1314,(R (R (R Z4967 u15 15) u79 79) u102 102),Z1314,Z1314⟩,⟨Z2185,Z6787,Z2185,Z2185⟩,⟨(R u128 Z2900 128),Z7435,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z655,(R (R Z4091 u15 15) u79 79),Z655,Z655⟩,⟨Z1505,Z5150,Z1505,Z1505⟩,⟨Z2281,Z6952,Z2281,Z2281⟩,⟨(R u128 Z3083 128),Z7647,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3428,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),Z4591,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1831 4),Z5792,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u128 Z2499 128),Z7132,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R Z275 u78 78),Z3707,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1166,(R Z4865 u78 78),Z1166,Z1166⟩,⟨Z2076,Z6719,Z2076,Z2076⟩,⟨(R u53 Z2735 53),Z7301,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z491 u78 78),Z3881,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1340,(R (R (R Z5001 u15 15) u79 79) u102 102),Z1340,Z1340⟩,⟨Z2213,Z6819,Z2213,Z2213⟩,⟨(R u121 Z2930 121),Z7463,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4111 u15 15) u79 79),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u27 Z1564 27),Z5205,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7005 u46 46),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3102,Z7699,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3505,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1065 117),(R (R (R Z4733 u15 15) u78 78) u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1871,Z5985,Z1871,Z1871⟩,⟨(R u114 (R Z2610 u113 113) 114),Z7181,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩⟩,⟨⟨(R u4 Z341 4),Z3750,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1208 u32 32),(R (R Z4905 u15 15) u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2123 121),Z6742,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z7339 u46 46),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u4 Z560 4),(R Z3995 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u27 Z1398 27),(R (R Z5032 u15 15) u79 79),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2235,Z6851,Z2235,Z2235⟩,⟨(R u62 (R u57 Z2953 57) 62),Z7567,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨Z885,Z4174,Z885,Z885⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5288,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2375,Z7044,Z2375,Z2375⟩,⟨(R u128 Z3242 128),(R Z7744 u46 46),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3583,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1102,(R Z4759 u78 78),Z1102,Z1102⟩,⟨(R u103 Z2007 103),Z6309,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2662 u113 113),(R Z7223 u46 46),(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u68 Z379 68),Z3795,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1242 57),(R (R Z4929 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2166,Z6767,Z2166,Z2166⟩,⟨(R u117 Z2843 117),(R Z7392 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z599,(R (R Z4059 u15 15) u79 79),Z599,Z599⟩,⟨(R Z1471 u61 61),Z5063,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2264,(R Z6897 u46 46),Z2264,Z2264⟩,⟨(R u57 Z3013 57),Z7599,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u27 Z926 27),Z4242,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u65 Z1700 65),Z5383,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u103 Z2432 103),Z7066,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3321,(R Z7783 u46 46),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3388,(R Z7849 u46 46),(R u65 Z26 65)⟩,⟨(R u4 Z989 4),(R Z4478 u102 102),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z1797 103),Z5585,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u128 Z2486 128),Z7108,(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨(R u65 Z218 65),Z3644,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1128,(R Z4822 u78 78),Z1128,Z1128⟩,⟨Z2044,(R Z6556 u46 46),Z2044,Z2044⟩,⟨(R u114 Z2706 114),(R Z7274 u46 46),(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨Z453,Z3860,Z453,Z453⟩,⟨Z1320,(R (R Z4972 u15 15) u79 79),Z1320,Z1320⟩,⟨Z2189,Z6791,Z2189,Z2189⟩,⟨(R u128 Z2905 128),Z7441,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z663,(R (R Z4095 u15 15) u79 79),Z663,Z663⟩,⟨(R u62 Z1509 62),Z5161,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2287,Z6968,Z2287,Z2287⟩,⟨Z3087,(R Z7656 u46 46),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3469,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1030 53),Z4606,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u4 Z1837 4),Z5813,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7141 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z3722,(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1176,(R Z4873 u78 78),Z1176,Z1176⟩,⟨(R u57 Z2089 57),Z6725,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2741 117),Z7305,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3885,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u27 Z1346 27),(R (R Z5016 u15 15) u79 79),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2220,(R Z6825 u46 46),Z2220,Z2220⟩,⟨(R u121 Z2935 121),(R Z7475 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z811,(R (R Z4119 u15 15) u79 79),Z811,Z811⟩,⟨(R (R Z1577 u15 15) u32 32),Z5228,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2323,(R Z7018 u46 46),Z2323,Z2323⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R Z7719 u46 46),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3531,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1076,(R (R (R (R Z4739 u15 15) u78 78) u79 79) u102 102),Z1076,Z1076⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z6088 u46 46),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2634,Z7191,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z351 4),Z3756,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1216 96),(R (R Z4912 u15 15) u79 79),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2131,Z6746,Z2131,Z2131⟩,⟨(R u117 Z2783 117),Z7353,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4022 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1410,(R (R Z5038 u15 15) u79 79),Z1410,Z1410⟩,⟨Z2239,(R Z6865 u46 46),Z2239,Z2239⟩,⟨(R u121 Z2976 121),Z7575,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z892,Z4190,Z892,Z892⟩,⟨(R u128 (R u96 Z1648 96) 128),Z5297,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),Z7053,(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨(R u128 Z3247 128),Z7751,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3591,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1108,(R Z4767 u78 78),Z1108,Z1108⟩,⟨(R u103 Z2011 103),Z6361,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2671,Z7238,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z392 1),Z3801,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),(R (R Z4934 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2173,Z6772,Z2173,Z2173⟩,⟨(R u117 Z2847 117),Z7413,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z619,(R (R Z4067 u15 15) u79 79),Z619,Z619⟩,⟨Z1478,Z5074,Z1478,Z1478⟩,⟨Z2268,Z6906,Z2268,Z2268⟩,⟨(R u121 Z3027 121),Z7618,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z950,Z4274,Z950,Z950⟩,⟨Z1734,Z5399,Z1734,Z1734⟩,⟨(R u103 Z2441 103),Z7071,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3337,(R Z7792 u46 46),Z3337,Z3337⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40595 ok40595)
