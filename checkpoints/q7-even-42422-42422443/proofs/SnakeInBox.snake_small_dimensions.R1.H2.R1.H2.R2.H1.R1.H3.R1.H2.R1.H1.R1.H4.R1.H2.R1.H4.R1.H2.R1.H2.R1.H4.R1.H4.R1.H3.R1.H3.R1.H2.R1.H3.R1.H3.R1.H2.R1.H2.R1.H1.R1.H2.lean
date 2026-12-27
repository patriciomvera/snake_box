import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s34121 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244337) (lf 108862389141536) (lf 90117)) (node (lf 8486285992611741450374) (lf 1117012563281772634) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286981) (lf 1035945568885194830) (lf 5973286981) (lf 5973286981)) (node (lf 136904835916005) (lf 6493920523659648335884) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1384593) (lf 3309929) (lf 101166881374256) (lf 1384593)) (node (lf 34637770711055) (lf 8043564137036567134252) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728595) (lf 9372081016405773746266) (lf 1728595) (lf 1728595)) (node (lf 7584211023) (lf 6125012664882062114830) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013723795) (lf 95666437734446) (lf 999913479639531588) (lf 12013723795)) (node (lf 33538930286613) (lf 1026922981299617838) (lf 33538930286613) (lf 33538930286613)) (node (lf 1008925627905540248) (lf 1022405086275698708) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121131109) (lf 6789122476433113088020) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214780943) (lf 131953878687856) (lf 2214780943) (lf 2214780943)) (node (lf 68723570810925) (lf 9150566944242804670516) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025113761) (lf 96763667513392) (lf 123710025113761) (lf 123710025113761)) (node (lf 14020088513050675216444) (lf 7674701301061115166742) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1204359) (lf 3342663) (lf 7010555471708161441828) (lf 1204359)) (node (lf 11879653541) (lf 1135030260460388448) (lf 11879653541) (lf 11879653541)) (node (lf 1663051) (lf 1035953265466703950) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 7231862344203410636812) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11476885643) (lf 3424627) (lf 12348522552) (lf 11476885643)) (node (lf 8781505959783715651750) (lf 1026922981165400108) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544308438262711205956) (lf 9150666049822886068324) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 62129856913489) (lf 999887087736193038) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1253401) (lf 1135002771930857477) (lf 999920077514702928) (lf 1253401)) (node (lf 1098979476296204436) (lf 9150548926545760272430) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122610245001371) (lf 1022425977131155478) (lf 122610245001371) (lf 122610245001371)) (node (lf 2023543) (lf 96766955749396) (lf 2023543) (lf 2023543))) (node (node (lf 15100813465) (lf 123151745400837) (lf 15100813465) (lf 15100813465)) (node (lf 12819308721) (lf 9372062981116543303732) (lf 12819308721) (lf 12819308721)) (node (lf 57731139018789) (lf 16845832248) (lf 57731139018789) (lf 57731139018789)) (node (lf 1148555360443678942) (lf 127553416003606) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1220741) (lf 3473749) (lf 7674728330355460833316) (lf 1220741)) (node (lf 6862972516324592599178) (lf 1135032459483644004) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6241689613) (lf 8486484176279750525014) (lf 6241689613) (lf 6241689613)) (node (lf 1941707) (lf 104463000387596) (lf 1941707) (lf 1941707))) (node (node (lf 1187857) (lf 3359103) (lf 1044939574134423612) (lf 1187857)) (node (lf 132503030849709) (lf 8855419034664868462636) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610110881943) (lf 1022401787203895308) (lf 122610110881943) (lf 122610110881943)) (node (lf 8892402629997261095088) (lf 122055320633358) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12416393365) (lf 1026919680013271092) (lf 12416393365) (lf 12416393365)) (node (lf 1107989974287270038) (lf 9298185929530488422446) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1024093) (lf 16845586458) (lf 1024093) (lf 1024093)) (node (lf 2023639) (lf 999913476418306068) (lf 2023639) (lf 2023639))) (node (node (lf 29140078370853) (lf 138546787237895) (lf 29140078370853) (lf 29140078370853)) (node (lf 14161633475) (lf 1135024766324801622) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 1022438074980466758) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195149) (lf 999903581216161818) (lf 3195149) (lf 3195149)))) (node (node (node (lf 204817) (lf 3408225) (lf 14899511332) (lf 204817)) (node (lf 130304007577765) (lf 1135039056553410672) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510223439) (lf 9150593986731289870426) (lf 6510223439) (lf 6510223439)) (node (lf 8389501029) (lf 5682263785514463297550) (lf 8389501029) (lf 8389501029))) (node (node (lf 11879456909) (lf 981879285692973100) (lf 107764890763326) (lf 11879456909)) (node (lf 12550840499) (lf 9150666019036560490540) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769431) (lf 1022398488803180558) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007267) (lf 8117504219226196017166) (lf 2007267) (lf 2007267))) (node (node (lf 10403094669) (lf 117660227125253) (lf 10403094669) (lf 10403094669)) (node (lf 1515673) (lf 1035930180957028404) (lf 1515673) (lf 1515673)) (node (lf 1843297) (lf 1022413883442593828) (lf 1843297) (lf 1843297)) (node (lf 1121531563521933496) (lf 6125039690877872898070) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8412526037914533249156) (lf 1135024762163740679) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821732469624815622) (lf 1080989267377651812) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243941) (lf 16846094424) (lf 62129454243941) (lf 62129454243941)) (node (lf 3490079) (lf 7674638256163890004000) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 286727) (lf 3211577) (lf 114359947362336) (lf 286727)) (node (lf 3825541159) (lf 1135026961187028999) (lf 3825541159) (lf 3825541159)) (node (lf 7047159881) (lf 1144031961552699470) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404841) (lf 999880490532110348) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1646761) (lf 3457387) (lf 104465416306736) (lf 1646761)) (node (lf 91277957943850287122169870) (lf 9150368781461153497132) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14698602707) (lf 8855473106447699329120) (lf 14698602707) (lf 14698602707)) (node (lf 7449927727) (lf 7969687072256372719630) (lf 7449927727) (lf 7449927727))) (node (node (lf 7748434236364146507923) (lf 981880382318559239) (lf 120959433146436) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 1135009372356706350) (lf 101716973740197) (lf 101716973740197)) (node (lf 1117015867454455960) (lf 124804502355988) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1024117) (lf 999887088138846228) (lf 1024117) (lf 1024117))) (node (node (lf 4228079639) (lf 138550948364293) (lf 4228079639) (lf 4228079639)) (node (lf 1564735) (lf 9298167918430513791028) (lf 1564735) (lf 1564735)) (node (lf 123709622460577) (lf 1022438073504071728) (lf 123709622460577) (lf 123709622460577)) (node (lf 1139548161054703836) (lf 104463671476246) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1335435) (lf 3457357) (lf 8117396144929766834212) (lf 1335435)) (node (lf 15637815465) (lf 1035953267547095140) (lf 15637815465) (lf 15637815465)) (node (lf 6107521091) (lf 1080990361923141710) (lf 6107521091) (lf 6107521091)) (node (lf 909421) (lf 999889286625263628) (lf 909421) (lf 909421))) (node (node (lf 3020038157) (lf 3424633) (lf 7674728341350577111096) (lf 3020038157)) (node (lf 8781505959233624260750) (lf 1135009372222488620) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308438262308438036) (lf 9372081021903331885156) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 111225344864161882050265136) (lf 738668408241160206) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5972893719) (lf 1144009971319816197) (lf 999920078051573848) (lf 5972893719)) (node (lf 12819308695) (lf 8855419035764380090414) (lf 12819308695) (lf 12819308695)) (node (lf 9224362949183415074970) (lf 124809469149206) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8523800679) (lf 855765297222090772) (lf 8523800679) (lf 8523800679))) (node (node (lf 15100813465) (lf 125353386082382) (lf 15100813465) (lf 15100813465)) (node (lf 104465954111648) (lf 125356808634446) (lf 104465954111648) (lf 104465954111648)) (node (lf 130307766132933) (lf 811068) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195139) (lf 7674566195271317061658) (lf 3195139) (lf 3195139)))) (node (node (node (lf 122887) (lf 3424599) (lf 8560172045895129923620) (lf 122887)) (node (lf 24741897609229) (lf 1080990363332509798) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124504285802479628) (lf 8855446079352376918102) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 1958091) (lf 999907978323214348) (lf 1958091) (lf 1958091))) (node (node (lf 5435957263) (lf 3473791) (lf 1044942872669356092) (lf 5435957263)) (node (lf 11879686313) (lf 8412724198492798189612) (lf 11879686313) (lf 11879686313)) (node (lf 122609976533143) (lf 1022413881831981068) (lf 122609976533143) (lf 122609976533143)) (node (lf 974965) (lf 7969849201842958352398) (lf 974965) (lf 974965))) (node (node (lf 14564139161) (lf 1080962875541815348) (lf 14564139161) (lf 14564139161)) (node (lf 1515577) (lf 9298194936729743179822) (lf 1515577) (lf 1515577)) (node (lf 16980386013) (lf 1022418281220735008) (lf 16980386013) (lf 16980386013)) (node (lf 13872496543863466164280) (lf 120956211920916) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88253503491431971867082756) (lf 139647037456462) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 827461) (lf 1035947773545726042) (lf 827461) (lf 827461)) (node (lf 108203214782563297027211302) (lf 16845946950) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162383) (lf 114359544709146) (lf 3162383) (lf 3162383)))) (node (node (node (lf 598057) (lf 3514795) (lf 96768163708966) (lf 598057)) (node (lf 1062946280693907596) (lf 1135043454465704056) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7583965257) (lf 9150612001129799385178) (lf 7583965257) (lf 7583965257)) (node (lf 8389500973) (lf 81373390077966) (lf 8389500973) (lf 8389500973))) (node (node (lf 14027202705) (lf 1035922479140667397) (lf 114361960628286) (lf 14027202705)) (node (lf 1466531) (lf 9372080991117006307372) (lf 1466531) (lf 1466531)) (node (lf 8120901657) (lf 1022408384407977998) (lf 8120901657) (lf 8120901657)) (node (lf 2023651) (lf 118756785979406) (lf 2023651) (lf 2023651))) (node (node (lf 14832378005) (lf 119859250782298) (lf 14832378005) (lf 14832378005)) (node (lf 12416622761) (lf 1144016572014116916) (lf 12416622761) (lf 12416622761)) (node (lf 53332287299617) (lf 1130511269615927332) (lf 53332287299617) (lf 53332287299617)) (node (lf 1121530463204868280) (lf 7969714098252183502870) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 56628003282983) (lf 1008926169741606917) (lf 56628003282983) (lf 56628003282983)) (node (lf 127008023044291) (lf 1080990366889279590) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642343) (lf 16846127196) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195173) (lf 101165807632416) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548883) (lf 3244349) (lf 120957017227296) (lf 548883)) (node (lf 7046766629) (lf 1026943869403299936) (lf 7046766629) (lf 7046766629)) (node (lf 15638012103) (lf 1117012562409111630) (lf 15638012103) (lf 15638012103)) (node (lf 132506789388489) (lf 84671790792716) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1812045835) (lf 3375473) (lf 114361021104176) (lf 1812045835)) (node (lf 105015240155303) (lf 8043591158634331406380) (lf 105015240155303) (lf 105015240155303)) (node (lf 14698569875) (lf 9298240000213807661152) (lf 14698569875) (lf 14698569875)) (node (lf 16175194343) (lf 6051252710184853962766) (lf 16175194343) (lf 16175194343))) (node (node (lf 12147925139) (lf 1035923580733145134) (lf 999917877820325958) (lf 12147925139)) (node (lf 134702591025317) (lf 1026916379263615022) (lf 134702591025317) (lf 134702591025317)) (node (lf 12765696388745191309338) (lf 1022435872601735188) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 958517) (lf 7231862348601457147924) (lf 958517) (lf 958517))) (node (node (lf 1288063580436119566) (lf 139650460008453) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 17114325179) (lf 9150611980239078457396) (lf 17114325179) (lf 17114325179)) (node (lf 1013430876934635680) (lf 124806918275128) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 1139548161054703836) (lf 108861718052886) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1597603) (lf 3440975) (lf 882795691481989156) (lf 1597603)) (node (lf 11745468587) (lf 1080989262411497479) (lf 11745468587) (lf 11745468587)) (node (lf 119860392116362) (lf 1117024657037197390) (lf 119860392116362) (lf 119860392116362)) (node (lf 909387) (lf 96766418878476) (lf 909387) (lf 909387))) (node (node (lf 774698310208405636) (lf 3187075) (lf 8117504242315940200504) (lf 774698310208405636)) (node (lf 62125695688749) (lf 1026915279751987244) (lf 62125695688749) (lf 62125695688749)) (node (lf 12618104419557713788998) (lf 9298276032309361573990) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 132507192074417) (lf 90169483231246) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3825475609) (lf 98964972617780) (lf 127558113624156) (lf 3825475609)) (node (lf 12819259543) (lf 8412724199592309817390) (lf 12819259543) (lf 12819259543)) (node (lf 6510321755) (lf 1022405086678351898) (lf 6510321755) (lf 6510321755)) (node (lf 16712130791) (lf 9932603412) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422871587) (lf 131948912164869) (lf 3422871587) (lf 3422871587)) (node (lf 104465954111648) (lf 138550948364366) (lf 104465954111648) (lf 104465954111648)) (node (lf 128108474179749) (lf 1022424880303865918) (lf 128108474179749) (lf 128108474179749)) (node (lf 3547567) (lf 87971265249306) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1171591) (lf 3293529) (lf 8117504231320823922724) (lf 1171591)) (node (lf 33538393350157) (lf 1135033558256893957) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535523106831) (lf 9150666042126304673878) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056363) (lf 114358605185036) (lf 2056363) (lf 2056363))) (node (node (lf 3288604689) (lf 136348502523909) (lf 122059749982268) (lf 3288604689)) (node (lf 132503030833297) (lf 9371954890327439704108) (lf 132503030833297) (lf 132503030833297)) (node (lf 8191327264458147414166) (lf 1130511268005314572) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974899) (lf 7674728318260832927758) (lf 974899) (lf 974899))) (node (node (lf 14698111123) (lf 1135006070465789957) (lf 14698111123) (lf 14698111123)) (node (lf 1405189058262892568) (lf 9298276001523035996206) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 140202833862871) (lf 1022431475360464928) (lf 140202833862871) (lf 140202833862871)) (node (lf 136905775456473) (lf 6125012669280108625942) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 125905424130211) (lf 1026938371845161046) (lf 125905424130211) (lf 125905424130211)) (node (lf 1026930679425286276) (lf 1144034164602814554) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407143297191) (lf 1044959922079203408) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277077) (lf 127553684439066) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1253511) (lf 3457381) (lf 11140562982) (lf 1253511)) (node (lf 26941189349415) (lf 1144050653720461432) (lf 26941189349415) (lf 26941189349415)) (node (lf 132506252353737) (lf 9150621008329054142554) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175177901) (lf 7010438366023221690382) (lf 16175177901) (lf 16175177901))) (node (node (lf 1812111379) (lf 1116987274648551468) (lf 120959030493246) (lf 1812111379)) (node (lf 1482805) (lf 8855247898978539700270) (lf 1482805) (lf 1482805)) (node (lf 123709622509769) (lf 1022435872199081998) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056403) (lf 127552879132686) (lf 2056403) (lf 2056403))) (node (node (lf 990879889287708812) (lf 125356808634373) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 16711622809) (lf 1144013269854961716) (lf 16711622809) (lf 16711622809)) (node (lf 1585320401323032608) (lf 1022413883576811558) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 1007707) (lf 90170020102166) (lf 1007707) (lf 1007707))) (node (node (lf 10847144907794660253702) (lf 1026940570734198874) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1035945575462789254) (lf 1117024661466447984) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66527500738633) (lf 5903597691702104670220) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309863) (lf 8117423164328507850784) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 8560036937906308562980) (lf 1204357)) (node (lf 11342766245) (lf 1080987064797626464) (lf 11342766245) (lf 11342766245)) (node (lf 14564335817) (lf 1080987063388209230) (lf 14564335817) (lf 14564335817)) (node (lf 136905372803273) (lf 8117288045344570212364) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624254603) (lf 3482023) (lf 127555160834096) (lf 13624254603)) (node (lf 131403519221903) (lf 102266124746796) (lf 131403519221903) (lf 131403519221903)) (node (lf 6241853509) (lf 9372081019704308629600) (lf 6241853509) (lf 6241853509)) (node (lf 16040911023) (lf 7231844330904412749838) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256777027746147745798) (lf 1080959577141149742) (lf 14899789894) (lf 10256777027746147745798)) (node (lf 1098979476296319140) (lf 1135002771931119662) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122610379350171) (lf 15234924564) (lf 122610379350171) (lf 122610379350171)) (node (lf 16980549861) (lf 8560027921910960783380) (lf 16980549861) (lf 16980549861))) (node (node (lf 6509830169) (lf 117656804573262) (lf 6509830169) (lf 6509830169)) (node (lf 12819325103) (lf 9371981916323250487348) (lf 12819325103) (lf 12819325103)) (node (lf 1892579) (lf 1022431476971077688) (lf 1892579) (lf 1892579)) (node (lf 1720444884832141374) (lf 118757322850326) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 172037) (lf 3260753) (lf 11006345252) (lf 172037)) (node (lf 12550791339) (lf 1117018059967332359) (lf 12550791339) (lf 12550791339)) (node (lf 6241738765) (lf 1144050653250650190) (lf 6241738765) (lf 6241738765)) (node (lf 109412288176133264657432618) (lf 101164465455116) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 783705509597364358) (lf 3416479) (lf 14899675192) (lf 783705509597364358)) (node (lf 11216124826914795126800) (lf 9150548925446248644652) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311441748167) (lf 9372081028500401651824) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507057660081) (lf 96766553096206) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805780631) (lf 981883683873701940) (lf 10805780631) (lf 10805780631)) (node (lf 16577454231) (lf 9371954891426951331886) (lf 16577454231) (lf 16577454231)) (node (lf 8389369947) (lf 1022438072027676698) (lf 8389369947) (lf 8389369947)) (node (lf 17114783959) (lf 999906879348441108) (lf 17114783959) (lf 17114783959))) (node (node (lf 11476983971) (lf 136348368306254) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 1026938375267713110) (lf 13624713411) (lf 13624713411)) (node (lf 8707908163813707907236) (lf 15235317828) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227913) (lf 101165404979226) (lf 3227913) (lf 3227913)))) (node (node (node (lf 139269) (lf 3473755) (lf 999917875538624548) (lf 139269)) (node (lf 90673421184014633310388236) (lf 1117024657909678192) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100949364581849158054887438) (lf 9372081014206750490710) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584194661) (lf 120955675049996) (lf 7584194661) (lf 7584194661))) (node (node (lf 10805715087) (lf 810742499852582956) (lf 122060555386940) (lf 10805715087)) (node (lf 1466419) (lf 9298185928430976794668) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 1022438071088152588) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 679987) (lf 8117459183229922230286) (lf 679987) (lf 679987))) (node (node (lf 981886983751221386) (lf 1144013270325116980) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1515701) (lf 963872586918969396) (lf 1515701) (lf 1515701)) (node (lf 1144037465621479638) (lf 1044959918857977888) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 136905641238713) (lf 7969687076654419230742) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 125905692598437) (lf 1080981567373705302) (lf 125905692598437) (lf 125905692598437)) (node (lf 56630687899719) (lf 1117015865373425760) (lf 56630687899719) (lf 56630687899719)) (node (lf 8781695141208057757862) (lf 122060287008856) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227927) (lf 90170691190816) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1253509) (lf 3408231) (lf 118758396592166) (lf 1253509)) (node (lf 26941189316623) (lf 1144052852743716988) (lf 26941189316623) (lf 26941189316623)) (node (lf 131955422724240) (lf 9298239996915272777818) (lf 131955422724240) (lf 131955422724240)) (node (lf 1135039063399366828) (lf 8117243010447808053262) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 10403094675) (lf 810743599364210734) (lf 8117459212916736180292) (lf 10403094675)) (node (lf 33538661834789) (lf 102266258964526) (lf 33538661834789) (lf 33538661834789)) (node (lf 136903762043033) (lf 1044959917650018318) (lf 136903762043033) (lf 136903762043033)) (node (lf 1728691) (lf 82473304375316) (lf 1728691) (lf 1728691))) (node (node (lf 120957017686156) (lf 126456320548966) (lf 120957017686156) (lf 120957017686156)) (node (lf 1126004372998078618) (lf 9371909858729212428340) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025212113) (lf 1022438072832983078) (lf 123710025212113) (lf 123710025212113)) (node (lf 2056379) (lf 8117396137233185439766) (lf 2056379) (lf 2056379))) (node (node (lf 11745419427) (lf 1035947770123173978) (lf 11745419427) (lf 11745419427)) (node (lf 5436416071) (lf 1144050657277231224) (lf 5436416071) (lf 5436416071)) (node (lf 108807751456828358694338600) (lf 8117206980551277395980) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522861) (lf 7674728328156437577760) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 286725) (lf 3309873) (lf 7969930276531855818784) (lf 286725)) (node (lf 1384489) (lf 1117012563415990362) (lf 1384489) (lf 1384489)) (node (lf 7047028805) (lf 1080981565829988430) (lf 7047028805) (lf 7047028805)) (node (lf 128108608659657) (lf 666609714691473420) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1646737) (lf 3359083) (lf 882802288551755824) (lf 1646737)) (node (lf 61027123585039) (lf 8264925065921484406828) (lf 61027123585039) (lf 61027123585039)) (node (lf 712787) (lf 8855464099248444571744) (lf 712787) (lf 712787)) (node (lf 7584210991) (lf 7010456380421731205134) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161207443) (lf 95666571952174) (lf 114362363281476) (lf 14161207443)) (node (lf 31339638464533) (lf 1035930180554375214) (lf 31339638464533) (lf 31339638464533)) (node (lf 1117015867454570648) (lf 1022407285298987028) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 991349) (lf 720657308266528788) (lf 991349) (lf 991349))) (node (node (lf 4228128791) (lf 136351925075973) (lf 4228128791) (lf 4228128791)) (node (lf 173726931255340) (lf 9371927873127721943092) (lf 173726931255340) (lf 173726931255340)) (node (lf 123709890961617) (lf 124806381404208) (lf 123709890961617) (lf 123709890961617)) (node (lf 14020088513050138345532) (lf 7969849206241004863510) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1335431) (lf 3375437) (lf 8560081973902582349860) (lf 1335431)) (node (lf 12416524453) (lf 1144037459580928096) (lf 12416524453) (lf 12416524453)) (node (lf 647243) (lf 1117018059967332430) (lf 647243) (lf 647243)) (node (lf 9150634525732254580904) (lf 7674584201973245181964) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13624369291) (lf 3252619) (lf 8117423177522647384120) (lf 13624369291)) (node (lf 8781442908838841073806) (lf 1035930180420157484) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12544200349672228290580) (lf 9372026978707803340900) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 62129454063665) (lf 87970459942926) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1677910037) (lf 1135002772535476270) (lf 120960238452816) (lf 1677910037)) (node (lf 12416606375) (lf 9298122879135705120814) (lf 12416606375) (lf 12416606375)) (node (lf 9224371956933029675210) (lf 1022431474689376278) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8523817079) (lf 7010591491709087449108) (lf 8523817079) (lf 8523817079))) (node (node (lf 1319057) (lf 123154362794062) (lf 1319057) (lf 1319057)) (node (lf 12819308705) (lf 9372080995515052818484) (lf 12819308705) (lf 12819308705)) (node (lf 107598678076773038304280644) (lf 124807723647036) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 1148555360443678910) (lf 6125039693076896153626) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1351813) (lf 3490133) (lf 7969876235535350530084) (lf 1351813)) (node (lf 1417261) (lf 1144039658134208517) (lf 1417261) (lf 1417261)) (node (lf 12249124504285802479684) (lf 8855419057754612645974) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1941675) (lf 7969876222341210996748) (lf 1941675) (lf 1941675))) (node (node (lf 1140973581) (lf 3383707) (lf 12751192124) (lf 1140973581)) (node (lf 11879702697) (lf 9150566939844758159404) (lf 11879702697) (lf 11879702697)) (node (lf 119311441649815) (lf 1022405085738827788) (lf 119311441649815) (lf 119311441649815)) (node (lf 1085498367919390896) (lf 9529950222) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14563877013) (lf 1026919677798285319) (lf 14563877013) (lf 14563877013)) (node (lf 1107986675349635222) (lf 9371972905825460846638) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 139103322218715) (lf 1022407286104293408) (lf 139103322218715) (lf 139103322218715)) (node (lf 2039929) (lf 114359142055956) (lf 2039929) (lf 2039929))) (node (node (lf 55528357437477) (lf 138547525812302) (lf 55528357437477) (lf 55528357437477)) (node (lf 8338874188302428700867) (lf 1144031965579558998) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 65427854647335) (lf 124809469542470) (lf 65427854647335) (lf 65427854647335)) (node (lf 3244301) (lf 104463939911706) (lf 3244301) (lf 3244301)))) (node (node (node (lf 335889) (lf 3440993) (lf 127554355527716) (lf 335889)) (node (lf 792728653582860428) (lf 1144046255204073477) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7583965263) (lf 9298167939321234718810) (lf 7583965263) (lf 7583965263)) (node (lf 893029) (lf 5903624714399380570126) (lf 893029) (lf 893029))) (node (node (lf 14026940557) (lf 1008900880973791237) (lf 108864402407486) (lf 14026940557)) (node (lf 12148170915) (lf 9372026947921477763116) (lf 12148170915) (lf 12148170915)) (node (lf 6510288969) (lf 1022399588314824718) (lf 6510288969) (lf 6510288969)) (node (lf 2007251) (lf 114358739402766) (lf 2007251) (lf 2007251))) (node (node (lf 14832328853) (lf 117660227510358) (lf 14832328853) (lf 14832328853)) (node (lf 2039993) (lf 1080966177230815284) (lf 2039993) (lf 2039993)) (node (lf 53332555800657) (lf 1022418281489170468) (lf 53332555800657) (lf 53332555800657)) (node (lf 1121531563521802424) (lf 7010483406417541988374) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 8412526040113556504708) (lf 1135024762902249558) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118210990497987) (lf 1117018064396681316) (lf 118210990497987) (lf 118210990497987)) (node (lf 66527500755045) (lf 124809469722716) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211553) (lf 96767761055776) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 155659) (lf 3227961) (lf 999917875270189088) (lf 155659)) (node (lf 7046766631) (lf 1135026961925505114) (lf 7046766631) (lf 7046766631)) (node (lf 13490512069) (lf 1008926169741606990) (lf 13490512069) (lf 13490512069)) (node (lf 136904835915977) (lf 81373255860236) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7379454317793767374980) (lf 3506539) (lf 107763951239216) (lf 7379454317793767374980)) (node (lf 91277957943850287122137102) (lf 9297942734051098345516) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430134467) (lf 9150621011627589025888) (lf 14430134467) (lf 14430134467)) (node (lf 8523735119) (lf 8117261024846317568014) (lf 8523735119) (lf 8523735119))) (node (node (lf 1220629) (lf 1008901983103090734) (lf 14899773508) (lf 1220629)) (node (lf 101716973740181) (lf 1144016571611463726) (lf 101716973740181) (lf 101716973740181)) (node (lf 1794139) (lf 855765299705135124) (lf 1794139) (lf 1794139)) (node (lf 8389566517) (lf 87970862596116) (lf 8389566517) (lf 8389566517))) (node (node (lf 4228079631) (lf 138550948438140) (lf 4228079631) (lf 4228079631)) (node (lf 8523341871) (lf 9371954894725486215220) (lf 8523341871) (lf 8523341871)) (node (lf 1013431976714764448) (lf 1044959919931719728) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 139105000128748) (lf 7674728322658879438870) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 1597579) (lf 3490125) (lf 8560118002699601379364) (lf 1597579)) (node (lf 15637881001) (lf 1035953267681312868) (lf 15637881001) (lf 15637881001)) (node (lf 6107521035) (lf 1117019159478976590) (lf 6107521035) (lf 6107521035)) (node (lf 893003) (lf 90169349013516) (lf 893003) (lf 893003))) (node (node (lf 9887652990688889487364) (lf 3449251) (lf 107764488110136) (lf 9887652990688889487364)) (node (lf 1450033) (lf 1144016571477245996) (lf 1450033) (lf 1450033)) (node (lf 12544308438262711091220) (lf 9150666050922397696102) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 13577312605488510795824) (lf 7305649321597894688782) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214797333) (lf 1144009971790233646) (lf 120960775323736) (lf 2214797333)) (node (lf 12416508055) (lf 9150566940944269787182) (lf 12416508055) (lf 12416508055)) (node (lf 9224371956382669815962) (lf 1044959918186889238) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8523800663) (lf 990873288056471572) (lf 8523800663) (lf 8523800663))) (node (node (lf 15100813457) (lf 126450682937349) (lf 15100813457) (lf 15100813457)) (node (lf 12752191664) (lf 126456320278606) (lf 12752191664) (lf 12752191664)) (node (lf 130307766132901) (lf 1859644) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227907) (lf 7969714100451206758426) (lf 3227907) (lf 3227907)))) (node (node (node (lf 188423) (lf 3473751) (lf 107763145932836) (lf 188423)) (node (lf 33538124898317) (lf 1080990363466727526) (lf 33538124898317) (lf 33538124898317)) (node (lf 12249124504285399777292) (lf 9298167937122211463254) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 1958059) (lf 108861046964236) (lf 1958059) (lf 1958059))) (node (node (lf 2214731789) (lf 3506559) (lf 13153894460) (lf 2214731789)) (node (lf 132503030833321) (lf 8855446056262632734764) (lf 132503030833321) (lf 132503030833321)) (node (lf 135804653068439) (lf 1022418279878557708) (lf 135804653068439) (lf 135804653068439)) (node (lf 958547) (lf 8117423154432903200782) (lf 958547) (lf 958547))) (node (node (lf 7969822190145161576596) (lf 1116991672560844852) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 66524279119913) (lf 9150666020136072118318) (lf 66524279119913) (lf 66524279119913)) (node (lf 138553499295962) (lf 124805307662368) (lf 138553499295962) (lf 138553499295962)) (node (lf 13872496543863466033208) (lf 14899380244) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 88255274414891845003001860) (lf 981902375437156438) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907571876035) (lf 1080983769819512922) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407277777095) (lf 1022435876628267088) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178773) (lf 118757591285786) (lf 3178773) (lf 3178773)))) (node (node (node (lf 79791760605869320014184452) (lf 3375461) (lf 8560118003799113007142) (lf 79791760605869320014184452)) (node (lf 1062944631225090188) (lf 1135043453861691399) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7584096337) (lf 9298185953719744233562) (lf 7584096337) (lf 7584096337)) (node (lf 892973) (lf 5682272792713718054926) (lf 892973) (lf 892973))) (node (node (lf 7674638256168252850316) (lf 1035922481221517356) (lf 999917877283455038) (lf 7674638256168252850316)) (node (lf 1466515) (lf 837768498414780462) (lf 1466515) (lf 1466515)) (node (lf 66526963769417) (lf 1022413881966198798) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023635) (lf 999920073085517838) (lf 2023635) (lf 2023635))) (node (node (lf 14832377997) (lf 123157785346053) (lf 14832377997) (lf 14832377997)) (node (lf 12416622745) (lf 1008905279020580916) (lf 12416622745) (lf 12416622745)) (node (lf 1585320401323098192) (lf 1022431475628900388) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 2056315) (lf 8117288050842128351254) (lf 2056315) (lf 2056315))) (node (node (lf 10846892702916925472774) (lf 1008926172224684122) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 963880284776317062) (lf 1117019163908309094) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66527500755017) (lf 1859806) (lf 66527500755017) (lf 66527500755017)) (node (lf 3260709) (lf 122056528592928) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 548899) (lf 3309885) (lf 14899478560) (lf 548899)) (node (lf 3825606697) (lf 1035951066443415557) (lf 3825606697) (lf 3825606697)) (node (lf 14027399365) (lf 1135026961187029070) (lf 14027399365) (lf 14027399365)) (node (lf 132506789388457) (lf 6051252709085342334988) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9597722763) (lf 3408241) (lf 118759067680816) (lf 9597722763)) (node (lf 97318524477583) (lf 9150395803058917769260) (lf 97318524477583) (lf 97318524477583)) (node (lf 981902380672499858) (lf 9372026976508780085344) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17114734831) (lf 6125039686479826386958) (lf 17114734831) (lf 17114734831))) (node (node (lf 12147957909) (lf 1035923580867362862) (lf 118760544075846) (lf 12147957909)) (node (lf 134702591025301) (lf 1035923578652573742) (lf 134702591025301) (lf 134702591025301)) (node (lf 104576584816600607743361050) (lf 1022438071625023508) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16980582645) (lf 7674584206371291693076) (lf 16980582645) (lf 16980582645))) (node (node (lf 1288063580436086798) (lf 139650460065918) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 1564847) (lf 9371972909123995729972) (lf 1564847) (lf 1564847)) (node (lf 827491) (lf 855785090914435128) (lf 827491) (lf 827491)) (node (lf 2089087) (lf 7969930271034297679894) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 990882084149493796) (lf 7158066364012550996100)) (node (lf 11611234467) (lf 1080989263955099748) (lf 11611234467) (lf 11611234467)) (node (lf 5436432453) (lf 1135039055815114830) (lf 5436432453) (lf 5436432453)) (node (lf 909355) (lf 7231952416195958210572) (lf 909355) (lf 909355))) (node (node (lf 3154255887) (lf 3219847) (lf 114361557975096) (lf 3154255887)) (node (lf 62125695688721) (lf 1080958476085739564) (lf 62125695688721) (lf 62125695688721)) (node (lf 12618104419557713788950) (lf 9372081023002843512934) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 132507191877809) (lf 6789149494732342476814) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5972959257) (lf 98965106835508) (lf 15571075176) (lf 5972959257)) (node (lf 12013854871) (lf 8855446057362144362542) (lf 12013854871) (lf 12013854871)) (node (lf 68725987057755) (lf 1022408385213284378) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712130775) (lf 999903580813508628) (lf 16712130775) (lf 16712130775))) (node (node (lf 11208532131) (lf 131950321729614) (lf 11208532131) (lf 11208532131)) (node (lf 12349472928) (lf 139650460008526) (lf 12349472928) (lf 12349472928)) (node (lf 134705543946405) (lf 1022435875420307518) (lf 134705543946405) (lf 134705543946405)) (node (lf 3383707) (lf 90170288537626) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1237127) (lf 3359067) (lf 999913477492047908) (lf 1237127)) (node (lf 59926672416781) (lf 1135033558861054054) (lf 59926672416781) (lf 59926672416781)) (node (lf 43435743043599) (lf 9298239994716249522262) (lf 43435743043599) (lf 43435743043599)) (node (lf 1663147) (lf 8117540246923703418892) (lf 1663147) (lf 1663147))) (node (node (lf 5436088337) (lf 138547391594503) (lf 13959299132) (lf 5436088337)) (node (lf 16174686377) (lf 8486529189186280128556) (lf 16174686377) (lf 16174686377)) (node (lf 9076798002144061571222) (lf 1022425976460066828) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007667) (lf 8117450176030667472910) (lf 1007667) (lf 1007667))) (node (node (lf 12550627467) (lf 1135006071070359604) (lf 12550627467) (lf 12550627467)) (node (lf 11511308765289616048152) (lf 9372062977818008420398) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 140202699612375) (lf 1022435873407041568) (lf 140202699612375) (lf 140202699612375)) (node (lf 136905775456441) (lf 7010456384819777716246) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 99517413499043) (lf 1035945571099918422) (lf 99517413499043) (lf 99517413499043)) (node (lf 125357547602052) (lf 1026943872825852000) (lf 125357547602052) (lf 125357547602052)) (node (lf 135805189808295) (lf 15235416144) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293461) (lf 6789140497428692369440) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1384583) (lf 3506533) (lf 104464745218086) (lf 1384583)) (node (lf 34637904994347) (lf 1144050653250650119) (lf 34637904994347) (lf 34637904994347)) (node (lf 132506252353681) (lf 9298194960918998990938) (lf 132506252353681) (lf 132506252353681)) (node (lf 16980484325) (lf 7231799294908138962958) (lf 16980484325) (lf 16980484325))) (node (node (lf 5570207763) (lf 1135001673023848492) (lf 14899724350) (lf 5570207763)) (node (lf 33538930286643) (lf 9150395804158429397038) (lf 33538930286643) (lf 33538930286643)) (node (lf 136904298930391) (lf 1022438071222370318) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056371) (lf 5682272796012252938260) (lf 2056371) (lf 2056371))) (node (node (lf 120957017735316) (lf 125356808904804) (lf 120957017735316) (lf 120957017735316)) (node (lf 105015911276699) (lf 8265105214304626065460) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401054597152) (lf 1022418281623388198) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 2072827) (lf 6789149499130388987926) (lf 2072827) (lf 2072827))) (node (node (lf 11342766243) (lf 1026940570868416602) (lf 11342766243) (lf 11342766243)) (node (lf 1035945575395639430) (lf 1135039059975962736) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500738601) (lf 6051171644292049518604) (lf 66527500738601) (lf 66527500738601)) (node (lf 3375405) (lf 999903581618815008) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 91270471270436) (lf 1335429)) (node (lf 11879653543) (lf 1080987064931844192) (lf 11879653543) (lf 11879653543)) (node (lf 15638077641) (lf 1117015860944044110) (lf 15638077641) (lf 15638077641)) (node (lf 136905372803241) (lf 87970325725196) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10403045515) (lf 3506545) (lf 855785088431390776) (lf 10403045515)) (node (lf 105015105904807) (lf 963872586382098476) (lf 105015105904807) (lf 105015105904807)) (node (lf 6241853461) (lf 8855473108646722584676) (lf 6241853461) (lf 6241853461)) (node (lf 17114718383) (lf 7674566188674247294990) (lf 17114718383) (lf 17114718383))) (node (node (lf 14429659287) (lf 1116988374025961518) (lf 127556637229126) (lf 14429659287)) (node (lf 1098979476296319124) (lf 1144009971320078382) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 121510733439179) (lf 16845537300) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980549813) (lf 90169885884436) (lf 16980549813) (lf 16980549813))) (node (node (lf 6509830161) (lf 119852807864325) (lf 6509830161) (lf 6509830161)) (node (lf 17114325179) (lf 9150666023434607001652) (lf 17114325179) (lf 17114325179)) (node (lf 1859779) (lf 1022435875017654328) (lf 1859779) (lf 1859779)) (node (lf 1720444884832075838) (lf 999920073622388758) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 303109) (lf 3375445) (lf 999903581887250468) (lf 303109)) (node (lf 11745452171) (lf 1117018060974129252) (lf 11745452171) (lf 11745452171)) (node (lf 6241787973) (lf 1144052852273938510) (lf 6241787973) (lf 6241787973)) (node (lf 1958125) (lf 122055186415628) (lf 1958125) (lf 1958125))) (node (node (lf 79174434898054) (lf 3441021) (lf 127555697705016) (lf 79174434898054)) (node (lf 11216124826914795094032) (lf 8265123224305089069100) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311441748119) (lf 9372081032898448162936) (lf 119311441748119) (lf 119311441748119)) (node (lf 132506789224625) (lf 101164599672846) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12416393367) (lf 1008905279020367877) (lf 12416393367) (lf 12416393367)) (node (lf 16577257623) (lf 8486529190285791756334) (lf 16577257623) (lf 16577257623)) (node (lf 794717) (lf 138003608715290) (lf 794717) (lf 794717)) (node (lf 2089207) (lf 107762072190996) (lf 2089207) (lf 2089207))) (node (node (lf 8338730055520019054755) (lf 136348502523982) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 1035945574522470486) (lf 14161584323) (lf 14161584323)) (node (lf 9003056068993060733092) (lf 13154345028) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260681) (lf 122056125939738) (lf 3260681) (lf 3260681)))) (node (node (node (lf 204805) (lf 3490139) (lf 8560262117887677497380) (lf 204805)) (node (lf 90673421238057828838834188) (lf 1117024658043895920) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12322920481182758551566) (lf 8412724223781565628506) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8389533805) (lf 14899314700) (lf 8389533805) (lf 8389533805))) (node (node (lf 11879456911) (lf 102266125197356) (lf 14764703804) (lf 11879456911)) (node (lf 3557187619) (lf 9371972904725949218860) (lf 3557187619) (lf 3557187619)) (node (lf 1777753) (lf 1044959917515800588) (lf 1777753) (lf 1777753)) (node (lf 111830139851395718072385586) (lf 999907978457432078) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805797013) (lf 1144013269854748679) (lf 10805797013) (lf 10805797013)) (node (lf 12416622745) (lf 981886985428484148) (lf 12416622745) (lf 12416622745)) (node (lf 139653010940122) (lf 15235022880) (lf 139653010940122) (lf 139653010940122)) (node (lf 136905641107641) (lf 8117261029244364079126) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 125906229502117) (lf 1117010363385823237) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687948871) (lf 1135030263882940512) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076843046387410583718) (lf 124809469689944) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277079) (lf 6789149504627947126816) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1384581) (lf 3424615) (lf 14899527718) (lf 1384581)) (node (lf 34637904994319) (lf 1144052852877934716) (lf 34637904994319) (lf 34637904994319)) (node (lf 131956429430928) (lf 9372026973210245202010) (lf 131956429430928) (lf 131956429430928)) (node (lf 1957999) (lf 999881590177972238) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 102266259415086) (lf 999907982081310788) (lf 12013707411)) (node (lf 33538661834773) (lf 963872586516316206) (lf 33538661834773) (lf 33538661834773)) (node (lf 136904298930377) (lf 15234875406) (lf 136904298930377) (lf 136904298930377)) (node (lf 9224480056518695862450) (lf 5903651739295679725588) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214813719) (lf 131953878499333) (lf 2214813719) (lf 2214813719)) (node (lf 1126004372998013082) (lf 8265123228703135580212) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123710025212065) (lf 1044959919260631078) (lf 123710025212065) (lf 123710025212065)) (node (lf 2072701) (lf 101165136543766) (lf 2072701) (lf 2072701))) (node (node (lf 127005338427555) (lf 1080983764853276677) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286983) (lf 1144052856300486780) (lf 5973286983) (lf 5973286983)) (node (lf 108807751488355205487591464) (lf 999877191997177868) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3457327) (lf 8117450185926272122912) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 548869) (lf 3522869) (lf 8117504229121800667168) (lf 548869)) (node (lf 2751782949) (lf 1135026961187028997) (lf 2751782949) (lf 2751782949)) (node (lf 5973352521) (lf 1117010363385823310) (lf 5973352521) (lf 5973352521)) (node (lf 136905372803303) (lf 7674512144379207122956) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1384601) (lf 3391851) (lf 1044931877553012784) (lf 1384601)) (node (lf 91277957943850287122169894) (lf 8412499018511429255212) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 745555) (lf 9150612004428334268512) (lf 745555) (lf 745555)) (node (lf 8523735143) (lf 7231817309306648477710) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013756563) (lf 963865986829303854) (lf 118760409858116) (lf 12013756563)) (node (lf 33538661720085) (lf 1080966176828162094) (lf 33538661720085) (lf 33538661720085)) (node (lf 1117012018962432152) (lf 1022413882368851988) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8121131061) (lf 7010483405318030360596) (lf 8121131061) (lf 8121131061))) (node (node (lf 4228128783) (lf 136351925182584) (lf 4228128783) (lf 4228128783)) (node (lf 173731159187508) (lf 8855446060660679245876) (lf 173731159187508) (lf 173731159187508)) (node (lf 123709890961569) (lf 1022424879364341808) (lf 123709890961569) (lf 123709890961569)) (node (lf 114852565098911132447113276) (lf 8117423158830949711894) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1597575) (lf 3391821) (lf 96768029491236) (lf 1597575)) (node (lf 15637749925) (lf 1144037459715145824) (lf 15637749925) (lf 15637749925)) (node (lf 745547) (lf 1135032458745249870) (lf 745547) (lf 745547)) (node (lf 9150666052579047833768) (lf 7969732107153134878732) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7453250302387237781643) (lf 3375481) (lf 104465953177656) (lf 7453250302387237781643)) (node (lf 8781505959783715651726) (lf 1080966176693944364) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12544308438262711205908) (lf 9298276031209849946212) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 13577312605488510992464) (lf 6125057700878335901710) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2214797335) (lf 1135002771930857479) (lf 14899871824) (lf 2214797335)) (node (lf 12416606359) (lf 8265123225404600696878) (lf 12416606359) (lf 12416606359)) (node (lf 9224371956933029675162) (lf 1022435872735952918) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8121147495) (lf 8117396136133673811988) (lf 8121147495) (lf 8121147495))) (node (node (lf 15100813457) (lf 125351037091845) (lf 15100813457) (lf 15100813457)) (node (lf 12819243169) (lf 119859250413646) (lf 12819243169) (lf 12819243169)) (node (lf 107598678076773038304280612) (lf 124808529051708) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 1148555360443547838) (lf 7010483408616565243930) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1613957) (lf 3359063) (lf 8117450188125295378468) (lf 1613957)) (node (lf 26941055131661) (lf 1144039658604183652) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249052440094292082700) (lf 9298140915524447191126) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 1958115) (lf 999906878811570188) (lf 1958115) (lf 1958115))) (node (node (lf 2214731791) (lf 3408255) (lf 936856480001851452) (lf 2214731791)) (node (lf 11879702673) (lf 9298140892434703007788) (lf 11879702673) (lf 11879702673)) (node (lf 122609976631447) (lf 1022407284762116108) (lf 122609976631447) (lf 122609976631447)) (node (lf 1085498367650955440) (lf 7231979438893234110478) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12416458905) (lf 1035926879268028468) (lf 12416458905) (lf 12416458905)) (node (lf 1107989974287171734) (lf 8855473078959908634670) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 15101305051) (lf 1022408385615937568) (lf 15101305051) (lf 15101305051)) (node (lf 66527500640313) (lf 118757188632596) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 55528894308389) (lf 139646433083397) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 1008926175781453914) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 1044959921408114758) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260685) (lf 7969930273233320935450) (lf 3260685) (lf 3260685)))) (node (node (node (lf 598033) (lf 3473761) (lf 6789194543922755797030) (lf 598033)) (node (lf 1062946280693907620) (lf 1144046255673950320) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192783) (lf 9371954915616207143002) (lf 62128917192783) (lf 62128917192783)) (node (lf 7315693613) (lf 6051198666989325418510) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879587985) (lf 1026915281966759980) (lf 7969930293024530235454) (lf 11879587985)) (node (lf 12148170899) (lf 9298276000423524368428) (lf 12148170899) (lf 12148170899)) (node (lf 8120967257) (lf 1022401787338113038) (lf 8120967257) (lf 8120967257)) (node (lf 2007219) (lf 8117540248023215046670) (lf 2007219) (lf 2007219))) (node (node (lf 14832328845) (lf 117660227526742) (lf 14832328845) (lf 14832328845)) (node (lf 16711622825) (lf 1116994974249844788) (lf 16711622825) (lf 16711622825)) (node (lf 53332555800609) (lf 124805576097828) (lf 53332555800609) (lf 53332555800609)) (node (lf 9187586568371679461560) (lf 7231844335302459260950) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8412526040113757855876) (lf 1144031961552699397) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127007083520195) (lf 1135032462906196068) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731273498697) (lf 1044959922884509788) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244321) (lf 828750296393383968) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 286731) (lf 3277113) (lf 118757993938976) (lf 286731)) (node (lf 3288670245) (lf 1144034161046044762) (lf 3288670245) (lf 3288670245)) (node (lf 14027399367) (lf 1035947767908483150) (lf 14027399367) (lf 14027399367)) (node (lf 136904835915945) (lf 8117243009348296425484) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1138699) (lf 3539307) (lf 108863462883376) (lf 1138699)) (node (lf 91277957943849737030778894) (lf 9371729710346070769708) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134419) (lf 9371981940512506298464) (lf 14430134419) (lf 14430134419)) (node (lf 8523735087) (lf 999883789201260558) (lf 8523735087) (lf 8523735087))) (node (node (lf 3556974613) (lf 1026916381478387758) (lf 127556503011396) (lf 3556974613)) (node (lf 99517816152213) (lf 963865983540903982) (lf 99517816152213) (lf 99517816152213)) (node (lf 12765696388745191374922) (lf 1022421578950361108) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 958565) (lf 6493992585651732906004) (lf 958565) (lf 958565))) (node (node (lf 4228046863) (lf 138550948364295) (lf 4228046863) (lf 4228046863)) (node (lf 1564859) (lf 8486529193584326639668) (lf 1564859) (lf 1564859)) (node (lf 1013431976714698912) (lf 15235153968) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 139105000128732) (lf 107762206408726) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 1335443) (lf 3359055) (lf 101166076067876) (lf 1335443)) (node (lf 1400875) (lf 1080989262411497477) (lf 1400875) (lf 1400875)) (node (lf 14698504387) (lf 1135033558256894030) (lf 14698504387) (lf 14698504387)) (node (lf 892971) (lf 91268860657676) (lf 892971) (lf 892971))) (node (node (lf 11610988683) (lf 3473785) (lf 7674737348549831868472) (lf 11610988683)) (node (lf 26941189365801) (lf 981879282807193644) (lf 26941189365801) (lf 26941189365801)) (node (lf 1761367) (lf 9298240003512342544486) (lf 1761367) (lf 1761367)) (node (lf 13577312604388730732592) (lf 7674584203072756809742) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3825410069) (lf 1144009971924451374) (lf 14899937368) (lf 3825410069)) (node (lf 16577405079) (lf 9298140893534214635566) (lf 16577405079) (lf 16577405079)) (node (lf 1810525) (lf 15234940950) (lf 1810525) (lf 1810525)) (node (lf 7986798679) (lf 122055723286548) (lf 7986798679) (lf 7986798679))) (node (node (lf 2617548835) (lf 126452763508814) (lf 2617548835) (lf 2617548835)) (node (lf 12752191648) (lf 131953878499406) (lf 12752191648) (lf 12752191648)) (node (lf 134705812644037) (lf 1007676) (lf 134705812644037) (lf 134705812644037)) (node (lf 3416479) (lf 8117288053041151606810) (lf 3416479) (lf 3416479)))) (node (node (node (lf 319495) (lf 3490135) (lf 108862657576996) (lf 319495)) (node (lf 33538393350181) (lf 1117019160351539302) (lf 33538393350181) (lf 33538393350181)) (node (lf 12249124504285802430476) (lf 9371954913417183887446) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 1859787) (lf 8117504218126684389388) (lf 1859787) (lf 1859787))) (node (node (lf 3288473613) (lf 98965106622469) (lf 13288128572) (lf 3288473613)) (node (lf 11879686289) (lf 9150593961442522431532) (lf 11879686289) (lf 11879686289)) (node (lf 135804116066455) (lf 124803965485068) (lf 135804116066455) (lf 135804116066455)) (node (lf 974947) (lf 999903580410855438) (lf 974947) (lf 974947))) (node (node (lf 1269787) (lf 1116991671687872519) (lf 1269787) (lf 1269787)) (node (lf 66524279119897) (lf 9298239972726016966702) (lf 66524279119897) (lf 66524279119897)) (node (lf 123710025195735) (lf 1022424878290599968) (lf 123710025195735) (lf 123710025195735)) (node (lf 113643491687329514818043960) (lf 127553281785876) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 88255274414894044026257412) (lf 1008923970718318597) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 109964384813188) (lf 1117012566838542426) (lf 109964384813188) (lf 109964384813188)) (node (lf 131407277777063) (lf 1022438075651555408) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195157) (lf 999920073890824218) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1106053) (lf 3391845) (lf 101166210285606) (lf 1106053)) (node (lf 1062946280693858444) (lf 1135043454599921784) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62128917192777) (lf 9371972930014716657754) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177957) (lf 5903633721598635327502) (lf 16175177957) (lf 16175177957))) (node (node (lf 1204243) (lf 1080958477495304236) (lf 118760007204926) (lf 1204243)) (node (lf 12550824099) (lf 8264952088618760306734) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769369) (lf 1022425976594284558) (lf 66526963769369) (lf 66526963769369)) (node (lf 2023603) (lf 120955809267726) (lf 2023603) (lf 2023603))) (node (node (lf 14832279693) (lf 123157785649248) (lf 14832279693) (lf 14832279693)) (node (lf 16711622837) (lf 1080962874132250676) (lf 16711622837) (lf 16711622837)) (node (lf 12986944727638820388896) (lf 1044959919126413348) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 1024123) (lf 999887088273063958) (lf 1024123) (lf 1024123))) (node (node (lf 88859811084653856798556166) (lf 1008926172358901850) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035937878814244998) (lf 1135033562417823846) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500754985) (lf 2056414) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309861) (lf 10737909792) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 127554087092256) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 1035951068658057312) (lf 7046832169) (lf 7046832169)) (node (lf 14564270277) (lf 1144034160575987790) (lf 14564270277) (lf 14564270277)) (node (lf 136904835899593) (lf 7231844329804901122060) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10403029131) (lf 3441009) (lf 120958090969136) (lf 10403029131)) (node (lf 131403519221927) (lf 9297969755648862617644) (lf 131403519221927) (lf 131403519221927)) (node (lf 5973368901) (lf 9298276029010826690656) (lf 5973368901) (lf 5973368901)) (node (lf 16175194287) (lf 6493974567954688507918) (lf 16175194287) (lf 16175194287))) (node (node (lf 810731505810817156) (lf 1080959575597105157) (lf 999920076843614278) (lf 810731505810817156)) (node (lf 134702322458773) (lf 1080959575597367342) (lf 134702322458773) (lf 134702322458773)) (node (lf 12765696388194831515674) (lf 124809469132820) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16712114405) (lf 8117306064141126238228) (lf 16712114405) (lf 16712114405))) (node (node (lf 1288063580033433614) (lf 139650460008455) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 2089151) (lf 8855473082258443518004) (lf 2089151) (lf 2089151)) (node (lf 843875) (lf 1022424879901212728) (lf 843875) (lf 843875)) (node (lf 1720444884832141422) (lf 8117504223624242528278) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1089541) (lf 3490127) (lf 122056797028388) (lf 1089541)) (node (lf 12550774955) (lf 1117018059967332357) (lf 12550774955) (lf 12550774955)) (node (lf 6241738821) (lf 1144046255204073550) (lf 6241738821) (lf 6241738821)) (node (lf 811083) (lf 7305739392490930634764) (lf 811083) (lf 811083))) (node (node (lf 5301985295) (lf 3375485) (lf 118759604551736) (lf 5301985295)) (node (lf 62125695672337) (lf 1144008871808450604) (lf 62125695672337) (lf 62125695672337)) (node (lf 12618104419007622332438) (lf 9298276037806919712880) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 132507057856721) (lf 91268994875406) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5973155865) (lf 963869285229969460) (lf 5973155865) (lf 5973155865)) (node (lf 12819161239) (lf 9150593962542034059310) (lf 12819161239) (lf 12819161239)) (node (lf 761947) (lf 1022431474957811738) (lf 761947) (lf 761947)) (node (lf 2040055) (lf 104463537258516) (lf 2040055) (lf 2040055))) (node (node (lf 11476967587) (lf 131950455947342) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 981902378993926230) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229124) (lf 1022431477776384068) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178761) (lf 91269800181786) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1368199) (lf 3391835) (lf 114360215797796) (lf 1368199)) (node (lf 33538124849165) (lf 1135033558256893959) (lf 33538124849165) (lf 33538124849165)) (node (lf 61028197523471) (lf 9298276023513268551766) (lf 61028197523471) (lf 61028197523471)) (node (lf 9224444023323630321834) (lf 118756651761676) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5436219409) (lf 139647037456389) (lf 122060286918716) (lf 5436219409)) (node (lf 16174686353) (lf 8855464070661142249516) (lf 16174686353) (lf 16174686353)) (node (lf 9076770979996205891734) (lf 1022431474018287628) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 811091) (lf 999906878945787918) (lf 811091) (lf 811091))) (node (node (lf 14698111115) (lf 1135006071204577332) (lf 14698111115) (lf 14698111115)) (node (lf 1405189058262794264) (lf 9372080992216517935150) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1144037465621479638) (lf 1022438072430329888) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 136905775325369) (lf 7231817313704694988822) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 125905692565667) (lf 1080981565829988357) (lf 125905692565667) (lf 125905692565667)) (node (lf 125357748953220) (lf 1035951072080609376) (lf 125357748953220) (lf 125357748953220)) (node (lf 9076870068535266394310) (lf 16846028880) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162391) (lf 738678303845810208) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1646727) (lf 3539301) (lf 108862791794726) (lf 1646727)) (node (lf 26941189349391) (lf 1144050653854679160) (lf 26941189349391) (lf 26941189349391)) (node (lf 131956429430984) (lf 9371981937213971415130) (lf 131956429430984) (lf 131956429430984)) (node (lf 15906676909) (lf 7305586271203111387150) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812127763) (lf 1144008871808172037) (lf 127556100358206) (lf 1812127763)) (node (lf 31339638579237) (lf 9297969756748374245422) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709622509721) (lf 122055320952846) (lf 123709622509721) (lf 123709622509721)) (node (lf 1859795) (lf 5903633724897170210836) (lf 1859795) (lf 1859795))) (node (node (lf 120957017735308) (lf 125356808921188) (lf 120957017735308) (lf 120957017735308)) (node (lf 105015911211163) (lf 9150548929844295155764) (lf 105015911211163) (lf 105015911211163)) (node (lf 12986944727638820388896) (lf 1022425978204897318) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 2089211) (lf 91269531746326) (lf 2089211) (lf 2089211))) (node (node (lf 11745435815) (lf 1035947767908483077) (lf 11745435815) (lf 11745435815)) (node (lf 1646665) (lf 1144046259230720112) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 7010402336126691033100) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440941) (lf 8560145022098342395936) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1597573) (lf 3260743) (lf 6789194542823244169252) (lf 1597573)) (node (lf 12416524455) (lf 1135030259721961477) (lf 12416524455) (lf 12416524455)) (node (lf 15638143177) (lf 1135030259721961550) (lf 15638143177) (lf 15638143177)) (node (lf 9150666052579048063176) (lf 738667308729532428) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11476787339) (lf 3359091) (lf 990893079265771576) (lf 11476787339)) (node (lf 105015105872015) (lf 981886984891613228) (lf 105015105872015) (lf 105015105872015)) (node (lf 5973254165) (lf 9298194966416557129828) (lf 5973254165) (lf 5973254165)) (node (lf 1144046262788341934) (lf 7969714093854136991758) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 14429642899) (lf 1116988373152940039) (lf 999917878491414608) (lf 14429642899)) (node (lf 9002839869819446395028) (lf 8043744282121173909550) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510733373595) (lf 1022401787874983958) (lf 121510733373595) (lf 121510733373595)) (node (lf 16443547829) (lf 91269397528596) (lf 16443547829) (lf 16443547829))) (node (node (lf 1297089471455625232) (lf 119855693643854) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 140200551866543) (lf 9372026952319524274228) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859747) (lf 1044959920468590648) (lf 1859747) (lf 1859747)) (node (lf 14093884496544902529086) (lf 120956346138646) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 565253) (lf 3391829) (lf 8560145024297365651492) (lf 565253)) (node (lf 12550758563) (lf 1135032458745249797) (lf 12550758563) (lf 12550758563)) (node (lf 5436383245) (lf 8265123247394833252438) (lf 5436383245) (lf 5436383245)) (node (lf 1941731) (lf 9395732492) (lf 1941731) (lf 1941731))) (node (node (lf 95667176464518) (lf 3473789) (lf 882809985133166652) (lf 95667176464518)) (node (lf 11216124826914660876304) (lf 8412697176895033917484) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122610110881991) (lf 1022395190134030348) (lf 122610110881991) (lf 122610110881991)) (node (lf 1085498367919587536) (lf 936826793187835918) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14563877015) (lf 1008905281503756340) (lf 14563877015) (lf 14563877015)) (node (lf 855785096216887446) (lf 8855464071760653877294) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 8389402717) (lf 1044959918455324698) (lf 8389402717) (lf 8389402717)) (node (lf 16577781975) (lf 108861583835156) (lf 16577781975) (lf 16577781975))) (node (node (lf 1351717) (lf 138546787237893) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 1080981570796257366) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 16845930564) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293449) (lf 10335256602) (lf 3293449) (lf 3293449)))) (node (node (node (lf 335877) (lf 3318163) (lf 118758262374436) (lf 335877)) (node (lf 97318390292645) (lf 1135039055815114757) (lf 97318390292645) (lf 97318390292645)) (node (lf 12322920480632667160590) (lf 8486511200076538052698) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 925805) (lf 127552744914956) (lf 925805) (lf 925805))) (node (node (lf 14026940559) (lf 102266124468231) (lf 1818684) (lf 14026940559)) (node (lf 3557187603) (lf 8855473077860397006892) (lf 3557187603) (lf 3557187603)) (node (lf 6510288983) (lf 15234859020) (lf 6510288983) (lf 6510288983)) (node (lf 2023669) (lf 108861181181966) (lf 2023669) (lf 2023669))) (node (node (lf 10805797005) (lf 12482887685) (lf 10805797005) (lf 10805797005)) (node (lf 16711622837) (lf 1008908583192756276) (lf 16711622837) (lf 16711622837)) (node (lf 139653010940118) (lf 16845635616) (lf 139653010940118) (lf 139653010940118)) (node (lf 136904835801273) (lf 999883789738131478) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6641602578041397330052) (lf 1135024762163740677) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98530627489893313900199942) (lf 1144037463137697888) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 1044959922616074328) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293463) (lf 999890387479085088) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1646725) (lf 3457383) (lf 127554489745446) (lf 1646725)) (node (lf 34637770743847) (lf 6641611587432091074604) (lf 34637770743847) (lf 34637770743847)) (node (lf 1080987069898621072) (lf 9298276025712291807322) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 7584211047) (lf 82472901722126) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161191059) (lf 102266259431470) (lf 108864805060676) (lf 14161191059)) (node (lf 29140480991253) (lf 981886985025830958) (lf 29140480991253) (lf 29140480991253)) (node (lf 136904298930329) (lf 16845488142) (lf 136904298930329) (lf 136904298930329)) (node (lf 2007157) (lf 84672327663636) (lf 2007157) (lf 2007157))) (node (node (lf 2214813711) (lf 131953878671472) (lf 2214813711) (lf 2214813711)) (node (lf 1126002723126591642) (lf 8486484157588052852788) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123710025179345) (lf 15235072038) (lf 123710025179345) (lf 123710025179345)) (node (lf 14020088513050675347548) (lf 122055857504278) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15503515811) (lf 1080983766262743130) (lf 15503515811) (lf 15503515811)) (node (lf 7047028807) (lf 981902372551442510) (lf 7047028807) (lf 7047028807)) (node (lf 108807751488355205353373736) (lf 78074720927756) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3522863) (lf 107762877497376) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 155655) (lf 3178809) (lf 999913477223612448) (lf 155655)) (node (lf 3288670247) (lf 1135026961791287386) (lf 3288670247) (lf 3288670247)) (node (lf 7047094345) (lf 1135024762163740750) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404873) (lf 7969660049559096819724) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1646745) (lf 3441003) (lf 11811651632) (lf 1646745)) (node (lf 91277957880799342247591950) (lf 8855220876281263800364) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 6107619411) (lf 9371972933313251541088) (lf 6107619411) (lf 6107619411)) (node (lf 7449927759) (lf 7674539167076483022862) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161240211) (lf 981880385204600878) (lf 999920076709396548) (lf 14161240211)) (node (lf 93091568007182266614972436) (lf 1116994973847191598) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9150593986187843141784) (lf 1022418280415428628) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8389566565) (lf 7969714097152671875092) (lf 8389566565) (lf 8389566565))) (node (node (lf 1812127759) (lf 136351925198968) (lf 1812127759) (lf 1812127759)) (node (lf 173731159187500) (lf 9150593965840568942644) (lf 173731159187500) (lf 173731159187500)) (node (lf 123709890896033) (lf 1022435874480783408) (lf 123709890896033) (lf 123709890896033)) (node (lf 14020088509751603462204) (lf 999903580947726358) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1204363) (lf 3440973) (lf 7010591500505180471332) (lf 1204363)) (node (lf 12416589993) (lf 1035953265466703877) (lf 12416589993) (lf 12416589993)) (node (lf 6107553867) (lf 1144039658134208590) (lf 6107553867) (lf 6107553867)) (node (lf 9150666052578913616040) (lf 8117306059743079727116) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1155085) (lf 3408249) (lf 7305793459875714990136) (lf 1155085)) (node (lf 8781505959783715618958) (lf 1116994973712973868) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544308436063285182484) (lf 9372063007504822370404) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 13577312605488510992432) (lf 6789140487533087719438) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3825410071) (lf 1135002772669693998) (lf 127557308317776) (lf 3825410071)) (node (lf 12819308711) (lf 8412697177994545545262) (lf 12819308711) (lf 12819308711)) (node (lf 9224371956933029609626) (lf 1022438071759241238) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8121147479) (lf 101165002326036) (lf 8121147479) (lf 8121147479))) (node (node (lf 1843361) (lf 125353251864654) (lf 1843361) (lf 1843361)) (node (lf 12416589985) (lf 123157785346126) (lf 12416589985) (lf 12416589985)) (node (lf 107598678076771388835266596) (lf 127558583386172) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 9408965512754617893054) (lf 7231844337501482516506) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1105927) (lf 3408215) (lf 999906880422182948) (lf 1105927)) (node (lf 33538124898341) (lf 1144039658738401380) (lf 33538124898341) (lf 33538124898341)) (node (lf 12249124497688330010636) (lf 9371927891819419615318) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 2056431) (lf 107761535320076) (lf 2056431) (lf 2056431))) (node (node (lf 3288473615) (lf 3441023) (lf 122058944577596) (lf 3288473615)) (node (lf 16174686383) (lf 9371927868729675431980) (lf 16174686383) (lf 16174686383)) (node (lf 118211661586583) (lf 1022408384273760268) (lf 118211661586583) (lf 118211661586583)) (node (lf 1085497268139327664) (lf 7674701296663068655630) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14563942553) (lf 1035926879402246196) (lf 14563942553) (lf 14563942553)) (node (lf 1107989973884518550) (lf 9150620984139798331438) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 16980353243) (lf 1022413883174158368) (lf 16980353243) (lf 16980353243)) (node (lf 13872496543863466164312) (lf 999920073488171028) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 55528894341157) (lf 139646903238734) (lf 55528894341157) (lf 55528894341157)) (node (lf 6778593349) (lf 1026940574290968666) (lf 6778593349) (lf 6778593349)) (node (lf 108203214782563847118798886) (lf 15235334214) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293453) (lf 8117504225823265783834) (lf 3293453) (lf 3293453)))) (node (node (node (lf 598041) (lf 3490145) (lf 8560081975002093977638) (lf 598041)) (node (lf 8707655931444491223180) (lf 1135043453861691397) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510223433) (lf 8486529214475047567450) (lf 6510223433) (lf 6510223433)) (node (lf 1024109) (lf 7674512145478718750734) (lf 1024109) (lf 1024109))) (node (node (lf 14027071633) (lf 1026915282100977708) (lf 999913479236878398) (lf 14027071633)) (node (lf 1532083) (lf 9372062976718496792620) (lf 1532083) (lf 1532083)) (node (lf 8120901705) (lf 1022405085873045518) (lf 8120901705) (lf 8120901705)) (node (lf 2056439) (lf 999917874062229518) (lf 2056439) (lf 2056439))) (node (node (lf 10805747853) (lf 119859250765914) (lf 10805747853) (lf 10805747853)) (node (lf 16711622809) (lf 1135009372759359540) (lf 16711622809) (lf 16711622809)) (node (lf 53332555735073) (lf 1022424878559035428) (lf 53332555735073) (lf 53332555735073)) (node (lf 1121531562716496056) (lf 7674566193072293806102) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1368103) (lf 1144031962157006934) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 1144039662160953444) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273498665) (lf 15235514460) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277089) (lf 999900283083882528) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286739) (lf 3309881) (lf 999920074293477408) (lf 286739)) (node (lf 3825541157) (lf 1144034161180262490) (lf 3825541157) (lf 3825541157)) (node (lf 14564270279) (lf 1080983764853276750) (lf 14564270279) (lf 14564270279)) (node (lf 136905372803301) (lf 82472767504396) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1006739467) (lf 3285391) (lf 8117504237917893689392) (lf 1006739467)) (node (lf 97318524510351) (lf 837768498280562732) (lf 97318524510351) (lf 97318524510351)) (node (lf 14698569923) (lf 9150666047623862812768) (lf 14698569923) (lf 14698569923)) (node (lf 7449731119) (lf 84671925010446) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182836929063844724740) (lf 1026916381612605486) (lf 114362497499206) (lf 10182836929063844724740)) (node (lf 101716973625493) (lf 1008901980485697582) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696388745191374874) (lf 1130511268542185492) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 7852564533) (lf 7010501419716539875348) (lf 7852564533) (lf 7852564533))) (node (node (lf 1288063580436119574) (lf 138550948454524) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 12819325103) (lf 8855464075059188760628) (lf 12819325103) (lf 12819325103)) (node (lf 1013431976446263456) (lf 16845766704) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 139105000063196) (lf 8117459187627968741398) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 1597587) (lf 3408207) (lf 855774093315112996) (lf 1597587)) (node (lf 3154485291) (lf 1080989263820882020) (lf 3154485291) (lf 3154485291)) (node (lf 14698504331) (lf 1144040757645852750) (lf 14698504331) (lf 14698504331)) (node (lf 909411) (lf 8560081960708442816524) (lf 909411) (lf 909411))) (node (node (lf 11611021453) (lf 3506553) (lf 108863999754296) (lf 11611021453)) (node (lf 26941189365777) (lf 1008900880974069804) (lf 26941189365777) (lf 26941189365777)) (node (lf 48934106488855) (lf 9372026979807314968678) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192074449) (lf 8560027918612425900046) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5972893717) (lf 102266662068276) (lf 14899970140) (lf 5972893717)) (node (lf 12819259559) (lf 9371927869829187059758) (lf 12819259559) (lf 12819259559)) (node (lf 6510321755) (lf 16845553686) (lf 6510321755) (lf 6510321755)) (node (lf 17114800375) (lf 1044916484390223892) (lf 17114800375) (lf 17114800375))) (node (node (lf 2885984291) (lf 126452897726542) (lf 2885984291) (lf 2885984291)) (node (lf 12752126112) (lf 136351925076046) (lf 12752126112) (lf 12752126112)) (node (lf 134705812644005) (lf 2056252) (lf 134705812644005) (lf 134705812644005)) (node (lf 3514795) (lf 999887088541499418) (lf 3514795) (lf 3514795)))) (node (node (node (lf 581639) (lf 3277145) (lf 7969930278730879074340) (lf 581639)) (node (lf 26941055082509) (lf 1117019160485757030) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523139599) (lf 9298194958719975735382) (lf 44535523139599) (lf 44535523139599)) (node (lf 1859755) (lf 999913475881435148) (lf 1859755) (lf 1859755))) (node (node (lf 5435957261) (lf 126452897726469) (lf 990906273405468732) (lf 5435957261)) (node (lf 16174686381) (lf 9298167914032467279916) (lf 16174686381) (lf 16174686381)) (node (lf 9076798002144061571270) (lf 1022421578413490188) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974931) (lf 104463134605326) (lf 974931) (lf 974931))) (node (node (lf 12550627475) (lf 1116991672695062580) (lf 12550627475) (lf 12550627475)) (node (lf 1405154423310975000) (lf 9372026949020989390894) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 140202833862875) (lf 1022425977802244128) (lf 140202833862875) (lf 140202833862875)) (node (lf 13872496542763149099064) (lf 5903651740395191353366) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 88255274414894044227608580) (lf 1026938369496236037) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1026930679425286276) (lf 1135026965348057178) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608413863) (lf 124809469624400) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227925) (lf 14899429402) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1187975) (lf 3424613) (lf 122056931246118) (lf 1187975)) (node (lf 1433647) (lf 1144050653250650117) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298454544) (lf 8855473103149164445786) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16980517101) (lf 6124994650483552600078) (lf 16980517101) (lf 16980517101))) (node (node (lf 1543675923) (lf 1116987274514333740) (lf 999920076306743358) (lf 1543675923)) (node (lf 12550824083) (lf 8412526041208705155118) (lf 12550824083) (lf 12550824083)) (node (lf 103972048137830297584074776) (lf 1022431474152505358) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056419) (lf 14899331086) (lf 2056419) (lf 2056419))) (node (node (lf 87971266199692) (lf 123157785665632) (lf 87971266199692) (lf 87971266199692)) (node (lf 16711622825) (lf 1116991671688085556) (lf 16711622825) (lf 16711622825)) (node (lf 1585320401323098144) (lf 15235055652) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 1040507) (lf 87970996813846) (lf 1040507) (lf 1040507))) (node (node (lf 10847144904496058220550) (lf 1026940568519524357) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8486466154191170060422) (lf 1144040761672581222) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642341) (lf 15571116136) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162407) (lf 7969849211738563002400) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 7674593222366639472676) (lf 1138821)) (node (lf 7046897705) (lf 1080987063388209157) (lf 7046897705) (lf 7046897705)) (node (lf 15638012101) (lf 1035951066443415630) (lf 15638012101) (lf 15638012101)) (node (lf 136904835899561) (lf 7674566187574735667212) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11476770955) (lf 3457393) (lf 14899609648) (lf 11476770955)) (node (lf 105015240155279) (lf 9371756731943835041836) (lf 105015240155279) (lf 105015240155279)) (node (lf 5570600981) (lf 9372063005305799114848) (lf 5570600981) (lf 5570600981)) (node (lf 17114718439) (lf 7010483402019495477262) (lf 17114718439) (lf 17114718439))) (node (node (lf 1237015) (lf 1080959577006932014) (lf 120959567364166) (lf 1237015)) (node (lf 828761849185206420) (lf 1116988373153202222) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610379350227) (lf 1044959918052671508) (lf 122610379350227) (lf 122610379350227)) (node (lf 16712114357) (lf 999889287162134548) (lf 16712114357) (lf 16712114357))) (node (node (lf 1318945) (lf 139650460082302) (lf 1318945) (lf 1318945)) (node (lf 17114325167) (lf 9150620987438333214772) (lf 17114325167) (lf 17114325167)) (node (lf 1876195) (lf 1022425979412856888) (lf 1876195) (lf 1876195)) (node (lf 14093884496544902529086) (lf 114359276273686) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 106501) (lf 3244369) (lf 1044925280483246116) (lf 106501)) (node (lf 11745452195) (lf 1117018060839911524) (lf 11745452195) (lf 11745452195)) (node (lf 5033730061) (lf 1135043453861691470) (lf 5033730061) (lf 5033730061)) (node (lf 614443) (lf 7674674273965792755724) (lf 614443) (lf 614443))) (node (node (lf 81605370723237347941498886) (lf 3391869) (lf 120958627840056) (lf 81605370723237347941498886)) (node (lf 11215841098488869093392) (lf 8412679162496524402732) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110882003) (lf 9372063014101892137072) (lf 122610110882003) (lf 122610110882003)) (node (lf 132507057856689) (lf 7674638246268285353998) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10268893333) (lf 963869285364187188) (lf 10268893333) (lf 10268893333)) (node (lf 16577454247) (lf 9298167915131978907694) (lf 16577454247) (lf 16577454247)) (node (lf 8389369947) (lf 1022435873004388378) (lf 8389369947) (lf 8389369947)) (node (lf 17114783975) (lf 7674728321559367811092) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013838499) (lf 136347495546885) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 1008923976758198358) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229092) (lf 1044959921273897028) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211529) (lf 96767358402586) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1630343) (lf 3440987) (lf 8117540260117842952228) (lf 1630343)) (node (lf 90673421238059478307651620) (lf 1135033558995271782) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12322920481182758551622) (lf 9372062999808240975958) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1941613) (lf 999920072951300108) (lf 1941613) (lf 1941613))) (node (node (lf 9731956877) (lf 783720902088310828) (lf 14496235580) (lf 9731956877)) (node (lf 8855234388183685070992) (lf 9150611975841031946284) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9076798002144061472918) (lf 1022435872064864268) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 811059) (lf 107761669537806) (lf 811059) (lf 811059))) (node (node (lf 14698373275) (lf 1144013269854748677) (lf 14698373275) (lf 14698373275)) (node (lf 11511308765289616048152) (lf 102266661617716) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123160269373654) (lf 124809469231136) (lf 123160269373654) (lf 123160269373654)) (node (lf 136905641238745) (lf 7674539171474529533974) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 125906229436579) (lf 1080981567239487574) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 1080987068354396256) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 1022438076188426328) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211543) (lf 999889287967440928) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1187973) (lf 3359079) (lf 114360350015526) (lf 1187973)) (node (lf 34637904994343) (lf 1144052852273938437) (lf 34637904994343) (lf 34637904994343)) (node (lf 123159329702032) (lf 9150666044325327929434) (lf 123159329702032) (lf 123159329702032)) (node (lf 16980484269) (lf 7674521152677973508110) (lf 16980484269) (lf 16980484269))) (node (node (lf 10134659219) (lf 1144008872278605868) (lf 7674737355146901635140) (lf 10134659219)) (node (lf 31339638579221) (lf 9371756733043346669614) (lf 31339638579221) (lf 31339638579221)) (node (lf 136903762043081) (lf 138003608616974) (lf 136903762043081) (lf 136903762043081)) (node (lf 1859763) (lf 7969669061156398088212) (lf 1859763) (lf 1859763))) (node (node (lf 120956615032972) (lf 126456320532582) (lf 120956615032972) (lf 120956615032972)) (node (lf 1126004372998078634) (lf 9298122882434240004148) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123710025212121) (lf 1022431475763118118) (lf 123710025212121) (lf 123710025212121)) (node (lf 2056411) (lf 96767089967126) (lf 2056411) (lf 2056411))) (node (node (lf 15503532199) (lf 1035947769988956250) (lf 15503532199) (lf 15503532199)) (node (lf 4899528773) (lf 1135043458022473848) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642281) (lf 7674485122781442850828) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457325) (lf 104464342564896) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 792723698397610020) (lf 1138823)) (node (lf 15637749927) (lf 1135030259721961479) (lf 15637749927) (lf 15637749927)) (node (lf 8560262142083443769540) (lf 1144037459110920270) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052579048063144) (lf 7010501415318493364236) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13624270987) (lf 3391859) (lf 122058139205688) (lf 13624270987)) (node (lf 7010555477762724118670) (lf 1008908582655885356) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6241689621) (lf 9371981942711529554020) (lf 6241689621) (lf 6241689621)) (node (lf 1974385) (lf 8117288046444081840142) (lf 1974385) (lf 1974385))) (node (node (lf 963853893275631750) (lf 1116988374160179246) (lf 118761215164496) (lf 963853893275631750)) (node (lf 1098977826827436180) (lf 8412679163596036030510) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610245066907) (lf 1022405086409916438) (lf 122610245066907) (lf 122610245066907)) (node (lf 1135043461982748852) (lf 792714902304587796) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1319065) (lf 119855827861582) (lf 1319065) (lf 1319065)) (node (lf 17114325167) (lf 9298276004821570879540) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 15235219512) (lf 1876069) (lf 1876069)) (node (lf 140203773386943) (lf 14899396630) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1155205) (lf 3424597) (lf 104464611000356) (lf 1155205)) (node (lf 12550758539) (lf 1135032459349426276) (lf 12550758539) (lf 12550758539)) (node (lf 6241787917) (lf 8412697199984778100822) (lf 6241787917) (lf 6241787917)) (node (lf 2056429) (lf 999903580276637708) (lf 2056429) (lf 2056429))) (node (node (lf 95667109314694) (lf 3506557) (lf 122058541875260) (lf 95667109314694)) (node (lf 11879702701) (lf 8486484153190006341676) (lf 11879702701) (lf 11879702701)) (node (lf 135804653084887) (lf 1022399588180606988) (lf 135804653084887) (lf 135804653084887)) (node (lf 1085498367919587504) (lf 990869989521588238) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10805780629) (lf 1008905281637974068) (lf 10805780629) (lf 10805780629)) (node (lf 1107989974287270054) (lf 9150611976940543574062) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 8389402717) (lf 15234973722) (lf 8389402717) (lf 8389402717)) (node (lf 2023655) (lf 8117504222524730900500) (lf 2023655) (lf 2023655))) (node (node (lf 29140078338083) (lf 138547391594574) (lf 29140078338083) (lf 29140078338083)) (node (lf 14161600707) (lf 1117010367815286870) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 1022435875957178438) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 7969849208440028119066) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598021) (lf 3375457) (lf 999920074561912868) (lf 598021)) (node (lf 97318390243469) (lf 1135039056419192944) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 8855446081551400173658) (lf 1712209) (lf 1712209)) (node (lf 7584194605) (lf 5534689832924518449166) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805715085) (lf 94563234840581) (lf 15570108476) (lf 10805715085)) (node (lf 1482931) (lf 9150620983040286703660) (lf 1482931) (lf 1482931)) (node (lf 8120901719) (lf 16845471756) (lf 8120901719) (lf 8120901719)) (node (lf 2056437) (lf 7969930266636251168782) (lf 2056437) (lf 2056437))) (node (node (lf 14832378011) (lf 12483354702) (lf 14832378011) (lf 14832378011)) (node (lf 1515689) (lf 1026922981702271028) (lf 1515689) (lf 1515689)) (node (lf 139652943790294) (lf 1022408385884373028) (lf 139652943790294) (lf 139652943790294)) (node (lf 1121531563521933528) (lf 84672461881366) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8412490009117514285188) (lf 1135024762768031830) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217785703672605851654) (lf 1035953271103864932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 15235481688) (lf 1908841) (lf 1908841)) (node (lf 3326231) (lf 91270202834976) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1253521) (lf 3506535) (lf 8560118009296671146032) (lf 1253521)) (node (lf 25841409253391) (lf 837765199745630252) (lf 25841409253391) (lf 25841409253391)) (node (lf 1080987069898621072) (lf 9372063002007264231514) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 8523751535) (lf 5903651735997144842254) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403111059) (lf 95662746484741) (lf 8117504248913009967172) (lf 10403111059)) (node (lf 33538930286629) (lf 1008908582790103086) (lf 33538930286629) (lf 33538930286629)) (node (lf 1117015867454570696) (lf 1022399588717477908) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8389599349) (lf 6051252713483388846100) (lf 8389599349) (lf 8389599349))) (node (node (lf 4228128795) (lf 131953878499335) (lf 4228128795) (lf 4228128795)) (node (lf 9224227823600260169882) (lf 8855419039062914973748) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123710025179297) (lf 16845684774) (lf 123710025179297) (lf 123710025179297)) (node (lf 14020088513050675347516) (lf 10066821142) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15503581351) (lf 1117012562409111557) (lf 15503581351) (lf 15503581351)) (node (lf 5436416069) (lf 1026938369496236110) (lf 5436416069) (lf 5436416069)) (node (lf 132506789404901) (lf 6051198665889813790732) (lf 132506789404901) (lf 132506789404901)) (node (lf 3211569) (lf 8117459193125526880288) (lf 3211569) (lf 3211569)))))))
set_option maxRecDepth 524288 in
private def p34121 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x252c4a7854706fb1de489c837d22760bb417791ec8f1b1de43c6878f0dca45b23ddc7bb00d544e63bc8653047a08fc89c52278fca202e451880aa44b02d4777480f90ba203a259c4870965488e0d3858aa443173c31143778dda0dda90fc67f0f29487634a86c2a437222431c52198d261e8290bc5430f1a1b8c29152158e721e828f5c7790df20bb417791eb0a55484e3d688b6a423118c35551d18ee2109433391d086f71de411c838f06f548362129146a3c31dc4433920d23c1483e29c8b9ea41b214c3ca87b30d9222d43be520b9186214a8f0c7710a22143c31891e0a4131dbc3cd52078d161e6a3c8c7790f2148161c692038ef20b9c1bc48678eda230446287b30f5a22d442a92028f5f1ebc43351a980d646a41ab52038a22143c31586cb0ef948063bc837aa3ff0d243fec2ab07511e0e3fe850c8a0719a43c1879489ff13fc043850289af055c5c044d189ae1bac26851fd8ede1df48d987978ede1ca434287968b9316542e451fb8cce1e1e38487868f0746cc3c151f9843e08642db51f78b32167410051f583520d841d648838f66220c31c485b8f5e216a8f9c77906f947c63b791f10efa22d43d9885311822d128f8c4270d161dbc36486cb0f2a11ec28651ef917221528f6c42f23d710b401951e988c611228f3c79508f711ec42a51e58bc2171a8f1d1cb118d47863678794a3bf166c2ce8032a3bb1cac3ca51db917a20a644c8828a2c70e3c8b151d98d4e475e45b88b9112547568a18890a3a7121429a850ca3a323143d6885511821ecc45a85390efa1b2c28651cf8cfe47363b78796a36746cc46047fd884e2dba3d8c7b10ff946fe17391bea39722ac43d51c9918e1e528e3c64b0c7609928e2c64b0c8e0dda8a5d14b0c710a1e05a8286909721f444c884aa3871e748d88284a38318e442c8899111146fe3258647071a0dda13ac62d0c6e1aac13a845aa37b120c25851bb8c8a18ec8dd47958ede1e528ddc7190b6d46e62868449236f214c4618822a36b214c8d9c8c311691fee44c87faa3631fec44c88c8a35f02fc05e802700fe047a8d6c0f7022946ae1aa806b235320343ddc88f0f750a5602a85cd052a0802190c043043206cc0f04317862e1b9419051a78912149207dc0fd01f61bea8d2c06300ba024405551a385c20dda8d0c741023d467e16f8340a26b1cfc89a45d18b32174432a519d8366077c0ee871d0635466e0d981dea32b015c8ca51998afa11da8cbc055046208cc10043cf8b2e166c1e75195877a0faa14dc29b06ea06e4120519384260d3a000c00d0002083c0e451918a4219528c7c8b30ffd463602b84110115462e80a86a320111b4e1d08fe28da31b5c36986d10c72171c44288b910f11fa645987e8903322c440c51898eea1cbc8c3c69b072e1e8a8c2c7730ce61c643c551838ee61524389878ca3030dbc1b8808aa2ff0d8c1c983aca2fb106c045517b80fe14028bcc82b0c721ebc4455177890613742585175a2ca15aa8b9c8c310bd11ee3d688c488eb11d4041847aa2e311842118448a26f44dc295516f8cee09a28aec5930e1e19948ae516d8c860dda8b0c2e1063d457e05381bd04d5453e26e856a995f165c2da479186f20dec37286430f2130a63a086fa968b1dbc34584270f2a1b3c2864add86da0c6a524cc29195632bc2b08b45195a457c56e914f10b61ebc524514f995e30a4655916d18de2d1465687130ee61dbc8b0914f0f2145862429160a29f32bc6148cab22da31bc5a28cad0ee61dbc32184250a6214440a6914f17d145b65a28cad22d71c4c3b9916a94931c4c3b98a4922d7151c3c64a4990e61c4c3b98a490f1643746d486570ce6156464d87330792432c2d183d50bbe45a620a875e95bb2d1465687130ee61dbc8aa852d0a8e31bc242842522c2214c3d9882310d61e2c32b86730cee326c56e85930792112c12a85a6a2cb450c42f515f985232ac6578b45195a1dbc3648be922be1e6446287ad10aa1b2c8aa91618a5a151c63784250a19455638991418ee61e325a2cbe90ede457c8b29141116a1ecc460879b0d1a0e645a251418ede45543b7914122c205348b486c90d961e6446281570f5a31bc42a850ea2831de41be823515ba14f48a051698ede05348b0877d0c5218ac3cd88c502ae1eb463788550a2145561708b950e1614fc8aa51678e1619a48b351658ede456c11c8235168a2b7434686690f3623043d988b522ca0b845ca870b22cf0e043bf51658ef20de48b09140a2c70b9c1bb51618a6645828afc77922c530a63818c29195a1dcc6578be922be458e1c4838b168a0b9c11c8376a2bf32bc391876f0f32232c3d787e111821ecc452885f17d230a4656877309ca1d2c1a4838d05ce0de41bb814d0c86457c0cb83aca2c3055c637515f8ee615bc296818f0f22045c36e8340a2bb071c2d3515788c215aa614c53f195e1c8c3b79157116a1ecc4608c28a2b70b9c8acc77906ed455e37f8caf0ede4556333877ca2a71dbc42988550f661eb445a88c50efa18a43ca5151846a453e173837ca29b18e4462914b917222128a4c6ff0cce1dfa8a3c771090a14dc2865145876e102c38a83d0a287230c46051418cd244fe384877ca27b10942884c298f2a1a2c614513b8a521be41be51398a5244de2478491006544d62cc869903fe177230fc73b0f4d187630e80890c3d) (ReplayFast.packedGroup 6 0x222e28c8158821b04343028a530bbe01143288a3f0082010c66886951a1e23cc163918914f23abc44586850e5219942c9870f0b4a21ac46188770726171c0f382a10472262a757c0410086071c4454cd186c61cd403d806d021a181400d820119a20cfc173898a9d570b3c1364d69807e010c6b44ea7858e3a961c983ae9d23010402186ee9b7b010402191609a1f00fc02182c10462099a668c38d1315222e4a986ef86da0c5a2f3c64b0d85043608680431a1e35ba0e2c2051af5043641a89231b7a1bbc529807b00da006c10080450ca228fc3b586dd0e2e043493086e500f201dc00b804300fa0d8c0d38767068602e428084c31d4a3abc2e08eaa821b04343778a530ed61c5c4a980450ca228fc020806d0036010c03d85e7038a3c64824849d20b61d6c815820919a24062086c88b021937ce1b1838d067d35a611a826a9117343c445883500ee005c03680b89117222c01f80431be6032c748488b807e010c4454d0f8ed61c5c4a980450ca235a451f410d808a194451f876b0dde343c38b925b24c204349214e658792412a086c76b0e2e254c469826f00ee010401a801700da010c3a1836301723994753810d235549864a98d69838e23cc1678d68a4b736f4921c8351245384e34987a29b7b02d44df4d69807e010c35f864b04cd343e52980450bca0f1c8864cd1906a0802445c0c50186384a377c76b0dba22240ff86910d7a1afc2ea86e5002e01b400d801d00fa191c1f5888b14f20d8c37782cf0ece19542618241071a0d02445d219246612f4193876691131a442eb48858a76453a429c8531186217c2b5487ba36e110a41ac695058e1afa3b5c3630e6a1d82328c5970ca11bbe4df845f00ee00fc00b806d0086011421086530c9219343288a3f0b261dac30286bb04ce23cc33286ef01760e4c15246ef8d161dbc491822f0c72221445c882f118a1bbc22b483190f622ac418476b808a19343288a3f0b261924210868b0ede1afc16782c711e6248c332822f0c722224445889910d2232441a845707ae1bbc39885d48ddf1a2c3b7806d003601ec52982010e520f6c3ce89df07121ccc4c5836305ce0cfa328c7150c1e16d2323c647007e010c92186ef0ca2334435d82670ef2262c2ef876a90e322644384cd18c8e00fc0228dbc8ed71c1c3308041007e010c02285930ed61bcc36f83c90a82168c6688d0f1ad221bc45588bb0f0a0954182831f11b136f66ea8dbd087a337a924c6850b891ee645187b900d548fe237923f00d5490603592410391463e43788ab11751bc609d808a8c8f490c8c786f10c8e1b0c92487770eea1b9c36f82d5247646043b184f909fa496a92fc29104011f5645887d4a4bb13f4045524b828a492a378c05100ae497c3ae925d24c21bc244fc8b9113e1b6a930cdd51b92114467e46f18de2014c02b86e709aa26646f084af1b9149760298d2ea31f490c924918f0dce1b7c92e87630d7646046f08d8f0de21b9c328864700a6014402a80571a5e33f46bf82a31b92135413c84af12091f3645987cca31f492437780e308e649823e0c7c1231e0af2930c59f24c2337a931c7e5033949863bb83d50a9636f42208de8a4bb49742398ded0eee1dd42ad525d8eba186c92e925f24ad497692e925f80aa014c37386f3068549763bb8775011613e492dc5551bd9496629a853b18c5200615d83551016200292bc4fd24ab11cc045525380a601541a348a19156228436d47c991621f22928c3630ec5212e39684b110961712927c8b30f8149360a3924b81ca022a921c6df0dce0d8c3b046efa4921bbc37386470dbe492c921860f0d7e1af42da87610b6e089c07480450116008c113836d059e0772921d24324931b9c32386df0c321af420c875ea487490c924877905aa493a924d2430ca2191c3bc86c3249a36bc92780e304d20db49248b5ea49f25d44b99180a49b1de45f25243a4961b9c36f87610c361864323877912ea25cc921808b0d86039c1d9524b8de61b9c3bc86df2496183c6d783710ec636840a1831b1a360c045af524b8dce1b7c3af81490ec149261c08aa0a48f0f6c4d452459a8205ec69749f193e627c4045524392ea25cc91d52418fd21eda91fc7b9114620da168c2d1011548f60a4808aa4770b54169808aa4730b0434a82a4a46f451c384862b0ef948d61a3833f01fe04ec08f52338eea1cdc34b87a2a2e745cc42944d796ca135c5d086430c7e18ec1c8837786ee1e8a424c8ab109148c64348834a45f0524113922d81d2022a43ec89910f948ae31f863b0e760e543d152298d4e0aac150520f890e1432906c2510d5547b61ed8dc6a2db22e4430516382ae0dea416c8c31059454639486850f2944fe32686f50a5144f61ed85c489af135c89dcaf30f671de411c91628f5b036c05d47838cde1e2a26bc78309ae1e0c0a6876f0f6623043d68855227923061c5868d0ede44ea3cdc38b0d1a1dbc433879a8f67483c460838b0d1a1dbc3d988850f5a44ee462879a918314b43bc85390f1e2e7a3c1c7830a5a23045cf838d0f212a4e20b808a8f67195c33b867315262e44212822f0b2618e23c1c38b0d1a1dbc3cd88c50f5a21543d98b81090a1e0a460c38b0d1a1dbc3cd88c50f5a21543d9920d17011ece1c5868d0ede253c4a5837d0a5a44ec5cf879b11821ecc45a913f0ef219a48a88a92a277)) (q (ReplayFast.packedGroup 6 0xaee3db87f105754b7e2f192dd8cc6486a940c535250221da96dc8c523de21da8e9d1d322654b668da8784a5af08e48ac48c3a3de484c46152d58e2e0c6a3eac1190faa1eaa969c719195d4b4604d87aca59f026c05d52cb8e5a232496588c6a59b0b14161808aa59721f442488a30962177c26d8766a5931a6c90a52c78a624aaa960c7190ce64b02962c5a3258712844218872a583151c3c452bf8a7e4af6333877ca5771bfc956c6670a724ab495cd1b50ef94ade06e80bca56b20cc42c52b389ca14bc2b552b1897a141a957c7af0ad5453e29e914ea55b121c29c92ab884a1432954c5450a454a9e75181831cf94a9611081e4a5471c4c3b052a18452188294fc485252b109c2865291859a0b2404552818942497e41f8856a4af1c0c2728746a497109428852498f6e1fc415e52378cce14fc8fe52358a9a1224291521b8792168a90bc0db0179483e1178880a3a742e43a2912ca387178c3a351b9826246aa8d7c4df0e8d21de2128876a33b013c94a42758d1e09d28ccc76f238544f63b891b88a071db4281513780a24a42425c59510953aae23892569be7494c91a48c38eda48da45cc777226d22ce021919c8b6b165c2da48b18e5a44f2455c777242d0dde3ba83768f3b1dbc3ce48a98b2a4a021b3c73306cd228e2ca9248913b19c4755489980aa497a44bc2272495223e1738df2911b1dc4907488780a646ba43bc77123a521b620c91988da70e8c36945a38b26168a087c039021d17162ca85c4839b00ec0e641cb8076072a0e4c03b039102ae01b80aa8233012c08c40b7809202da0f6c04d03d907be02681ee83d701340f541cf8076073a0f8c04d03e10f7e02783de87c3013c1f043dd809e0f723ccc76f0f31171e2ca85c6904b22e4412483d917220f2434c8b910d91b6e46186da908b230c43b4839918621123f5c88f0fd51f1644787c4903b223c41c481b911e207200ac8a300291f6645187d88f9f228c3e748179146206a402c81710091fe640b87f8909b21a4426484390d2210a415c86910551f8643487e09103226490d486f9132225a42ec8ab115120fe455883e904322ac4374815902a2082409c85d1101200e42e88128fe3217440147ef90ba1fc23f6c85d0fd91ea645987a88f7f22c43f746db913a1b6a31cc88d0c711ef6443863880d71efc03547b78f7a01aa3dac7b700d51eae3da806a802b1eac00a47a98f52005294ec3c90cc61c3422580a704d606f42d351e58cfa16548f24855918a22e442a8514a40f1dbc903477d8eda1df23c2c76d0f0945263b691488a231dc428845158ee21452286c7710a19143e3b8850e8a271dc428945a58b2616922d3c5930b4d49f602b927ca4f3014493c525d8b364972930c77524c1384e3ba8e128f5b01443d648898b322222323c7730c8d48e611892388f071dcc3c152198eea486290ac7752429468602991a0852b086c14a51f98b2e47e28d6c04123594a6e34591dca34f1ddc8d351a38ef2468a8cdc21923350a6e050829aa30f1dd48c3420180aa08021f7c05707dd0fce02b83f287db015c1f643eb80ae0faa1f8c05707e11e963ba87a48f471dd43d147a18eea1e823d3c7750f4d187e3ba861e83bf010c0ef45278eee149a292c7770a490dfe3bc837e8a571ddc29545238eee148a294c7770a5106ee2ce81ba8787166c1e140bf80a202fa2eec5990bb9047e029811e817b014405e40b980a202e205dc051017502c601f80b0822b010408a45b78b2e16da2ddc5970b75176e2cc85da8bb316642ec45d78b32175a2eac5990ba9077602181dc83cb010c0f241e1808607820f1c04303c50f3602283cc87a701141e943d1808a0f421eac04507a90de63bc8378a2cf1db48b345b98b2e16e22dec5970b791e3e3b9878e8f171dcc3c547898ee61e2293fc05124fd49c63b692709ecb010c7b246518cda1942687c6711a1d44fe3bb913ea3ef01548fb43cf808a0f3a8a2c04522894a66128824d1c551e761c5879ca52f02d41ed8edca52b0fe491f529382fa3ae2948c0b9013a027c32a4fb59f6a3f7c0be8eb4a51f3bc40be8fd0a51b0fbc2cd83bf0df54a2e327823f047a1bec944c48b091a00ca943cfed21a615a486b52858c9e193405291dea50705e40b9809501614a0634285c6a4ff037493c527d877a0fb293dc6e10dd21d7a93cc09f0175416e2cc81ff20b549de38a860f0ebd49d61ba8654a4e719940e38256a4e31dc43b78c80a4df015c268479d8d121ca43ce526d8846118422d4c4f8e521cac627526b9d9e09e4839436786ce046c1a145b58e2a45a42da47698d1a1a145a447678ece1b743b452658eb21d5c0a5525d881e10541e1524389f649727d3c13d02761d8a7b2c0730046078274cce991eca061c7d34fad9f5a3dac0c38e9e821b04348b6c2c706c60e4c1d5410d8082010c377810c916f45b445b410d821a4994921803f00863aac497838111b5490e9329243125d49a609691aaa4870d8c921526580da01ec00d807d003a4992933c7070cc21dfe3b6877ea4cb1cd41b182e7071a37cc1a091f70402181434887670baa130c1f552618e5e384a92dc57902e11fde44c87f6a487010402190c1a0723cc418190a0a17b109c8a347818eda1e0282dc6050e62222280cc6910d7d3abe75790c0906722644194eaf8b4242f2668c041007e006400b817902de) (q (ReplayFast.packedGroup 6 0x1ad63df81eb04de02e2357c6b50d5e1952a2fc30f0229511e3ae944728bb19b4311545b8b061b0aa2cc71d0b791f7e40a87dea8af1a5c3d354558ad244b2a29c0e908fd514603f8506a89f038c23e544d88220fc2a25c1470a0d51263519132a88f1d7431251d98cb64762a22c3fd0f71510e16f941aa8831cfc34c81ff0bad50fe320865304c950f638d8788868b083c01d804b024e1eea19ec3450dda0cf2a1dc3d5079a140428280250c2e490aa0ac0d7282950e62d883d0a86f041437d5435836e0782a19c5830a0150c62d781e08fdb16c4313406980ce019403481c90fda1f4c3e3942f821e002c055542d8986047aa15c32d064a1beaa14c3330df5509e3e180aaa84b13241f554238fda1f4a05bc08f016d508604980d70175507e37b86e90685507611081e0a3b347643be541b8e6a0cfaa0cc1ad039607bc2cf85bf0c452a4e0228a92a47f10142b480d3247d505e2d883d4a82b024c05854138912134aa08c85d0e91503e31491cca81b1d2ca05c6db11493f8606380c51fc13a5606980c91d29502633487090efd478e394879723c6228aa03c6f909a5501642e88c6a80706b40e4540184be077a9ffd20922ca15c2145c28b0a32481225ac3d7096930a63bc82e718514ff68d98786a7f7036405e53f9821e1f343eb428b85164dac63d93f90a92156a9fcc52d18f20b9c3d99205071a4d44594815f075a2b041c5939f06c619a45bf8c770e164ea29fbc20724913a5e0c38e96a7eb20b4411526d917a02d4347883324d94fce39591cc8f031bfc3c0535f85ce4d7a9f8c663274d4fbe3e287d0a7db109422553eb970a320c0e38acaa6d31c8c3cc439d873a4da29f4d28b22b14f9e39a938aa7cb07fc1a353e381fe047a9f0c22f26f54b561ae92d4a7bf232c45f93dda4121e6431486c90ef94f6e2308baca7b31cec9ebc39b0f454f56325837ea7a30b9c37d532b89b64caa9d4c72327410a2e9d493d105154f4e33b878aa7a315249e851998d1a46629e6c2e7071a45629b9c1c70e1e1692145c28b279a14b49b953d18a16156a9e7c38d27814f36173838d0a5a0de49e5c14d24954f261c58798a78f0e2c9e2c68d24114b5616f92d4a73f0e3490dc35907590a2e28593a90ab6157c2bb857b05162fcc296921b273d4f0e391932ca4371d0442c887106c61d8c3b387090e2a177c5f0866724354e7e5fa939f17e10a2e173838d26a21d04929877910b622fc296915925ae0ebc1d6822705ae01dc94586fd257a32e4145838b16990a2e1c6885b119621643fd8cb918661a2c8e687290e4632b465a888f06c6079c0ff83b1169a0aac05a828aa7830d8c1d6437787224db41bb878aa77f1cec8c353bd8a5a492a9d4d36b27514eee1b187130ec54ee639288a0a76f1c6c3c553a98a5a1cec1ca87a326e62164419867b2466461c5828bad084e02d49d4855124da2f5a9dac2e904014ea65d68bbd160a4ea45f453b385be0d7418c53b1846209a29d7c23105494eb615593ab832e0ea29b5c39b05ce1cec9b553a9816a0f6c22e53a78792169a9d2c1db063d2db62308b6ca7471ec431c53a18efa46cc3cc539f890a4d2a9c7c4f3271d4e7638e8caea73718d428653858e1619a49c24847907a211a9ccc72f0f494e5e0498032a72b19a43be53938e6217729bec38f26f94e4615f83aea71f1ccc9c5538d8d1a2c529c5c71706da1d8a9c4c2e123e54e1e0ed85b6a70b0e043c2538385c20de2907c68f241d4e0611f9200a6ff177c2eb537d8472468a9bdc0b50d1e0a227c1c17b02fe3e0a9bcc089010a14229bbc0b50d1e49b29bac6ff257d4dce94f8bac95bb1c5c56e53718ca609a29b7c427016a1a3c22d43778c76190c1bb536d8dba1b949b5d1c50f454da634d823906ed4d9e3178794a6cb08f48ac536380fe11fa9b0c2e106354d7e1c88378a69f1a2c9038461269e49b29aec7cd0f694d6e33a85bca6b31c2495f9357a36a21da9aac6770f114d4e24184a0a6a308d48ac534f830a15c29a6c83f10ba228425282f70e954d2e39186ff22a54d26909877ca68f1984383877ca68b027405f532d890a4cb29a1c7090e5613749a0d3330add4cfe1dd83cca67b1cdc99dc6970f414ce61c792d6a66f46cc3ca532d8e1214dc8a9c8c322a61434462932ca66b0db43b0533390c2217c909914326631df43148794a65f450c286932d8c621e52995c5df0ebd4ca61e486630e1a120c2508841107621c441c85a309624c9e2ef83d70ba94c9642d850ea647055c8f95321a3661dfa98fc1b703b94c760ab837ca637210c45f5319876e0faa98bc53f257e1184957d2af117d4c5633184dd0e1a120c29d92f987921284221882910814ba637f872725d2137c8a383d710ae4be42ea53138e02121c26f92f2a6231a5c39b85dd0baa087c313530f834a1642986d00920021144751530b81fe4682984c49d1e954c1e8f7850ca60b069c2c753038e124afa980c6730e321e2297fc8b125fb1d1c97dc84511494be642e85df0e8d4bde1b68766a5eb403480084af1edd16d630a85b4a5a719cc96952f387924a02978c09b01714bbe38992a3083a1d8a976d213114d4bae38085e30e9121fe11a91f290f3109c243887910fe47bc918884d0a2a11740c384b4a5d3121c26f91470962212442b52e78fe21eda972c20b0f714b8e04d80bea5c3405480687451fd1) (ReplayFast.packedGroup 6 0x2eaab4c60f0cda1afaab3d465023d559619883390df5558e20783eaaac303dc08f555f8e761e92a22c04f2889557600c80210115556e00b801f01150c4618883090df550be927942eaab310644a6555787720f42aaac30903c10c4e11586228617045418583130df5554e107803b0262034c8ce4099812e026432a55518982553aa1cc417287153d610c94f4aa9f04f49f140df807e037c045554d8dfe1dfa92cc54124b1552e8c2854a851f0a3c14c8654aa9303c4181810eaa8f01fc04384768fdb105c3f655458b5e0c82aa1c13d0982047aaa0c7b7101e0d3aa9fc04d07fa17043db953d8fde07baa9dc03103c154e62628103023d54de107834ea2f7020c8bd5535834e0e542ae481b840a06b40e5400590361eec00283dca633102c98c553381d245f2a98c201005202e2a97c41b08f154b601e84010f7554ae2578d2aaa53026c8ef4d919a6e15a469a4d638c9e54a2681cd031ac636441828d06aa5309aca0e8268aa4f1a8c6a855259a0204bc6a955238cee1b843c55521860204b4087551f90de21626e8c5970b322e465c68b910bd22e3a6dbc7e91b6b20241a74d5f9b6a36dc1ff8dd0838b357c0e28d6caa3b0c14a01551b826604ac68855198c9e545c37a86f70b2e1b8402a832123be0c6c1958108aa17035ca855517808600fc13555158f761d144068356aa27032ca88c091015550762cb859d283934260a1850897372e6c5cb4d03aa22342417f8d02aa230c041818d649abf08441058d5e9b6b101c2018db4a48306b4920550f8196034c66a550d8f721ed43e1942f8f9a50ba6cac30f1b2933a6026804919d1542e04980b8a9fb53f46c582071af553f610a820b1ae136c620794fc9b33052420785089a1b343424e8db0973717845cd4d958b2e16746e14ccb9b32365421e8cca9a9b16846a64d21809e012c690550981a24922a83c6e90dea16642cd83ed09a954166f78ddf0e8a367aa81c41d0c454b1633183c9258954066dc849d1bbd143e243850ea9ff204c3db54fd8b32166c25e83eea9f7377c6e985691ab50b2e165822b0d7d50a6209944ea70f358c2d08d94a51b4b9c15b522186420a828a2c0e308ed376e3df87aa9b87088c0f04d299b86376c2578d2894e70b0435f4a3988361aeca29494382aa054401945d38cfe1c8c8e645ad8e3a4e1a18ac04b062a39f2263c63b0c860a9219dc32129ea0cce33a8cae862b013475a804f1dba0ccc1958ebb06761c5c38e84c71dd216b4208840b1de20c5476b45ad8e3a1c5c0268eb5009e3b742668ed712863bc418ac5d31d62127418a8e68898f04f4261840f0a090cee0268eb506563aec199804f1dba53dc73484c71dd204f4261840f0a0a451438a87571dae0c8419d8ef0898f53dc734804f1dba127476b840b29ee39a4199804f1dba45141db84cd0b5a131c778494d81ce11da4a1c21f2441174e3a285a1147113361db83d0898f0ccc0268eb506563aec3a2894d093a0c0c76b8eb10b660f4219dceb1060616844a14333809a3ad40278edd19fa131c09e84c3081e1414029833b06660cac3b085cf2519131e0268eb5009e3b7467e8cfb0ba6131c2669428923b1f8c3e6810e8ba73ba40268eb5009e3b74a7d85cf0ba63bc419a832b03fe3b3c9198ebb0e8a24741c58a72a9f7013475a804f1dba33f467d833b06661bec1df83f28ba7173c2e9875ea9f34684a1454f7826e46b2a7ac1b303b94d96173873f06810bb61769364a9e716f41128caea9031c04a4054f18e5e4f5aa77c0e701d20ebaa76c0d925e147ae37c91ea9173194c11e823f117153ae2c781a90356539c30c94e98d8a0e9c3b354e7a302022c30d8766a9cb0b3c35f5473a8e62292a71c02d03c1538633793b6a9bf22943a551538e56121c8a954dda6421e528a9c53322a5536ea6d876709f613f4363d23b0d8b1b1c31d86c4a9b711cc2be847123021d9a458c595116153663898782a9af04e408f45178df2145c28f913906fd53563be91b52529534e3be94d1a5da1d1aa67c5530f4d5336a5a86a4a5ff1a042ca85e925fd532e42288b4a99322f443786a4a3d714ac21791eaa98f122426752638f72498aa62c5ef0e8d530e17f85a4a613442c984912ca7a31de49e854c1918e21743a351a78a9a469aa5fc201067d52f62969170a977033415b80ab249e1ffaa3fd47f0e8d52e63a392fb0b8952de3a494b590ba2252a59c73d0ba952c6221845f0d7952be2ff86910d7952b63499214a9571d1425054a989e61d8aa53c87110b152964158872a2d30f5420b9168a9470bdc36d54a18a9e1e82a4fc22503c9527620b83d4a087411424d9042a937105c1e854998c021d92a4bc8630ad552561ed884aa9271dd439d949185be1beaa47c67f0cba11ac352548d8bbe522e15586a6a9131cfc37d54878dda0c62a3cd4791191224e2a684ce83b7076c33a826490d321a44495485a822231aa41c5ef0b4a51fc3a454818bde168aa3fc869114d51f61728111063551ee2f085a2a8f321bc35354778dd61d92a3ac73506ba467aa39d1430f2951c68ea8794a70f19d49c3546f8a7a51b6384877c991329246445469a8d214bc29e8ac4a8d7186c086808aa8d32aec29b8ace8ea31d5c3a886faa8cf0c0c0e454658206040437d54638d320a82a16c13d28594e4e31093930c4d5186087834f101e1f4a0f6c5c103d9)))) (q (q (ReplayFast.packedGroup 6 0x5a4623195b8ac9b1c3432e964d25b95a3e25493ed0216029c0b746a187921c342c984250a6a1974438882911024b743508442a7671c5c9d9568d82161292b45c6650b455a26a5293ec8f7b21743de56878b2a1a1c44048b391660c5ab42c4890df5531e2a694c6ad071a1c44153ed8a6a4fb2b40c2eb006538de3818e36913f1c0c44f567f8d0259e2b3ec3c9290146be0ff833e9c6f1c9c8d74e339c6e10ec719567b8cb217bc352567988c61a92b3bc6810bde19641e48463290221a643486a4aceb0f5c22c537f8ff621bc14286a703ce4dfab39c1e706920cfa44fc5950e4a227ab38c3492c5d59be26f84a4acdb08b4440566b81f20452b34c535249521e61ed88791161595e29a84252cad599e320865304d55996a108174ac5b58b40ac5581808600fc131545982b203e40bc439f8d360e7c30f45b7a8b256042db5663805e0562b30c10702b14e9638e93a4acbf14d4b25565d8e7a2222b2dc4230895596607080b0acaf470492556558cd62202b29c4852ca3109c28a52118d0248428f5c239240122e645c91eb23e5592e38683c92c96492ab27c87110524a72a41c6592905592629a9648ac9b21a4353564ba94e169ab24c70d0cb217bc24283c9084a168ca538512ac8f1a0c353564582f20384941564383ae00cab20d3072c660f32b1fc545234d58f60a18114ac77015c1f48032843b08741005639a382144ab1bd2cf053d58d609e811ea8c707fca3153e58e7e4f921e0c3c109251eb615087ad055146ee31285b68b9b53d42e691baac674c1c04484172c6547e68fc8200ac6707742db5631a2b6192c30f562f8e4a19f42f485c725f61d22b16c02b0925227e3b88485113d4bfe38192fea9e722e48f5837ea60f16f4a7981dca3bb47742439307118958ae4418890ac530b3cb13c6710d85589681f82551c81521e36e9486ac0707fcb018347067e00bcb11c13b023d58860ff873f28820cfc2ef83490e91523634c82a1291a175ab0fc5df0d4d58762a892c8ac3708dc0fc81baac330aac36256178cc21c1c2d256158a8a584eb0789430a4a149c2489611885e00cab07c48f085a148a170c2e110fd583618b943f04c6058429453a3884e4e8c9bd560b8bde5826a4285d2a8f319fc32c85d30bde51e2914c699288207fc2ef9228ac0f1a5411882c10ce20a841908264ac0b08d48ad5603a26a55cca2056018a8a4c72affd16723664f1aafec78f228218ec36e87a2abf7150c2a788ab8f1e190445554b7a96e1a9aafcc7670b121b12990d321239949562389254a8330814a0c546b8c3251aaa1dc41528754fa63bc93e8aa7f082ca9f430b82820c2a002c04f0009546631e9518a8c304b4a30523f826648fa945c779251544f6212913cabbb04d4aee53538e124d4aa44d1f72911565e3919596a503121494052f38e1a4bca459c2191165575e11495d6ab9b104cae655b586b256d2a28c22728a1552609695488b9b087c2e6551d840a5472165c671059507b610581eca8cf083ca335447883a511a461c53711854bae39292eaabef105428255d3844a574aa18c225286155561119554abeb04dcab047ed844a1fb2a57c5892ab1500e1029402a9031964a404d638c7a358aa2fc14128bd510e1ae944291631a1c45854258cda52baa00c40d284902de06180b69fc30884a004e9581923f82454c0d51d29228e39488a891331ca4451488f84362262266c735111d0c5602483148817102c26643cf882a0f3aa2bc73728ad5716206927c8c8f18fc323519b8086466a172c2e52b8957ce16093b0abe31cbc90c55ef8e321e0aaf6c60f2bd71c543b555e98e7e1772146c0b50d1e0e2c8e688c90ff620cc146863708b9579e20e8508a47b089c91e55e584420772af1c41b0d7608a431355e1880a03543d555df88321412aeec74506a9176e39e85daabb7012c09487b8a73b07749ce81deabb31c542db55d78d6e098416b55d581ba4b3aa0bc417282d574e2d881e0aba304d43dc55cf81b64bc2ae6c04501c6022c01283d0ab97037405c55c981c602c2a99c2292a65028605180a10ca9571e07482290d760b5aae2c2e30065570e01881deab83037423b55bf8e72384aadec153029e477aaddc28f226f036c89b53538a824d4aadcc423088556de272853d0e961b3c25055b585be0c62ad9c6e30dd61d8aad8c40d07d951461118262854f020ca28429f854e192c14f55af8c025102ad6d1410f1e1c4c38d84d6ab57468c38d86430f1156a6293852909121572ad3c6050ecd5696173838d26a15666173838d2b3151ee32c947aab47036496755a18912154c291559f86b2467aacdc4652b3556763728340ab3702d477152ff8e5a137c97f559986c60d02acbc6ff29b94446773911d08a24442acac6910ba9564e8d095390df55646264811ea86f1eec42784ee820f041ca1b558f835a07aaac6c03d07fe1eeaac5c40f011556263aa875b01f5561e34f8474ab0b103c0a384bd0afe1402ac1c0dd0175560620b83ccaafb16140a3850884db1074abe426384c6190c13647df82321f7c1f0557f8e7e188aabec14701bd5226016820105d652222e6c5cd04021a54312491d8ad224740ce557b8b9e10441f65579881a0faaabbc1dd06660782abac1490eba1074282557388220faaab8c3b708160f32ab7c4150a010f761fc83dcaadb08ac045556b81b2) (ReplayFast.packedGroup 6 0x1ecc59b4015959e2c3c64c8723050a2e2462588c710ba4d4446587e1118a47bc5ed82e70ede287c50e87030e86302c63187b306f2121459b814d0a2a18d4214842b11420b6c16e80150f521f943eb818f095a137c27f855921d5063e08c818f01660652142cacf161e3264391874317b60e34605937d23464e0c59b822d029a4f24346838b1192232c3fd87e10509063e08c819d031d312e3cc8c98850b0a143a084ff1896156426f90ea850b0d6416f959f067e045c0f3818f275a0a12ab0c64b04d1547e3368caea81f1be4b40842d0a554ebea07877ca6a31c0c274834d0e9548e6b0796110a452c3e5878c0b24714c860aa842f0a5548e691c87230e064c8299bc68b0f294c865d397170d164cda988c5e3114548e65878acf18162f7275fc67104d137ce15f826928424eba61ec2cf0ce248e4118971496f71654b414b0f961e0e345878acf16f60b9c3818c1d090a14dc9a5853726a22b4433483790efa0534b9788b4983b1d0c27f8c65187a137c3d98b250ab20e2c8754b7b961e2b3c3a0870316f6121429b934b0a6e0b9c9a8870315a219a43be88b5241642f460f4b7b85ce4d446328abb0e4619a48ad87b306f208b4592868d07164c848e6838111922dec3fd8359067e079c45982850ffb056c3fe4c19858e0ea2587d6f7159f5bac6058b0f18c65bacad28acf07361cec7098c910f662cdc158951f18392c3eb758c0b161d305e3d982ed0401302e0ab9204961f5bac1cd873b1c262c3c173870326a21ecc9af82ed237e05340a78df303ce302c60b8c1904023afc32d877d117622d4258920b2d7630f275fcc5f1892492c2588856983302141af96b6982f14dca348b7b2e3a30f48b384b11175302e1ac9560961f5bac1cd82e70e761c0c3a193512e3646fc9e6920526720bb4b1886430c9e08fc9a2814d029e49649888c190cb61df445e88b510de482c9258b0f182e27ac605969b0d1e0ac4b1d961f0ba9305e60b8349067e079cb8e4c19970a30645658b33070202d41458ebea6231cec1ac959f067e046c26488b32e3e056c1d4821b04020b5c0419310add70e54b7587032e662f6c39d87032de21a5c5db973109631c9c26f84831092217425893271c6d0a96118869b057e0a94150942103ea07e413482630cea0782b78c73b1c265bc2b99c73b0aa6533ca2b8e130c9219ecad097090a5a057c5ed8bd70cce1df445e88bb10de21745ea96938bd25a4c8ff86a6ae6322ecb8b572fa416492aa31c231057e518ab96d1b52d755cae32c888098bb03c4a304c178cb61c0c3be88bb116a2174905969318ba4a7c60b572982e605e404a8158a3770774b1991baadd75c6c3818bdb2dd614dc5e256eb97ae196cb75877cae4f50840b7571d95765c745bd94cb22cd5c96072972384360b5aab0c8b302265584acf57218dc2165c8cd8318add722d490596eaae3f1dd438e83192b26075ca2b91f8ae3b317cb508c5cae371cec1ca8e12ae3330742318c90ae2f150495e439f8aa60e7ab40c2e92d015c56a108268ae27435c86f874521415c463319702ae1f1924b844b6b970a118c5b5570d8e72154c90c570b89be44b22dbd6430b6d5bc6b788bd6ae1312242a9852aae0f194c29457058086010418f54cf8e72533ab81c34907921c0c410883f274e4b740de8745062e042c2555701a5b61e62b36c8bf25794a7641488710b26198cb36929ca3cf479c43b54b18cc60f2421286930cde21dc42c8871105252c496e56ffa93a0f5420986bca963177ca5856fd90b621da9e8cf4922561274884539b914247bc9cd50a38e7e22226c9c2190401342e2cb871927a12a0e2f7948109321d1a3c8ca831662071c33285a685f34c043b9879105da364c0a781e306163c3c6858f2905f222826c9d0a31b26126c4508f2305b253dc1a056fb88f64a52b7cd0d72196127479856f7978a2f6c9e18bdcadeb1b8c26c56f382ae4e0ab78cbb7174e4bfc5ea56ef8e72154c3d252b98a6e4ae485e56ed8aa64852b4dcabb2d362f12587cb25217a2c3ab75cbc5217a2e9ab74c14d2d755b9e7658f8503023fc2b72c41307a95b8e1e48bd2adc3029c13156df8a5e4a7a1adc2df02260d6c18d56dd8d2e1752a05c727281638dab6dc41507a945e68bc95b890a714ec42956d989025a32b6ac53b09ca1c0cb3e85ef2daa21c436788ad0e8d214e230885310ed547e32e951f10ed590e02280430b7916deb2185b6adaf1ce426756d58e060f24961967ca2e745cc43b56d384c605b418b52f3890a4bcaa8fd51f242159be241966eada3055c11c9388ad9f055c0ba56cd8e8e12642d1448d823a123408454aba5ba0f24a5556cb8bfe51029dcc59527715b266d984a0a5171d0494556c789b61282b62d1b5268d5b0e17286faad8318541e656bf837a4e9ab0dc46321cd504e279873328255236174961b03f206d432487ac83f707eca4656bd807e01040b856bb8a6e492ab5cc5370a215ade08f8340ad6b1c5498354778dc651dab59c4070f715ac61e495b89b67177c1e28cae9a1b34346d956af8e621752b47c3c92d1d5ab63478880ad571d1c24a9480ad53015402b85dcad4f5a7448656a582fa143431b8288ad4706cc10056a18cfa17a439285c6ad3f07f4b0a569d8cea16e2b4dc2e707364d42b4cc54502ae469ab4bc0f1021d5a5601c803d09515a4e2f487250e91)) (q (ReplayFast.packedGroup 6 0x2eaa4bbc7230e0625dc4bc8bed2aaa22ec45a885d22861d2c3a383490bbe1b1c5f485d307120e2c1d892cd16055dee979918517bd317e381865b0a6e317c71b5241840a4902bbcc7130f115dde0e3903aaeeb424c790849d21155dce2ef85b8acdb216cb365771890e4a52bb7d617231e4d1abb6c42511011f5e2cb87d6ae431bdcb9055dd842e5772b8bc72b2dd5518e1c99462a7e31c349f855558e125c5aa09c54d28254b7638692dca6e719949b953bb8e6a4eea0dbc1b72aa94d36382934caeb30da4bac576b8bbe178c2ea8cb2aed310942988448aecf2c8c5a483db16315d963319748aec70ecc1679282aec35bb43249234aebf1514291c6490a455d7639e86910d7e1af42ea82d507ce11dabadc41908ed5b7639b96dcaeb3089418b42cb859e0b2ababc53518895d1e0439746aeab02d4776575384420ecaba8c5e90bc62e3aba7c54926015cfeb9f9346ab435bb432485452b41590e3399642ae930f24ba4574d8bfe16e2ba5c8bd10525d22b9fc5e32e7d45e62119178ae931184adc54b58cb217bca6294b52e895d1e03f8478a99b19f42f494ccae8b1a0423286a4ae8719f435257418ce64edab9fd2ed24ad5b26339871909ca1c0c41f885d2d914b4e1e285df25a55336a669256ad935b2492b573d8a925c7aa56c5512959484632e9210acf71a04232967aae7715243c74a738ce21a54539573988ca1aaab9bc46b0cba1aaab9ac67f0d495cce12894ba98971a2c6254c25a6ee3092b81c53b2e055cc62ad90eeae5f4ccc2b553af914e22949099143275d5c0e42e9702ae3f1c6c8a0570389ca5c0c3a5571d8a922c3aa62c70129894b6e96d91ccadf75becb7554478456511ab8ac677276d22ae2a188aaae1f13842b556f788ca15aab78c66f10695bae34591cc82e3050c0b856d3ac521afc3049254ad5b1a34b5656bbad7605242c556bf834e0eb2b5ec1a7075d5aee2c595df0b195ade12e82610ca95ab63458b18abc31a9c35295e10e8d5aae0d383b2ad3703e4b1e56938d221762b41c6070e7a1a441f385d4acdf0aac1d9565587ae115a9f0c2b127c1592e33e9692ac7715045f25631ae1e5bb2b0fc66d0b6f1c742db5619845e0ac412c54b38d3252cab08d2e31dda14647774a838e062a0ab06c1572d7a0df4b068175003e01bc17080b0ac1b055cb5e817306fa497e010925e8c6b1a4431a4c4d8e060f2462655ef8a8e520633b878ea8f31b8c3208528a8175b4cb0653eb8d2212c29d3d63b0bb94e6e2a3931ca6a31c0cb3753498cb61df296fc41308f9497e0388114a43b165434491c0a3bb055c2ab51c980fe0b5a8bec1572e0e4802875c2bf03b537ce2a395fc9bb308c46f94db38a8e2c3a165c223238e0b2a567c2cf159d320e2318ba687bb20641ee4c6388461a94993845683f708dc0fd4c5fa692229a31ac66d0c69316e20d847683b708c40ed4c4d8bde51fca404c4b88465952624c70325bd30762f485c496631c8c90f4aed8ee21e54463939b118927b6381848328151f5e2cc861d1bdd1e468cd834285f7217441f8703095636cc3a342f9823e0cf217ac45f2c310bce163921c85bb17bc32c87230e060bd200ac0150fae1c8c16e867f23cd00563eb82dd002a0bcc17c8c0b2b4a0b9c99c8abb164a0e2c158947885f359dc5d342f59192231c59c887110ba169417a8748802b00543eb879326021c6433996430a8e2f144f693cd071a0b9c9458c1c85e7316c6058bd285bb00543eb8c5f0e462cc417982f90b3e164c3b787030792198c16e93cd240a56941739339045a0534b34965710b21a34438879085bb25bc4b68bd70cde0b746438afe85f3164c3b78c830dca1c6c5ae93cd240a4ce4331822d029a2bb4346965685e700543eb872318be2cc42cf8593090a1dbc3818b0f18962f5c5c293cd071a569417393390c86193c11e93eb16661e240f1868d07161b7437191cd205e231c62682f305f6217417c874a9663318c2968c4917a60b9c99c8b31190f1a348f34c498e3219ccb21878314362f5c9e682e7267210949458b3318921a348ee4c838f062f5c5c2920505ce0d640b1831a98c74c045878c8298bf005462f8c0b0a8e2c3c5eb4c5f802a1f5c3c98c630b3e2f144f689eb18be4f348df838d240a054c0a782ed0cde2c3c3298c1d02be4a2401983ad075e5bfc1b0923b07c60f0a631cc631816151c9808bd298c7317caf78c5a989b1dbc45091c885bb0e4c1638695106a0eac36183af05ba08ac073917c98972c3c9808c83090a0b7c38d835918960c6c43983c90a6a042c42184a898972c3c9808c8305be1c6ca1e83590cae5afc18c4b8b9142215c2864b89894a497c2864b398bde164c391876f0e062324463887110ba5aac4504acf8cc64e9c96e81bd0bbe471c35f47d78fae2b3c1c68bdc961f19bc3c74acf8fae288c51280150e862f7417395a518164ce490293cd15a2319459c814d045a1dc456787832516324c27f8c4d0ab2197c34184df1bb2595a567c71b0e322e2c6438665038e1e34296964a943f0b7c1ac833e8faf00541ca971b06ee4614afe852d0a8e2f5c5e28bd3174e121494a94a72cf91ea6a6786492b4118d62ff86be88571a3c211888285bb0d840cf83b085b7109cb5642858e76155c3d24195859e0eba00acb0f002a0e345ed418f858e0a7a00ac015161e2b3c64c838b17b6) (q (ReplayFast.packedGroup 6 0x2c4416d86610e2e317c608868108c6108c1e495b9104e208c410882d25ba177c2f08c7125d35954b6e4c5f967a2cfa611cb1105b6198459f871718ee150461188bd105230c4ba48b3d191d308e2a0934705b52c4616d8b1110ed2cfe16d8717196e196438d8cbb0a820f24aaa88bd10522cfa5f4c54125ba463c3c24b3fad2230e2588c5372d892306242968e85b70b6c38b871d16222fa416d871d0e2e2304653971b1942196c37e85370efa22d4905929f1845230638b82db0e3a2304588cc6918162f8a460c2db0e2e1c745f48b11167e230c4604b118e2e1c7416d937d17c515d610b84e50a7a15ac20392fe85b70b6c3918c5f116a450c9e48c5f116a450c2ba82db0e462fa438e8b1107122c04b79932d164d2c4639191cd0d162c4262fd55517d115d65ff8574885305342144bff86b20e4c1ee42db8aea0b6c5ff933c987f1044112862697ff317c00a86dd0aea0b6c34b8be90e3a153c5ff853727ae2f1a5ffc2db18be00542a785510dba15d434b8be90e3a30fc62f801505b615442ba869717d21c7437e848525d22ffc33394d4a5d31bf436e92e9096218ac45d877c987f30fc25892ed9176555262fc71d17d2317c97652fd8cb651ba976c4e50dfa4bf28dad20b10ed317e97682db85b61c741c68be6885359a48da955487bb1b9436e91ae85b71c7437286dd17ce4e0c1ac8a1f2436056c89e42718d6e19520f4c6890e4a165429b84850eda196c2f49215114e1df48ec8c5f009a07a427488bd117609c443e886f05b6220441f885d0b8a1a94214969507ba5782a09c6e50dba0d641c69205143e305c89e821b02b60ea22f5c039007a12aa2bac575071a17aa5efd72d28dd17ae2ba86dd143e0d6460b821b075515d638e8bdf0bd61c745f3857507162fa438e871b0dfa58ec33391fca6db23145f5d21326e917ae36e922f17d61e7c2f5941297d71b745f552ff8ade15ac09880d32a814bf698b8ba8a5db0e449b647a78722468c32587a696774bb4aaa4b1f8d2652822bac71d0aea005497e948516762c7c5a14b3d8dc61b742a7975f29412c7e36e871d16220e54b8d87a5167a154497f8b1ea90b0e4c2ba941397aa005297ed2fd0e462fa49d5cc19266d4bf697e871d26fa2ea297ec71d25fa2cea2bac71d0bd615d459d8b4325fb2fa48a88c19a62a23122bac5eb09ca2fa429e871d0dfa306445392fd19460e4c1ac82c72aaa22fc3d793ab0aea118461352fd97d20e4c4bb81972435326e39292fd114530665f4871d193e25dc0cb87230a7a0e4c1ac8c9b1832292264dc6fd1843196c3be88b52286487a2f5c4e517d214f438e86fd0bd65c6c64d865b0efa22fc3d7856b08ca30829a0c4c109fd229e392865b0bd2534a2f5c71d2e361bf45f4853d0dca0e5436e8359067e079c90a8a2d14621c9427282f1262a2184453856f0ad6495c3a5813101a617ac2f69540a62b484caaa52158cb65a84a65877ca27b56944594c25a56a4dba5f4c71d0e362fa465486dd072a1e8c32591a317c92fa638e87170e3632945f480150e4644f45a093c9119220cc612513d8e3a1c6c3d98be497df036405c4beb872a1e925f4c71d0e362f541c68be497ab069c90d4a839192231c438885d15052f26391948516612eee340868316352d861ac81a7075116d638a85b49547071c90c49798492112a2dac6930e5e16d22fdd4ff0bf50b761cf8bed05ba19bc551973b17a90b765518bd512f22fbc1cf8bed17d215248c1971f26022fac5b08bdf05ba2cc2541c72315052a8e4bc8bef073e2fb429d8aa317d613945d58be91b665dec5e44bab966211ac8ba4aa3873e2fb429d897917de1dbc38993d30f061e2c8a0918515462fa432b854717be19fc2358bc90b26121443b8425243244f442c8249110125e69a08bc9242a2f544bc8bbb073e2fb45d5842308c24c549608bdea68325e45dd921517aa13744298baaa42b25e45dd839f17da57ec5e4974f242a2f7a90cc877294e4fc290ac39f17da460c9898bea92f30e7c5f689790aa24854581c63b2e7525e639c839f17da2f544bc8bc90aa6486423a8be90a7611ac2a3912092f32eac39c96df10b220cc8c39377160525de29e870909ca1c8c9a0439faaaa22d4905839f12f22f221cfc39f2f32555445e8833116a450c5d5854d091225dc5f793370e421c8c5f584f328264e3c26794f72ae24c224bbc4230a9a1224a5696ed2c3a5d845f4867b160625dc23180b52cea5b5abccc39f2aaa22d48a18bbb17564a6c5f797978a9e5e22bcac40f07dd0e7eaaa88bf0f5e2f541cf8bbb110a2eaa1cfcbd52aaa22fc3d788b5228622f4419854117564ddc9a78b03073e2fbabc9c7330ec94f7e90992be9d7f0b3c75f52c78a6247449ef879910b61b3c96355698c7648be1ca87a28b6b19b4307956924ee16d435e922f0ec15e4645b8570acc30284b30578f81360562bc6c4511f2d5e2ea108ec2af130e54aaf556d883655b2bc3ceef03023e7abc2c5470f1d22162308884af071cac90f578188ca196c2b588b70ef95dfe1b187350ec55df63918794a59347449044977a592160c2c284f317d613c427a84db0a9252b44bb52c989e62fac2c185850aee13c427a84db17d214b42a4865d0e062fb43be88b5241625e45e492c912ef25dc5f752c98e721e849648bab0c922c0c05a84632e124b8c7714979a17a) (ReplayFast.packedGroup 6 0x2174b6685e317fd1ff6484838917fe45443fe88c697ff504c1cf4b3f8d2259742ea81e7189527062a288b2921315045ff8909181609d416d8723268e22d48a189258f2a1a2c3468af8921309d4391932d05b615049a388b522861e54346882715f922ce0ab97072711224e37186dd11251ff642e91cb04ea0b6c37286dd262259cc97545f382620674913834e8be31a4433895812da515d61ac96aa85c30e2c13a87230dca1b74ad2838d240a0d6450f93cd03ce22cc11687fd23310a3629d82e112124df42ba82750e46139416d871b05e21bf459f8799118e232c41f885d0f5e17ac92b874b0be217cc97f804f009a249414689c0967f0e248d193830c96194c0b1815f167d15d613a84e50e460b6c17886fd0dca1984412932d27424ccc45d8389071620fc42e96f30ae92426170853b04ea139439182db05e21bf437286e322f21984412932d27424ccc45d8389071620fc42e917d0aeb4b5c2f592570e9624242ba517985c214ec13a84e50e460b6c38d86fd0dca198c979970310c6231c2b78799278e065c1c4960d25ae2cb26edc72316625014a624c4b87ae0a320f8cddb03e10b8636e871b04ea0b8446382db118a484c412872310ba1394a6292570bbe178c608c72305ba2fcc34885d70baa51040f383d716120a345d842e184ea1c8c8a88795278e4cdc31482dd04ea29ac17088bb28dd29ae38d8bff16110b8616e885d24ae177ca208af884eb09d417082db0cc251bc45a914318224ba45354c2b918a484c4124c1184ea0b8416d866114d651bc45a9143241614f438b937d278e302c90293cb165529d68d9920894d71c5c53582db05c2198413a93f9117a20a429e974918712096330946e88435294ba442758dfa1c5c16d827505c229ac2108c97104a29d4538960117f1209663f8c390792198443b8c5f10b248644388829159e4fb412a8ae688431c5c2108c1118c21c5c2108275104a19c416d82e10eda150460d84250d164a7c94e885898230b84aaa882504ea0b3c16d86e3117a21c49f881bd06b2502a412c2e12aaa108438b8acd05b60f2417085410cc21db42c988bd10e24fc44bc8c1a88430b6c1708421117a15049a34421989645e416d82e10cc215041e4887127e2164c3b6897925ba177c38b882505b60b843308829290a164c3b689790e3a1c5c36e8797084230ac318867b0baa112c2058c0584aa432a210c881084210946088545246a4fcc6024c4b8dfa0b6c13a8871159e1c5c4138aa692f320a4211897918952b3e3388acea90b18dc4bc53f9aaaa0b828bccc1905c1317e85e853725b120f641e886095cb0f24331853b22f10b8638b871b05c232ec535d71b04e90b8638b871b04ea1bf416d869f14ce29ac1708c5f15ca31f262fc2db0e2e1c6c33183c917ee317c5a8868d05c21dbc2c993f90a7645e461b53f994d229b4b008c948943120c25053d791924f1a9d1c485079214d42544eaf9d5e40ba991c0ef02464fe2250c4dd094145e6230917898bf1c6c38b8bf70e361c5c170827505b61bf462f96d118f9317e5358a670d3e2b962128535090a198c1e4876f0b26486443b92f310b2215c4388829110220fc96e844b08861a142548211080e033c09785fa85c31c6c38b82e115ca08bc5fb87b316a10b8613a871b0e2e0b845a882c10ce2317c63e862d045a0b6c1328269037a029c645c3c92d124fc2170c7170e362fdc170814d18be31f424286370a2a216c46593c698bf1c6c38b8bf70dca08b499148c38fd62032412c38b175e4df458b42758e2e322c38d88c3192a209462f82db0a7609d461b48c3aaaa209445a91431186302c974d1510e2e0b749e38bff160d230e6458c5f05b6196446187170e3631f463092e928dd322e46187170e36322c63e955525d322d48a188c3104a1c5c9e38b2b0f662f32645c82518be0b6c64592e9162319642a083c916225552974c7170e3629a4536960117ed47c61e4910a9963232443892dc84eb19fc32c876f0b260f2423184232d2245e4411882b228620b444d915108ae09d465883d7226a2d42645cc8b118a484c38b871b2aaa30da645c2db0e2e1c6c8a88c371856555445e887125ba177ca2093c7162d317e64588b52286317a645c7170e36555465a4c5f904a1c5c8a893c7191632aa461c82505b61c5c62f8661118614dc8f88c309187209438b8c5f0cfe230c462920907120b6c330853723c2053437e92b90dca0de45d7487b8cb214bc1e4842510ee11ac43d48278dca1b749cf8359071a48140ad8826a3b71cac9964c8b97fe2d2a62fc82505b6164c38b871b0dca32d461b865917ee4df45a884270d021dbc1c58c5f2ca6053417091f315ca08b415893a298bf1dbc42c8881045a4f32612c67f24112cfe37286e10dbe1b741ac8a1f07520c5cb5b88b2967b1194a3788b7229d21e63968878904f44f450f4825967e1c5c38d86dd104e20948c38b50904b1c6c38b8827196a2cfc341871b0e2e0b6c1e48659186e118c6118c7d184a20bc41296910a762cf464a4c25816a108c22d4c23984a21da588d1db2d21209e6118b3f05b61c7438b88270a7a4d1c45e882910e215843308475079211ac96e97492206177c2f0840b2dba30aa413cc2305b6198459f8717162215041e48c1b2d221a042318423104e208c410882d25ba177c2f092e919152c462a08b3f1846))))) (q (q (q (ReplayFast.packedGroup 6 0x56945668c8503c65dda413d20718351d3e3a788270712456a413c64b27b11d3e64b87b307162cd238dc7772d0916de0de93f089630b8464b84dd18ad0b6e0cd804300820c72143c42f0b6d09d68cd85dd187e175a0cdc2db04ea0a1c989819a850f12c43a782750336137c16d8bed050e09d40cd84df0e4e0b6c38d86fd185a178ca3f8c48850f09d40cd84df0e4e0a1c16d871b0dba1a5c6268bed18662c7c00a853b26511e9e1ca959e8e9f12c438d8c1305b609d4608819a89630b6c13a819b09be2fb444d86fd05b609d40cd82870e361b7425880152cee137c63c874f0a9e4cea258c6fd05b609d40cd84df0e4e0a1c38d86dd296a1d3c34b84b110c622123a7ccad0e9e30ca38ec59315c91c5e75d8f7b03023fa20f4c04d2481066e14383950dba0a1c13a819b002a384c16d871d0e2e4efc3d292330aa2153c30e81e917fa2c7462080b50bc63bc4971935f176907a616d87a7050e09d40cd80150dba1e942a89233277e384c37e8acf161a300c0f48c008f4f0a1c13a819b002a1b743d285510e36209c5e0419b850e5c6c59c8c090f4e09d416d82f10dfa1b9436e819b06b2287cacf95f5227a45e42f78bbc833709d416d871b05e21bf44f089dd18a6066c60347a79412224c143827509ca0b6c38d82f10dfa1b7444d8c0d0aa6287c3d381e714aa30b461987252d424beca624a5589ca31bc52a8a51033632b2637c725296a2fca606cc1318e6323463c4a0991260a1c13a82db0e360bc437e8697299e28245028c1303365c6c63c4893850e09d416d82f10dfa1b74449945722f2177cb6e84c92b3d224e16d8275104a22fc3d788930a7a0a1c27286dd181a1e9c1cf4c0d8aa615ac60684652e3631ba646c7252969066e27285ef033530261ca8286967309d416d8a8389ca4bca44dd71b050d1d3e39383db0d0e2ce22b9c6811505108633192dd0a7610821e3c6712be50a360a6920483371964ba28465112a226c410885d0f5e168c2d2874f0ae60f1c107819903365502143c28705b6116414648938e4a14f4b9f428d850e0a3416d871b0dca4b74435920b191a224c6409669029a47cc5fd48938e360a3413a828705b64b7443888ad1c6e316437e8c09002a466438e840b2db6224a8ccc2750dfa0b6c143828d0e36302400a92dd10e222b471b8c590a9a47c2646c71b051a09d437e82db050e302400a92dd10e222b471b8c590ca632343d88c80991b0b6c1438c2fa5ba46d44354c09a5ba21c445684e50a76495c36792c4959f198495c4459959e4b72143c27505b617bc1468459050e222463d85410cc2555445e8829186a5d248cc801488b30a1c22c8889a6ae555222cc2db050e198413a85e3051a11642a08889191a51bc45e88292e9230ba444c2db04ea178c1468459185e0a1c16d82750bc60a3422c919918e9116614691a308b2209c5e844598d22116436e86910bbe5aa44448287051a46644e3969e88b30a1c2a082db0dba0a3413a854d08b2466460451cb8ce253928d1c2870a8209d416d8661002a51bc45d86fd10ba0f2441f97112b6d36ee74f857f1dc90a1e13a8287002a14ec13a828d0e360a1c170801518760b6c331974908c220a4539c8650ad5270607484768f63151491a445989be1c9c99442878dba1c6c13a82db0bde0a3465c85df0bc632cc44484590d8a0aac348962915d2079c38e91a308160b1c5aa8a73187608bc331859308461a3c31c87b1050d116616d828d0e3609d43318c3b08be1c7436e91a30816177c2f18cb30b261b8c22c89c12d62208c539944116aa08bc2154a73879236ea4e0c535190227045fd4459851a1c6c13a82db0bde32e461d84230792198c22f86dd0bbe178c65988890d2229e453d8ae90ce229cc35f821b24aa1164b5884470a5a029c0d0811302f1116638d828d16aa1a3c21186dd04ea0b6c8d183d7104620b405a8458a347178c2f78cb919661a44bb551998a820b6c3309347117a20a4b5882db07921c742a2910908160f4c1ea91170056020c22880bb1dd945e629e84e5104a22ec41f85eb117e1ebc42e88bd10e2198492b85a32c2e1d3c36783c7041e129497f800728c1312e1ca92329133178c44c4c1189be2fb25ffc537268d2fb61e4955526364d4a59cc5e329712b3e8c79554950717bcb3c4a6b841e585a4bcd1250b12404a3fed20b265d1b66b6f847b266d0b862728014851b209c14682e10ffa1c6c5f688c523de4a7c5d8428d92f20a3437e871b05b609d43fe82e112f21b643918b310f320e2c9be8b4c8db32fcc59885ef16722f2446488c70db221c441f94aa92f31ff413a87230e36209c53582db0e361ff41e4866305c21dbc2c986fd119221c456793f1155225e45d848b387421b12146c8c90ffa09d4146801505b61c6c438967d17fd0b863fe82db04ea2a0c38d88b317e61ecc1708b4c91671ff413a8723182222cc3ca871b167f1eccb5648b3982214b43fe82750e460b6c38d86e30dba2324463887111661ecc624853525ba2cb463985df27d65d5c59f8c1297db1ff438d82750e4629ae8a893c914d62fb2608c7fd0e360b6c13a8a830e461b745d89337119221c462492dd0bbe30425ffcbf314be2984b008c7895072a0c59849098cc21c8c2f191511192231c462887110ba484cb6693468ffb242413a872305b6198437e87fd27421e6446488c710e2) (ReplayFast.packedGroup 6 0xcac69054a7842a08341098d6d1b2a3672a49c22b1525507e2cb85990bde17a451553f380a64fca8fbc04f1bbb0fec9314dd181a2032c6644d9b826604946924d7582f633025cdc04f009a35d25cad41f1b811f2e0988d9a8d6b080c8fb81c483db3774a958dc481db16646e88b9b267617bc5ca40939a864ef46a281ad01da024c06b8d010d6a352c3e581ec973716645cd8dd0a8ff19142cb863d0b32187496b86c2a86f165c2cc9436a8d70fecae854378d764a82a0fcdd7095e349a6dcc4830951325664a8db8996b37bc65a8dd2a82704e49f143ef881e0fbaa08c6e90dea502e029805709a9502631e86e10f114e5e0289396a7f3106428353f381ee477a9ecc0f72a852b3e2cc859b159d4f2e9279510a77b086c14991f6a743024406680aaa71304b41078303069d4e0e04780aaa7030a5c97841ed860a043a009c1ed0b82004c1f0537d81de048c08c400d801a02aa8f0c6f70dc20c6ca0e516d87ea4b5c6af4ed984aa500a675c0c501a233aa630c6450c7a47846308ed90d7d31868b6863d106a0bcc10f8c60a677178c2f0845c99c74cec0bd817d19c54d4e322863d0d86039ca354c8f8dd2165c2cc86e1191e1d8299dcd1f030e339a999cda517f54cbe6a78d450b82356298dd31b1bdd4ca62579436a63735f42e08dc6a62337bc6dc85a11add361e6a68d5897d31c345f44d059a0a361a64bcca3192e2e7289ec64f0dee44f297fc7f904b54bee20e92d6a5d308ac63052d7845229526b5c5970b3a32aa6b3cd6b198a10f46b352c59a8e09346a54da595560e045b44da3999a368c21e8da497d319845f4529daa023462920cd2b02f634f268ecd1d19ca06046985227843e08028f8c21b23ed47862cc859d05a60b1c10051c38dd21b843b151b58d760eca6cbcd730b82365a168c5970b3a010c11082d103bd0fbe2cc859b09860fba8d1c5190ab546663a291aaa2f31b843b5513dab7a47ca87bc6e90dee16642ce8341111e507a6a6cd4d1a8540ce18194609fff1bdc370831a9f1f00ec1079262996f16742cd8cb69b0b03442f94d059a0a12746c24f8b8c7a1b840b587889b1b35bc6c6824f19b93b6610f91f69da3020c04086209b771c1c8ec4cb7928644fa65ac6a31b1932b637486f7052e0a4c19f4cab8442077a650cd592a4e351a64bc1c715c532562cb859b07a5323e3b1841d2541323607f9528990b0c04181903298ef0e4c1d84c6f883211f2630c41b14a931462a887a49883106492a8508987f504445d4c31802a10a260dd011225615a48914b45a12241541278e50932f159c2b2911e931f1c8c297870305c21ff4a6f497985c21d2a4b7c72f294125a633386ff0bd2532495e48a78c32186c045456d8dfe229a26cc4d90ada014402b895f111b449488c84511ddd1366028856d09b225bc029845f2f0e25e226cc56100e201d4280853b0ada136c26c8969131e22344af498fa2ae257a26cc5610ada01c402b805300ea122426c89658e661422446c42700ae014c430885f23de450c94a888d168a12044b289970e7213622b6c56d12bd21968a882dc8adb15b44c7870910c915b68c2856c8bb301c403a85088adb01d403785d908ee15b2603c725238525d6345977c90cb17644b784db262d15b64ba85d912de0094028805300ea136c1e8853b08c25d941e48ed110523e2c0c088650ad917662be8577180e257c60d89690a9a259403880750a0a17642a0898e8bb3015c02a802500e601d438993010f120f344ba863b0cde0f244c0939308c6176487b83db05b9306e29a8c06982301c403a85048e6f1a5c39b96a898134a3c80a4c0792be15f42bb8c090afe015c02a8021003e014426d8c0d1db236ec0bd8e8b02b215344b283db05ba301caf44c0d83023ffc22890049813015c02880531f1e3e542288e78980f014434c975511f9300e30296ae9803014c02b84d897e326d44d9803294b712bc7cf4a5980ae562a22ecbf108ba31dc52d8a5918020a2c98e4c0197e2117463b8a5b14b2055c45c4bdf8a765d925a5d7090c92533a400c21310012b8609d93e288bb11742978ae110ee2164414845d18625d948c28ca095cb05345ef4ae1996a4d6422ecbf12b4a2b84600842915ca31dc22e87b3279a2d2c321868d2e7632d429b866923c130060a6920517e111762148cb7072a11725fed20b0daa4a525f6c22705ad2f6629c92bc95cb2fc452d8a592c01074e0cd81d32b6911763c9873b15ca21644198b8718a230c49df87a50f4648cc5a5854f0cf632ac63b83db016a109c22e4b878aa2557a59cc5190a952cd62139771256a117258ec0b925e24e02586c17d1d992b965f88cb726be05343d285510a9e314463b8c31090e5942567c40d07dd2b360cd87770c9a10bcb61449183fa57a2143c48f09221904143462b85624842226c5932e551116226862b088929562cc85970c452826913819c93c355548c793f0913722f443893729127231490994088b6f555445e8871033616dcada4885a46608022eec65b0efd10a62148bd88baf17742eb83bd2ae510a6214920490c708940ef44298852055c630474f9efe060476144298e9e325c1bb84291929209e0cd94928e9f218c64a874f23a2209a431c14d071a1e4c285874f10c64ef442d88cb104d218ead58b8705da1d3c60d855b10c61c643c184752c36323a431c2f10e9e)) (q (ReplayFast.packedGroup 6 0x13a445a914320a113a600c81bf0f663384a6142499b0a02a459889751365070633685b8837f06fc6788d85003202a4391837b02ae4cb447041bf99e2236a054c0a919e223ba054c0190cd21c246c2876f072602a43bf88bd116a21c4437914322a22934a2081ff0e7e177c50f894b26e628dcb65845d0cfe487c91486cd045a220c21189b881530e04670894a806b152401a406d8a92142200cc01919d601b467080a90f66259c4b9887710ae20fc42c8871090a1c0c6c287230ede164c1e48663243231242d193a31142177c17e9441128902a66758a371296280490c81c719b623ba036c0790082011403e854700da30c4284853b27a101b62a38035808200fc6894019808201145348e090032137c4ef8e07006a281c2a2806d0932126c79c406d808201147a3849d220d00d6534801909d2139c6068d890e063614242842510ee215c42d88cb1662297c68788f30cd602a41248fd31a1e23cc4698d850ede09bc01a8043008a071c0e081bf147e1eac33696cb0f7e16e452981eb0bbe1a1436893b88033362453487031b0a1dbc0368019002e00747068a07090a21dc29a92f310ae216c51f883f119612945988a5f2c3e5b2c4a98a5305fa4ee2706ce09181a01e403e80451c1a1104882910b1c0e1412706ce09181a01e403e8d8914d21c0c71088f304aa151470685051c0e4362710cd850e46010c0228d0f14be2cc46ed88c7147e217433a97730e8d3836020804527a138266c28e0914d130365348d85181a382661882e10a7645944df4c0d94d2010401f8045181a137c4ef8e071c1212747224e079b0a29a4391854d137e281c6fcc68b23cd303603c807d14d21c0c01f8045181a390c72292810a0a15345034c0d80f201f4020803f1c42303429a849f140e381c704854d0a09303603c8077007e005c03e8e571ca614142bf857d097a13044df80bb1c1a30346fc4e21807e395401f85771cb536265348079008601f46c48e210a120b8482e4e218086011471090450082010c71284411e2a127482b4e258082010c02290431e2138860218045209638840208043087a38942bc904f093a3c4a712c0410086416424e8f169c43010c02285770b06411c21e90529b1301e4020803f0086011403e8dff1c4238a424e849f1c4a362471354c3a2ce24ba3eac04b0fa9519ea2089aca8474db44ba4e5d807e011472e910d087a449a475ca5311d625149d7c1c72edd45968ab916512e94e5e367921ea1f7450c598505f88d65322828c975134d411687d904520be10f42be9050a1f7010c0228441087e411c2be90409fcb196c3c34fd399c2254a7c5c1871ed93d8e7e983051fc93a5e7d28e971ec52cf632d8b3c9e5f010c0228e649baf1c549ad4d898aee14226c2c7b3277e264a6bac3db2379355e12a88d89a9f1c9423594cc9a6b25cc675898a9a27069c0bc4d118b26220c3f992729a0b15248a04d018e82066c16f871a99ff0f248ae4cfb86c60ec2678c2bf2b0133ae38c964299c3066c16f970499b708c433b951699a7015402886530c920aa22e7d57b0522173c0188200999f036cb91421f843e10442e78620813f027c05f4cc1a8ce508caa442b784f20ada65fc6a3080e0aea65ec21b074a0cf2628c2131b092b3e1818f2e903f17bc33f86610e46487c4649597179221c4a6147df872a3142088d10108a243ea030ca29192a1f7c0308d1f02d6059c693849f19fd024e3918709275e1d22030c7df14523254030816702da3554049843b1aa1024e51487df00c2059c0498161197a059c6e886f702c2193c8f98599277a534c99782dc81271f7c03081611452059c37b86f50c9a05b42948d55192a1ba42cb8d47018e03546738d51191a044424c8d53012618f437087891aaa193c1328d43258a32fca3440939b2a0c841a140618fbe28a464a806102ba0594680849f1aa901863ef8a290dea1bdc0848c8d197a1bd437b810900c21f7c326816b1f1614a404980c9199e162492c81871a71024e6468ce1192a32340b5849f19e501863ef881f00c2024c660816b192a2b3c688849f1bad333e0c38d34959f325456784991a2533065148cbd99c634c2049cc95145205746a9849d1a0101862ce87df0b2e3f84514806100c61bd437b8c8d02120574049481f9452207c6a98acf1a01207e3ef86f50dee05740848c8d103e031c6708acf19e1323601f859d0b364e5a567c49d1929207e64a83c51a091f7e5148c95078a33740668cc10fbe351c40f81691a09207e64a84411b111f7e87b8cdd018628a43ef93bd074e339a3efd0f7197a37446608c8d159e28a4030806500c6325466783a71aa635149978d4f076a12bc1f087df103e003ca9e4ccfa1ee28a41d38d1e991b1ba437a8c8d09a932f665e8cdc998333740678dd3295e28a46ad4cbf8afa355a65ec0cf1ba5323620695069453032c0628cfb2a1e32f45148cbf2baa35d2514c0cb19f633aca878dd119b6031465e93bd198e534c66985c1145201446468cc0945332542cb8599008628a42d08cc49983032c67d8cc119f6032c67580c5197a543ca6f817f199d537e14b92b699f70314a108cfaa9a716642cd95b0a86f0a5c05c4dd1883650da675cdd1284233aa677ccef0302348aa65c3f90f7552e61fe87baa96b0a5ca8541c58b2e1674a7e8fe103894e0606d9380a9570d64a7b4d219736) (q (ReplayFast.packedGroup 6 0x4342d2807b01520e7c00c807700860b5c1c688e10b4a234c1cf868d19c21c8c03d80a900fa33ac3a18627021a01dc00c82d70d4e22044a0870511ca010402288a11e3e360417e90829143010401f8255060a3802440c03f00861c0432c85ef204652dc717908505fe355a353c0770152006403d82d711a63384675839f008628bc4a488ed071a071c470410d91a6169403d80a900fa33ac3a1862719c20e7c01f8043008a0aacac0810d145e2524476838d038e0e2c75782511c3d043646982ab2b02169403d80a900fa33ac3a1862719c20e7c08682b1114223641c6838b0bde1c043918043008a582c75782ff207916961cf86a70b4a0aac158958111b51a9e054897c8b4b33840868d3500f602a403e88d319d61d0c3138723073e1a3402087010cb217bc35394b7112a24bc41088810b49234e670810d12a623ac0548a5f11e629a446990fb112123ce03b80a9003201ec47d88f2892f0d8c24b48f391d623cc02080431e1a407c1808363203923ae08680a914be23ac1cf48f3821a02a452f839f11e623ae15588ea91e7043401f89011c625604479890784aa421a480c0770152006403d88fb85ae0434ad2898a91d70ac447548d3821a02a44698a5e91d7560447948d3a42226fa054c0a911a600fc0e188eb049e38f2475c8d3015210de0e180432071070e01f8043253102a6469810d0086011405481c3086e23ac69a83051cc910de4698437015123ae020803f00863c6c12a8e0a8feb0bfc1808f1a892f0104021902d060a3c9a0e1c0a903865384469892f086f0e7c01f8043071a0e2cb1241c3873e0434469838b045e1a3490488c90ff64dec4df40a9873e1a7c08680190036010c022807b19c2125c4a98437015228fc534866d11d616e439187050b7a08042ef86dd0dca262c1c6833f06921d240e188a4886f043424b8ce112a60e7c469822f0d1a1dbc33281c724e634443fa8821086e4572470c38b204110de01f8043086e387224bcce10082010c0228ceb29b21e0c6d490391e62432c37e83c905fb1dbc4a08a3706060bf4391849d092e5032469c03f0086227447d88ef0e4604344508593073e234ca7088d90cde1dbc587852d2f0a4f2446388e1090a4d34b8e82e091a700fc02188d291f7043401f804329b2234e44e88f2873f3384086801912460e7c48b8783161e1c4c00c891b19d6243403c804500fa152428482e10b770f24882439f803223e400c810d124633ac48686590cfe1a7c3878041007e010c03d807d0b76235c13182ab0ff2246c313839f0e4617bca5b888185fe2b3a3fcc71327a516ee00c810d124633ac469890c88b3071c732439f803204344918ceb121a196434f870f0b261dbc0208043008a01ec03e891b0c4e1c8c2f794830b4a3c64824886b092e528a086c39f0716043221cd555116a450c612410d98323094086439f873e0104021890900320e7c47c84392b4a16ec46b82db121910e600c9555116a450c21c439f80320e7c47d443992361c8c483439f887225b42a0838b021a555445a91430e12196c8fe85d3239e0e7c4c2872b12c613cc1b187670bbe180422c89728873043421c8639918a484c97e4439a78e1504aaa88bd117e20cc3d78019269e240221ac52d1a25096e1c086670b26071c12d915d086a4e1445e87f713d6220221ac43508824bfc31c425b8702199c43588751042220c3fc88bb04b610e49c249eb886e096a4efc7230e95272e01f8043113926763488c028387450c9e4410d933a272c748877b021a19c4022865100820d8c0e188d911ca27841e48f3b060642aa0e1c9cb008a19443bd810d06c6190c0e193cd12e5070eaaa88bb107e15043848041008a27841e4845905b6070c79d90ab0bbe51843b380f32d8d272e6708c19120e1c8c394894b149a2614ad288ef05b628dc475c66d11d5241e00c93c9265a23ec6058906933b33844a49555116a450c00c891712fa569447682db145e16ec22e8723279116ee00c801b0086011403d84cd04021c5430085ba9213066c8b048eb80860114ba643dd833636f200cc019111223aa0dfc5370e12199c96c8876803324240df801906c60e4c39a899d13d623ac6c29555116a450c8a8879513ee1cac1ee94a913952676475853d0ac22424384877b00ee0104022807d0a96267423b84611e7e43fc24e9316933b23ac4849359133924268b18cf111b6458c48488eb0e1236144ef8a07269222d48a1801922c6259c4b688bf0f5e22f44199151073e27849a794410c02269a4efccf122c6277c16388db007e010c4848e2b204a094481c4a078a8223aa500c2c7072633ea4efd16312f9259e020803f034e15140bc42db8792150416d49099b0a23ac00c8e91298622d48a1892f038e45444b995af05b923ae3d98d3513160064748892f19b6236c469c1c71e5d22864798ceb11c91b4633f86a689d319bcbbc4495808601146eb42dba70a463c8ae4249871e0eba0dfc0191b0a19fc34289fd20b627da054c045147e194452f40198492361400c80a90dfe13a448488b5228625d40df85df28cd06fe6c2801901521c8c27488b522861e641c488bb10ba22f443882490dfe24242c981bf04861dec3b7968b0e921d1c1a484950932228416c962105b623aa124cd8509d222d48a191510152361427488b5228625d412486d12d9626b2368c0a91b0a) (ReplayFast.packedGroup 6 0x1c402b805100ea15744f1850709c2444247dd2c111b523ae47589a291f319cca1e48f78e821352479c73309a923be09981310e9523b639194c1266d23ae618915514421504618802500ea0f3447583c91422194450d8463224523ae02b805121fe3b4c22890f891cb06140c18e7a91c3158c80348db8ab6015c02888db111a44bc298899e91b7156c02b8051111a268a46cd2fd23665e0a46bc3310df5234e0d68cc0863b066c18e48a1833653da440c13b2a7250aa418c60920311bc612893a08c4f005c8c04491802e55b2189c2230df60c44a1885af0c4e0c4c34884908ddf088c18794e328bd1b2e1ff803d01a604c43da45bb806e030c3d545a58286105428485010eaa5624185848b079912ae06580d31ca1128e1428558892f1c9c34083db0bd212562e2883108ad116619e93b5068110d6391872918e10fb6340886f1066118c63143dd88461a0422b42578cbe08bc1588256873f40c4a4f90c88633066c18c4283825e034c48e41c385c230c426e8bbe822311ac64140a98e26177c2f0875f0e620b7203ec4ab0d96128a03dc017011648f4114876080f3005c0749533247a1d8203bc66d0c1e5762022c341111e0d0a021c01700a61bc2020c7090a6e4b64b5c403fa6de4ad4b2940358c0e1af200ec0172c8a0eba00bcce1002d006e7788019a1ea0a0483e4017802e01e44d9807700fa11e4054807b189626b400c801b137218942f48e5c803701e40548c4b003a006c022872f2ad25ad200ec043008a01ec03e84950cea18942dc4019802e26b403c89b300ee01f423c807b0c42269c2f08e5c802f01dc03e807908f2006401f804300f6005c48b8463003a0b5c5a288d6803b006403c8017122e118c34080351246199c211807700fa11e405481c30036010c03d8041022222f4419886f08ae1a941eb85df003a5b7410089110b82405a020c1c30082010c02290411e6e0c1486241118cce1c2c3bf877d08820a0a00ec019008601142ef85a12d4d005e05481c300f200d41cf8a5f0e160f742308a19086a0e2405a80170aa2153c4eb92ad13f9005e03b807d00f211e40548017003202e401f801d008a515c1f68111087a37ea21ac39f00f20f744be80b50152005c03b801901720e4401f80451d8a10f46fa43dd80f2070c03b807d08f2005c00c80b900820f7405a8e67060a3af21eec07900ee01f423c8017003202e402183dc873f01dc03e807908f2005c00c80b90086118c1cf83dd816a3ab21cfc0411e86070c18290d28507010401f80431c0a0c1471140a9838601e401a80a9003224ac53c8a65138e1a0c385865b0506288c23292bf117a21bc1ee86aa850702a401a8a79073e02a40e1807914ca271c21a88bd10de0a0c22c8a71006a02a453c80191256484458882b1148a125447b4459815200644958043008a177c2f78a450b7219d490882b111ed0a0e01a80a914f21c2c00c892b0d060a0c8ec4435815201e453281c3008200fc21a8035015229e421bc70b26910f76054801912560a0e15582b12b0223da12dc72f0f45070e0e1893d00f2252400c88f900ee005c03e80b908fa566c49841c384b602a44ac87df0385096e054873b12b1070e49a801911f202a44ac8077002e007403e80b91262312c1f59297128901e605480792e36070c01f8043113a00d4054804514f223dc1c083dd279a0e3432185bd148a071c817803f0086227405488f7038e0064495822f006a29e41c0876d00ee005c05c8ea90506096a1eec0a913250e7e29e85371446259c50641c381525c6c4c9803f008622740e1971b015223dc01a8a7907021bf4054803514f219a46058a0d18be271a0e1c0a900f35c6c4ac40358082010c01a86ef00ee00d4a6c801900f61c4c3c5867705ae070c47c88d9110210da01ac39f0082010c01a819b062e5c141ee93b70dda18ec3d184970f4100d60e1803519d601e4022807d128224f44a5850909ca16ea0e1c39f19d6006403b80170036010c022807b00fa11640e1903921965c6c1ca86272466430c86f82010b4241c405c890d05023b0a0e1c5a508b20e7c675801900ee00fc00b801b008601ec03e83051c561cecb8d83950c4e48cc3d1903f20c6080431d864b2036545c05c820b05ae3ac4812827b011e070ca5d45a588b20e7c6758041007e010c022807b00fa3cec78d8e0b1e62095439d971b072a189c3d18f4d0c76192c2d0951711c9125e1d18cd088ff1cec9174459873e1cbc38995690f1510de01f80430d4d0e7e054843712b20e7c5388ceb148a010c022847f14ca272c22c88f688ff00d4675807700f601f434f85ef0c4e11fc72e443781520e7c538803519d6291403b807b00fa5384313847f14ca17bc72e439f81520e7c8b58a0c873f02a401a8a2319d629144e382fd97be46dcb6f411182223b52086c535296102a6469810d015219dc3fc9517046a2612054cce111a602a41cf82fd086e01141e490ca886f2284086843711de0e7c0548ce10b4a220417f84969143234c1cf80a919c23cbc17e4437873e02a467085a51102234c17e81c7086d22064a482b111b116960548ce100ee006403d82d7007e010c2d288d90d4f40944838e308b4b01dc054801900f60b5c0208043204a3c84182908685fb01dc00c807b05ae33ac0218a2f11ca250415890251142421a086c8d30b4a043433b8d68821b)))) (q (q (ReplayFast.packedGroup 6 0x165403b91890e5e09642ef82f50c2a183c4d88915016a1f7c4d888cf006e0fc44ea83db10f227ec2a78e4928423b6a17ac9a5145a52b458f89cf10f227ba12cd5eb2e3628b203bc76d006e00ec01e8a4311aa298c307866d00ee20d447a89c5125219a4117842308561fcc411825905ea111a1b8c8cf060e000c1b889a50e52129caf689b0894f306490f444b807a00e426d84f3139e120c8de8847094d0dc646787292755017e2ef876a800b13cc399871524a1000e467844b13b61f7c53788d114ce169c38486850e521584001805900b6017c02e86670a824af42f588bd116a13bc414887d2286214442783710fde00142e493c903d5112e4688a670e1226dc2258a6f2536231c41f88048897112c2d3c83f25d9112e2418709007a00e44d58db9094e27fc29684db0a9e488a183c8cf11a2198c1838a670e0e169c4398843100a198c4688a670b4e21cc421882b10d621143838561006e00f42a0844b088a0dc431885c4860f0c1c46748758e66531a2e2c05900b6017c02e803d007217ac25484ef0d9e213c40e800508de17842e24805807a00e443a4307860e1c1c33185a710e620ac421886b108a00f401c880510eb15046dc4805900a0d8c2b0805900b6017c02e8037007a150422583710bd618c426d84ef0ece213c2ef80050b89201636785412d290c1e46883070e521cb453b87df13b90c1e46880370076264c9f88a0510d621d48a18845100a0c1c53b854f0f3b0e549cc430791a21a14183879d12410c1e1b188d104de0e4c18391e50b8e29742ef82c72bf22802183c1e70006016c02e803b00720d8ca2181eb283625443df82d90e1e201c1aa830693eb1d741d949ab8a6e26aa4c1c36d2d5523a61c48363075523468c188d111d227fc641898291d35d3c51a80370076264a467c8e914a2284c4fa88cf19060b72688c71927a5289ea52915c942723a45288037007646144c98a2693571214b4a48e99a2223a433488cf0e120b744d5877d0a5a14dc53c89f49357344447482dd0cd226ac4678037117a22d4414920b217a27d45a28a79297a284a688d5a505b9343e936937486e300dc01e965a80ef0b3c03b860f03b21b1450d8b1106e21d9a678c7090a6e1214b4a8841105200dc01e866727d9169e01d803d0e0e169a675c03700765862670d51d060a1fac3e8891a99b70c04a304017802e4fca668c017227932de00b8cb69883005c62048a7802e229a566c0171599296600b8a58999f005ca7945b5802e16d2363c0170d8d330600b97629917005c9d348b9802e22e2641c0172735318e00b968098bf005c91c4c49802e503a615c0172515303600b96149807005cb224bbb802e584a5a2c0172c012c4600b925485cb005c1724acf802e48f253cc0172639250e00b894294e3005ca754a69802e54ca532c01729cd298600b94da94bf005ca1d4a53802e4fa2526c0172511291600b92cc947f005c9414a37802e4a12517c0172521288e00b9242912f005c44b4a1b802e3aaa50cc0172271283600b923a86fb005c1be4a07802e477a4fec017231900ce00b80328117005c04549f784a2093471149eb9c7a093c81c49d7814610c21f9c48f09120fca34dc69b0d2e0802442d3bf1109272e00b84192459271e953818d030a3dba4c7c561131d17c616785f0821b1c34086490d809e24324dfc04f28d507a601d81e88ae719642b949b98c5a52124d9c709257126b63848c5e8b4b0f3c2d243dd88c60f723efc7390fbd175e32485d6934f1c349d148798d0e21e24c9c6631915262e37f9214930b198cb2f491b8246246a4bec0f12a4125ce06d943692db0a4c6674967840a563a3d3c73b0f4d258e33f8bba891b0bac246435b83360d6a4acc19b26c125560cd95b492a7066ca3e431f83360c7a18dc19b06351c7e0cd871e9297066ca1846df8dbe1b8437186dd061525260a081430ecd25160bf96a4854b0e5c15249418e4a533249ec7712cad24d639f96028d431dc435049318e465822497c3c9192924ae29e934292471974b48491d802e1074114924c923703bc087491783365512488c0952cb1243606994ca9213190c3c54901a02643cc0c28eee82070d1c19f81032c45145e00b81570a2e53ca47dcf9d1dda060480848f982fa39e2475c73d2d511d2e3a589c9144a23ac4808a7a91d74c043a58a25139211840128075148e0f4446dc53b079243fa3a5c8eb11b61d2a15bc20725ce0ada46dc4610a76014447d474b8e9623ac46d89a91212232c3d788f9138614ec010801f00460094486846b1b662fc2486c05100a63e5477081810ae1241e70c9005087a3fea47ccc2b12111d2e475874b11f2241c499870b12124f7c462490980ae4f1c8a889af226a240a483c8eb0e962406028853f120123e63a588eb0a7e23e4028895f1203118447dcee100ae448c228911691f323ac3a5859711b60144029853f1a0215747758f9b031a0e34877474b91d61d2c47c859711b6270c02a80531a020b7c1ac890106861cd453648f380ae014c479474b8e964c0453688eb11f6008c039890714c2183c03b86c5059e0772483c05100a611947cb8ee3016a0634493839321d123ce24488f28e971d2c47dd30113851d2e4758975118e217446488330e46236c02b805311f62554480848911ee1c1402a805309b61d2c1a49377067a0e4c49349018e86) (ReplayFast.packedGroup 6 0x46144028bc507924fc42358873104220ac4218895088611142508631176a1ccc8b4920d2195092e05487130ff2092c6828aba84971fe48c2827329b202a456086210e261e2c32b91410a5a11ac12586651539092e6128a5d1192136c43797350bbe17843af8731157d02a64848713230a4504a6c80a904962f9c5f09189160215245e9846b18462ea2125ca511546096a054ca51084a1dc412d82e30e261e2c32b91410a5a4614a6c87f914c6164c38781c7100a19fc24283c927e226c44c9886b09b6220c1b780a9049640dca4e839e94c71884389918510f234145e94a518ff2461413987130e6a214212dc90905c62d6c48482e30c421c4c8a0918529b21fe412d8b8f0a922e1443c8a510e5e214212dc25b05c61c4c6828b5c84b7188443c82e30e261e2c31d918510f6096c5c9436f83ca527c1b7876694bb45d4612425b872a096a513cbdf0792289a528cca3192e4862504c0db075d2756a2a912485c74ecc38982e30ed512e6504835685c746143fc871322820db4171831b02d2275401883b30442466c4a9916b0f1618f431d94d90ee64eec3a8841d092612e49c942e38dda0b8c43192a29487118c5574a3d84aa28d62d08272945b020c04482d6943304449ed8bd691d73edc7e486a31fa123a61ed8b34900b2f845e58aa515462d8a310c713228215241c4878b0c764614a6c88e927761cd41b1876b075a4bbc40282290c42067c475850093df3d740c08e8c93b70224042850080fb0f24439884300f9273e1c58a7e91cf0e2c5754511884a14c4288486787120eba139caa1071a09ca28ad21326050dfe817909b06063ca2139c9ef15b6239c1398ad910ce2a84173837f157a069c9029339029a2a149e08ad70e46276c9e48ab7118a121c8f7851486ff15140ab8a1906fd219e550827315b227bc56d8ac90a7e302c9028abd029a219c4e7427384e628b42a4878d154128b656b89ef15b62b24170853b22ca2ac2139c9ef15b653648c18ad5159219fc32e846b22d62af48f388770d9a1ca442c885b09de2b4c43785eb045a48a435582731509284e17181de835306ac0d48a13114e13ec2c486c6942706ac0d48a65114e11c4a744a0588e611c431387670d760ec24ffc36d2d7d27ee2318c2293df1cec1ca87a30c964f3455049e58426498a45bc42d15991e1e2b888b70f0d27760af8fe28a2b14542138ab093b71c8cb4c932d1579273e9e39151150a1eb456949c58bc24dca13ac63b04e9199633289a5871a48141ac89c52b5519964d283770cca46145c94665934a0ddc9e6864318162e0cad28a970cca167c3d98af7240a05348df9669079226144e78859173a20a4b7f8c0527d927560ef83692ea5273e34186630b26302c1bb89a51706592449e8ba1045e1fe454b49c582c625624bcc70312f126f68b992b2936f08d48b749ab9e5a0c0c81a49a5a30a2692356c65d08d61ab24d2c9091349201640283aa934b5694605837712c226944d58c6d038e0ddc6058c6d0a9231949f8887310562f7c60a49b187924b0c9f849ab934a25841bb9205029a15244d581c7130926ae3d98b4318620534b34885910664ddc61349a592c20ddc57389a50a922b424d2c37715b6302c5418ac693371dc4b1c49718c864f324b0c38d0f1924263898909279921a699d886928f5257629d8baa8f5b1a6411c839903fe0dec3d6809b0551254604393629253065c2b849218cba11acba14915ad52293a1ddc41707760f4247fc0f1206523d6077952091bf151c9aa462f8c6218bc5c548d582ae333a468d3250bd521e6b7e85ea90a330bc99592f2909f085c535484b8cea5762423c2df0631211610a8cbe906b050cab745eb919617ac90446018e62180438a87608d0b177c41a45eb8a62211c34588cb184a211434285610f2617ac285855b21de0e645d648479196309442286850d164e32422c8cb117e14cc9ee479d881a5702342c8cb240e1a1442288cb0f2e30b482d879c8d0b211446593690d0a48243458c368d0b232c9b488bf0a661a12422c5eb161d20d65b18aa526e62f82402c71325461d8c48e83ac8d0b481c3cc92090d9218a43be8c368bd7142c2b088cb26d222fc40292072412152c61285eb0d092016964862928dd1fce5f18b6526e62a9a3ced6ad24111a165d694d9175d17ae3468b3f0f662c54a6c8b168b9304d4aa045c584325a8a04cc099016107de0fb86092145169e158964689df1dc4bb644a78346067c453444b8cb64ff4bc144478c1e1af2215c73309e649da1b8d063209a170480d430781c611e203bce0f1caa12bc725405f88e64c3a002c54909d1000e46788d1060e000c03b8a3d0e2a001453b872f137a494434384db09e6277424183db00be212a002c003119e23441838077147a00144ee837109b6120caf585df137a1a14a4a43f181c20b5a1b8c8d100ee000c1838a3d0e2a5dfa03bc003060e0dc403b83f12bd6290a1f8c8cf2bd61f7c4d289cf0e121cb41ed844b05eb0d8c3b3407780ee233c2ef82f514861f7c4e789a510f227bc2a79399072225c217ac5df119e19f438a83f1138a0d8c39a876309b613cc17a89e487e3196c467867d23121f7c3ce854f07e223fc4cd8709135621043fb8ceb11be56944ae43f18e5e1c5492885df09b61d742bf83f107220eb21f8c96105eb0f6c241884a84b303ecb1e4077919e)) (q (ReplayFast.packedGroup 6 0x462405e8efb872a2b4a70bc69f22f631bc4ed935f0e5e3b4c77d8e171e013b167818ec51ced3c0e0c581871f013c060888ef29df7462452889db1da610748bd869f18de02f477d4eff86c60e547354ed38e5e550c016810106c60e547694efb91d63bcc71286a31f42061c7784e6d81c20e84717807b1cda1d84039805727253bde1d783ad01c22b3a779cee31f92061c7cb4ed5852e485a03dc0e100f539ae9df8e6a9da7221419f450780ea01c42834ec79daa3c8275ecebd1da63b1c351928e9db715fca254951883215f44a885069dab3d343518f429d3305f47674e73a246425435191309cc73a64731817d02f639ca769cebd11d605f47714ec7a52623aa6facdf51d8e3a3c0c08f5e9d8f05f40bd8e7c9ca7036c03d49099ece3a6c0c38fa891f3394c48488f91f593b160c48ec68c1b18340454ebda3163f8a75bcfcd02f63e6a757cf6b031a3a7a756c03924c52af604a80b08a4332dc2908abc942703ec18681df0df600c424943178636284c18b4e678dee1bd47334eab85ca0c6a754c07500e2140255ec1550a3e2af437d4a35809628d274ac0891d293a5e041807f0a093a5604285049ca724247ad469b83661a6a3e4c7c91ca64074108907e9d2304c48d44e8b8c7a193c1354e858c7a193c1344e838c824dc273fc63b2ac139ee73d96dc9c1b55747064e7b897a515a73acd6d1a2e34f447f8d9c9c5338a477f8f0105fe3c0a738c381153137fe32d94c90e16177251ac04f1469362e34f846b16d51f2672987c899431a7c2cc861d1941360e01c803b006e37fa6b0c02b2cc5332664a82631992360c6c58a3d1ac12b5620792b095a72b545694e6dacb22e0c9ad4e6b8e761162733c109140d399620c944e9c87012c7214e639d0a06047aa4e6181a6101c93148a981a222a2569ce9715a639fc0c68f4e9cbf01cc6314d859b0a22a272ec17b03063f026c2c0d51b09394e10a820d04260cec8154e4b8092023c01b87b9016e1f0c15880aa8f930cec3e44e49814200ca19dc20306762cfa3e4c20f042e408a05bc5bb0f9202da721c04d009239ba717c0550436022a714cf6306020c0c7ea4e239c463eda2e6c5cd0851389e56e86ed2715389675c8fb7030e3dda711cfe302f63dda702c9c71d9e3fdc0c08f88846f190c11b8231273936267028d889c43033c0618ee2986f085c61b4e1f9eb2060c7df4e1da0123b8c0c290e89c3300a401681589c2f461c90b4ccf81a6333a706d55b02b1382672893831dc5381e21e80ab011e3b5a310c0510c413816702817d02f6397a702cef5030e398a56acad315aa06140c18e6a9c03380489383fd221d380620383f9223537ee1108227062d37deaad80b09be337dc6fd80cf019237c26fdce1701863a6a6fbc0cb01a603146fb401387fa004a6facfb11d46061c7b74dd79dc606047cb4dbd86522402667c0c51dc532fe6678f0a91533a544548eb6834b104c65f41a1834206940454db98ace42426b4ceb91fc606047bb4cbf81c632fa611cfc91ad2402233cc3b3028e308a2d4c5a90cf1342e0958d0a9b13398477d81811de536160638e9a9b0319e404c4d6982f63e5a6abc1811ead28d60248e74849f093c51a4d35804e02c2689cfa103023bc2685c12f02463da2675c12502663bda667cef9030239a265fd55b2b91325e02794b8986f1024a8a46cb8f9a1b2a616c6750e2a32ba615c4af13a530a60a3956e9847068c0454c0586be022a5d5c7750eee156246bd4f70336235a5c7c19b061a1bea5c5c5c1119d2e0e12f9658967f2cfc5c18215040e41aa5c1cb3f20ca082c83f4b3f8412085c1099066963f41b4103908095db0c04182902695b71954290966095b304c47c74ad7827a2962401c2172d650e0eb4b87d310060e0a4dbc2e71855263e242898e85f356941c682f891a3121446845cd88d6117217cc6730e320bb4b20802f260e58cc99f82f887731cf426a42f985da0ee438c87830ce602a42cb8d0b18521cfc8dd91f9010a0d7c17c43b9871e0bb48f5823926021c643c1877902ca0ee415f89b687731c6433980a90b2e4c1cb1996410772195434c85cd23760204161963695ab3d4c7d281811d052b4e569818b02fe06247364ad39d2e05f40bd8e7091af12ec46b4a43959a290c0bd8e7a959b3ebc5218ea095932b245668e590876391a566c43d087e4422564d1031ca211048914abd87860b9255dce6908a23cf24f5c20f04264092353c6a7253227aa55bce691dfa061c77c462f8c5e2bb2558c6ed0dca4cd2557c36d07592a860708bec940b281423884731436189c16983b0950b1974437882908864b4c3524a7f8336166439f949094ef1c2c91b4a6f846207362cb86750ca9018e48d87d10f8a1fac0e781cd00c600320dac1b503b929ae01380b894cf00e4a864a658b62570ca1c40138f7e20640094a6381c6104c23b46bb81d21aeca974a5d83660a5420b85b12336555cb5b4a51828e1402521c17d1f1526c604291c8932713748ba97829213045c7d6817b03023a2a441cff90882385a402c46115651d7e2b48fc88c6311ac521462181b6022a250cfe9216a15a4859439f8b62527a1b7c05300aa0cf2171c85f0add096e2ef948e815345ac054424ba1965b9486940a9a30a02a41258909178d092e8c1824b0152096c17194d90ff21c3c0e389090e261e2c32b91410a5a) (q (ReplayFast.packedGroup 6 0x1c042f7867f16622f24464834910de522c1d44eaf815230c273cce791d5e5b9a318c63115953f763b387630e2a52727ebc38b1ef10f0633a83c09f0b177c1a48f849fab1cd4acc4fd396ba2f6c1c08a9e87ab0f541e980892a753db612f8d809dcb085ca224db19b623b927abd12b1f3a12bc88b4ee1a84227ba379cfaf03123db2373c6e70de60d0274fc6b9059e3d5a6d8cee10ad23a7a44ed5f51b6108ce1678671113a09a4a28823303c1175e39885d69f9b2fcc552838116c5116639a84589e573cac5fa4fad83365242434c67d10d130de09a8c369f53038c55e4fa589ca13745904f95945a514a7c7c72309ca5cba7c5c319290e1be445b852881d702bc0754c0586c2301217dc2fb292d3e163828f66939f15747aa48e79ed6239c1c089ce9f030fe4aa04f798dfe4ea27b5c38b16113d9e39194730e913d7e380874891c323847af4f638a7613948b24791abea51d21aec2df06ba4ecc39a8790907b20f42b54c1b822a28fa4cbc99718353d567aa912e9ebf403c890856922513d6e2ae85249eb308543dd4997932e40342b1900891c33d64470900a9eb315942b3911c9eaf038c04c4855884e2154b754f55a02615948964f53a9aa2eca7a7cea1031a3db279fc56721dd335664a84410876335279cc6450c7a51fc35e462f8a5e12143174f379f223e842e08f749e5f446489985c120f5392670c8d6101fe3922765c41d08321b0273cce79030606047654e799f0a061473c4dc5883a10643624403992a100c1fb8dc49e5b154caf84b89890a2e2242fc7fd10bd0b6e54e8bc705b62d6a795c38b16093ca69208d589e4b4c6c515428fa4f20a3a729c0511ca50a6614c92169e3f05fc8794f19a25e44942b390129a771ce43d24c1f88d6307a566d26b04ee09ec75a4a4394862b340c4818b1cf92b36747818d1ebd290e7678f89030e3f0a40cc81907c127be52189ef159933de69d817d19ed31269908c489e2f0ac45554efba8123bec6f34f15a59e3c4ebc390129e2343c47ce818d1dd93c36013963c9e13318c1a04efb996e4962081c6f90205393e16f8e4e91a314bc4684a43829a290a2d3c65f0b4d16ee02485ba8b9f08a42e74cbd86be32f2675c12b19d529961128a6490eb13cc43a41d98c2e076234dc2190d35230633188c09db71a0c9bf42b7809a0ada03cc41900f112563438494908b0354422481f8e0a207a4b4c67d12d1322e39e8c8a983f118c60f4eb785ba17845f24ea99fbe3dd40c08eb49aaf355c8744e77a4b2379a72fc6dd2de91f266ae8d2f030233f219dc33b0f912cde8868e7721152c96592852f0a7a2cb2592cb250a6e2cda72bd1252892425a441c8832242395c21e91069c9f397c98f48d39f5e3f9c7848fd711a63f72722d1cf120f4754368430d861a241a719ce33087e110485448839106391421d8e4e910710fc2209100854318ec32182a0861b0c344414e15826204947bc4db19dd6403c0c08f9a9b0308843cf4bc59e563c9417f8f1483b307644254aaf807249a2509cbc50a722f6a4b7d4710d55254632c865f04e51e7e18b81e48eaf3adc80745bda0263f3c0bd8f9e8b5305846fa43cf86da0eca1e0c1d50b790e6e06480d51d7101ee03d978886e71e9430f86ed27a90a9e1078209203501062128040820f04ac0988f2680f71d5c03d81610eae01ec0a181070d3e2544282841502c62b22083c75700f6058403d875701f2050c08a819b0e5e058c3ba8aaf0f3e041c1e78db1054e25bc7548520854f041c03d8757079e058c2ab857d1591041e3ab807b01f2050c08a836d00f61d5c3ba872f155e36042be854f054e1e7c07c8143022a066c76d81630d3e1d8408383190df20dcc2d48ac8861b10fc21d8e14820f066c07c830d044a1bec50983c1020e16ac93a42a780f61a7c1538e8b1d0a365464742a78eae2abc03d80f9028604541b687750e5e36042a7879f01f2050c08a819b0ec20e6cb3081070cea1bec15388469b0303e46c091dd020e0c2a557c07b0eae03e40a1811502b62aba76dc16322a91d3e3a78fec86e71bec1b99660854f0c34112943480f70a9ca10839500f615fc76d875680f701ec27f4edbaaa23812689cd1320290a9e77d83951db601ec15387572aa24b3c7024edb8d3e01ec4a887571db6057c781c41515913af67bb8183211101ee3ab8ebd0a9e15fc2be85771e063c343ba872f09f613f404a815900f600841d98a2f180501ee010875d0eb601ea786cebd1e0650843ab857f2aa20e447024f039df63af2780c57702f13bee2bb857f02f13bde14e92e29da703140658dfc820f147cb16407b820e01ec65a4dd79bae402275ec3950eae48ccaa889db1dfd3a1eafa8ad29cef1a8c8814e6d824604b47bd4d8189fe050cb1e8501033610743b04d1d9b024262671cce31a39385e09281311ef536167d08f770d463e5a6c0d0690b8242326abc6a321e922a64548d848eaf1d5c27f857f0aee05cc0ba95f528423bea558c25f2d39297eb9e94811a6a04523abc7750d3e1cbc8c480a91c2e15fc2be857709f613f40b981752a161d5c75e8ab101c201cc11382c91dee01ec647879f0e2a36023abc72f0eba1d5c1d983ad00f603843cf801f14be39b2558d1892a161a7c75e80e105ae288c12f925f15620db418c4909921239dc0be8d569cef3a1c0bd8e769c2f385c4ed8ed322f6) (ReplayFast.packedGroup 6 0x1ba437083630ec235f420e8c8f1b3e0b442cd8efa85a31bdc18d831902860b422cdcd65283a367c37486e106c61d846e8863d0f1635f42cc859d0b36373427c81430a965e544a18cd89b9b359437486e106c61d846be841d141a323a6cfcd650dd21b841b187611afa107464784fd1419364664a83c50b2e16649888f249b1b36540b68aa19d1628f2021c0430742381251ecc950b2e36ac6f78cdd147a35ba154c6450c9e50541548aa09b0f36ac68c83051add27de37b859706323324a7b824f13ee1a8c7944d659aca45e2662c24d04a233126b2c9f51af934fe6ca82669a4b325401e8a290256498a683c12b0262341a66cc0490d9732546ad8dd31ade346469f8d9f041e1b2caa442678c9e18f41338c95078a165c6c64b9b9b9a10f466c404980924ef45cd4d239b2205eca7b8d230ad234926a1cd431b0e4b141394ccd9d1632542cb902e849f32542cb8ccd1aca093c6d3503380ea01bc23b4dbf9452351c0668cc2844732541e2863d0b3a088c9ce4da39452354406a8d46991b32542cb83c913a104260848c8d19c5366e6df8c949afb1ba437092509aa732541e28da29a8b325401e92631aa210f46614d1f9a8608146a24ced9ade08146be41299b3604a23e5cd1f0f96354a024c04f009233b26e5cc9507fe10046e55031aa365492817cd431a96330c51e8d589a3f04d40998d488253354c0948d1e9b27467c423833d0e7e364a4e9c5c113a540ae90b8ad2a04f1024aed4a11885228442f18a149b1b4c446c68272a043191431e90210d7d408e03a807314a9408697486c2a03f1d047d684c5233d4076a128f229f9743a42b490ec84e31ac41384e8d824e04c47b74b1f8eee46423abce8d163d19563ab818502fe3a3a04fc09f0ca9087610e83409f570cf49b282008ebf1d7c7e540a18d621adc0504333a1b6435c2b190d2836f1b9419981b6910b0d7c39d88849e471b14a2e86c29b7f0fdc2008dbe910b22141a346938d26156a78bc74106853c3e08f802d020252fa77ac20b192d362e01c803d1e751f5e3eb8d0301d9134e2698d8b1cbd3b2676983111c353a7e78b8b0a85131a341444acd959a422483482811d71342e74f8e5499d71cccad984d48bcf190c2f34b6d99d62db2269c6dd0dc6134a5b6cd0b1d9204a477a4b6b81de1f52306c4f909ee022a305c60b0c192bb65768f0f05fe3c8a34ec5cb0d390ade5b68b6a818f031c15b4d8ba6f229625b6c5611b162db26bacfab253d1cb63968d7485c71ff4171501988ca5c3a80bc5e91241403e20e8d56888f19b42235007941a0eaa3b2c7150c2a30b420a8764a00b1c8c8f346d5845e109c3b890050d9e1b548a696eaa00b109c3b892952df62164366920e9ff719a49074ff9ab8e1d9a7e0c6992d5d3efe37f8ba10e1632ea7ddc68d1f353eae42d88cb12e9313626f8c4c9f371cac96d4f8b8dfe1d1a7c3c7230e562efa08bd135022e4f92418c08b141a20c27c1c4230cba47a24ebc3bd13ad0c7634d831c9efb25a416e4f698dda1d8a25ac42723825dc208bc1170969087610e834699a717bc9b9442d885e10b4669803287db19741f6449587b612527aed2670efe19a413947318e621c54a4c47818dfe53443c04ad582862b527a3c62707650b0634a82c12c4d3c7e2289552935726ac84f40b7809202da784c6410c921af2783c19b06361bb43b04d578dc61bac3b046f39aae4222293c6f30a4e3fca770c08f04f22752768c36f1e113b3639d839507560cfc10d88849d9333ac6858f069d5700e49ae897c9d1b082410990688f3f3a3485943119da6030c75141e58f3e0c440f24e03807200dc7014d6184460772673cd310316339a1e0c3c11f563fbc0c48f6892b325646b08eaa8ebf1d7c7d84e9f9c3615a47284a6f94de08c49104e8d9ca242447a190d3161a3f224eac21329751fc64ea90128f8f08943cf42b9819a1bc412887c70fe20ae272ec0cd04262eda309c6130c22022a143c2871cba3fba744cf1f202539761438fab03163a7270fd27f0d721accadd4bb784a21f043784b0d92fa4fbc37846f38a4e1bca50cc7350ec61b941a14a1385be0c6a4e7d583005655e213bc277040e4a323acc75902fe2c323accfc1030a3a32293c5270eb1227616395ce8eb339747ae47538eb21d4c37d410f825e043a425cb8304be00a4af247579f623a8c0c58ff68baf1acc74f452782fe05ec7c343c19f06387a143c2871f7e05f4764428782fe061474441d3939e3abc2ae912f03a629e492c41d59d9a3e1c0c08ff283a715740e98feb03aa3eec425817283a707540b9855d0eae15740ea817503a6273c7e98c3106da0f0450985270a4a3e2c217828728ee02c48cd85d71da1212eafa817b1ef9074e2ae81d503a605cc92c8757abea1d5a0e9c17502e62eec0e994f71dc10f061b68e270ece0ecc0ebc1130c3228320eac1d50aba273c92c9129176e075cb948f4701fe12747cd9107095e55c488a41d781f25e3c44e41d583aa273c2ae8c3106da3fe4b07815517760b94755831902c2075cb0783d308ea220a0eac9cf1ff207542ae8fd308ea286486841d5939e1574618960f17763fec38a81d507825b044254ffbac1e0f4c7fd96e3220d3fee2a08bda9ff3273c7fc93e718613fe64e7855d1ff23f4c61895ed21aa583c86c83d30932431a7fccc311fcf0b3c1b183b29793)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37441118dd10b3a16641d6888f0b3647846818fff29a6100c02480790c8a0594084831f284203b48e59659004e550c3e59505172e071499740178112093c6e88d8d0dd2022432283a10f46093c0f180170252468c0b741298c8a37442cb859d1fc2059415e91cb282a04a2127c08900f2191437b863d049e05a41d391e10636340c1d282670d7a03b46f742678dee01e437485970b321874630833e849f18f4370878b0112005c133824f02da058c168941d1ad6254c16682bf017a28da168c01701123344133824f02c605b416880790dee0c6419d84ff1a12050c2608083022a009c05d8ce286773a2c66686f70632354c6918fd2849f0b448f08fff049d042637a86f702110c7e6d38d591b3a35b468b8d3d1452341c1078eaa85a301e497d94fb00f230c2133ccd10112005c1338d8d0c8a18f435e82bd06b2507215ecdef00f232541e286f70b2e1664988831f1b0e2e42133c079192a0f148b686e90c8a165c2cc92fb0c3a4b5ca7d8411009258a41d08c611ad60cec0b68d53143e3f4a127c0790c8a18f43cf42239ac628f20f1c0e908322b3a044c1e302d2078c00b8079192a0f14327863d0b3a05b413482231a12022420e939d04cd088e1d9801703c605b40b183ef05a2534c6cd8dbf0c9e18f41348c95007a165c6ca8d2104463324a53824f198a124434f82bd24921ffc099924f1a6e1bc466b4491802e11d2168c2d10c7a193c13485971b2a33246a98cc50c7a191436094fb196a2b2a1f7c0790b2e166430e893704cb4ba48da42238c9e18f41328c95078a165c6a141e3927e01e4322863d0446078c765957c83c7193c31e816b04d201e42cb85990c3a099c37b85970b3a1b2c0f142a9967205ba111c3b3055224fc00b807907de088c74280ad02ca4d0473343ef8c7a193c1328a3d0c7a191435f83af07de399465a43ef872a01e422e86f7063e165c2cc8c891b0e5d446f742a9927e005c03c841d26f229520e2ca2919c6325401e83c50b2e166419a8e752a824e1c6cb8b8c825332541e28d0d19ce05fc0c28ce4802f005c0e282a91ba2160c2c385610b3216740b681290f960eb4447859b1ab6534c6cd80490c9904a66e88128867740c426c42a9802e161c03c81c50552161c03c85970b3218740b68d3f076507160e28016855340841d941c58b0624fa00bc017192a374c21e8cdc802f05b400b863d0c8a01e437b85970b3a07147f092fb063e1af43eb80170c8a18f40e285970b3a3f8437b831f00f24bec35e8dab01c232541e2916d0b0a158411383a102922964024816506764e44a0a8ce306560aa219dcd6f0c8a18f435e80790d6a34641828d2501da35620e2c0170c7a19142bb85850ac2516c1d783b302ca0714a0a832913dd07161d980790b32165c30e8c95078a357c31e864f015a0994733951907de07146908d151a4a356a00bc1a7092224fc0b1833b002e2374094cd951541005e6e5856100f219142cb85990c3a4b5cb148c61082235ac02481290f96005c49980611a3e3512094c07925ae104402485990b2e191430e96291ad631846e58561295601840948c95078a35146b38205198e10f46bb48dd802e43da19dc93f19a2058c248856100f2165c49b8a070676330c6a58d311942351c72e8d4886771f2c327863d04d2368c6e5819d0fc6493c6a9833b2e422cfc6a2804d198e35c43788d3286771f2c31e86450d82193c1348da31b9632541e285970b3a1b84a7b81e30676251c6a289f711b9281e49b85971b2a3324a53863d0c8a1b046d18561075e32d419489479b96165c0948d45125e28c249fcc95078a4a7249bc0790c8a165c31e85990d861872499cc95078a28a46b38ad919951e7e35e87d6892305b40b284908d97088c18d44918ac2165c2cc859d09223f843cf941512660eb44478ce90d9524ce2b094150b2e16747f08ce32062372c1958ce909b3325401e8d5b19da13623cfc5970b3a3f840708dcb00f219142cc80ad2c520afc503861d0d6a47c48188a6b19d2356c326cc95007a1366514926289230b441d78491282a0ca46714491815a0ca473340178c9a193c00b80a501b632b405e42d180f219142cb863d0b321b0c30e8cb52a0a117203cc079092201bc6be82d10b125d6a248c4d90c7a5de43cf849119aa13645cd8c948923136403c805100a60b440ae913f24b212423cfc4d9192a35f4168857f1bc610ec6e744d99afa193c37b82d102be47cc26c8078892334e4693818719e511f621d8dd2828b34a46464079926605141688491028e1e7c07384190b1218f4bbc86e90dc201e43b0935308f924ce168879f0dd21b84248814700f205141688491028e1e7c2c380e70dd218f4370878b0ec24d4c6374491a3860516168879f01ce051420c8626828b0b440a2879f01ce124493d479f92661e7c65b863d2ef239da3cfc2d11afa1ba4370879f123a1d841d382d08f3f0b440b589370c8a18f436181690b3a05ac32782690b2e1bdc18d81e31a06057c2c282b70f3d24de327863d04d21d741118a3c893312646ef4933834e0b422cdc59b042e082c6b9459b9b3a08246bd42d19aca165c2ce83630dee0b4418c8fe10c9e323c75f8d6a85a30b446be80212c7a3594a0e836305a2340c499859b127e359437486e106c61d846e884611ba5166e1688d7d126616644a3805709e647b449b42d19aca) (ReplayFast.packedGroup 6 0xb42483cf2b177a2f2c7dd8b0491ff291463b48dd945e0eca124ca450491209e23d860505ea11ec30288270b0611cc23886270ecd209e27d84fd0d8d1266372833e88f711ec27e84fb0b0628344fa86c688f75c6c0eb836305ea46d498241d78af2089c2a285490a5a209c0eb82db09320d6490d85210712199c23d88808dab1a2c36a44998a92089c2bc88270a5a15140eb82db09321ef40ca83890cce11ee23d848526961c247a9447b88f62fe224cc545093122063338762893314b43338ea70ec50b6e9e6838d0c9626dc2f391f50e3e0b5430941d783ae12649e78fe705b606fc9e0838908f70b74212879708f6451a3dec485037e4d2c5b287bd154d06fe99981be8ec72f3457e8fd717a1184e33686130d79075e44081d714e117663338da5135a2eca24cc42b0abd075e1b68e27079e075c530447d83da11cc23885d91e8d089e113847d0ec615142a48c791826118c21187df189612646228c73092e31f23b1c47d044e1d8c2a288d7a6d62f2a3b1d36b0a8a14b46258499174a118c7be8bcc88fb089c444847d0a924dac5f9447da77e4dac2a484990fbe312c43b885910fa11f44fd8bb089330e549e042278a921514113849918f21d8c63e8bcf0a92151464087030cba235c46488c710de21749e695a5071a1ecc8df9205045a2b141d783ad2c962cb4ae782b118e60e2c702832d1db5235e640872311874cdc60947638a9215141138499279e2f3a24cc2270a8a12645e582270a8a12643b193cf08ba555439188b522864f243d98b2889331d8c11385450a5a12644618709269222d48a18b311799230e32d8709269222f4437836305ea177cb3786d089331d8c1138545279e1c242969349117a21bc32d867f0932163c22f86ab05560e341d747638a8a089c5e882270a8a555445e886f18f61eccad28b2f158e18ac60a42278a92089c461888917e621dc42d88cb16622fdc39a836305ea1d8c2ef8715185e2f92461c2270a9222245fd48c18e6a0d8c3b387630bbe1c543ff488186da389c1e78767022629a23ffcc2f1951089e2a487b3279a56949cf838d240a08b49e083af075a053411382d701d24c143ff852d2496216c46588bf2aaa0a2c33f865d166224f45a886cd190d1ffe14588890ffe27ec61d48278a8a157a40ccff907651ffe5aa8af7151a1ef61c081be8d771ef43a6437387220dca2ecc6bb0bb11f5e9788f128f9757d44f74017802e2c7a3d5c017203d1abe00b86ae84e3005c13840a1802e028204fc017013d079600b81e48ea7005c3a947a3802e55923cfc0171c3d1d6600b8b8e8baf005c2eb4751802e3eb23a4c0171c911c6e00b95668df7005c46b46f7802e2b6a37ac01714b9026600b809884b3005c12c46f1802e2202374c0172d6d0c4e00b83128dc3005c68046cb802e56ea360c0170e351afe00b91368617005c18546b5802e564a32ac01728c9193e00b94f88c9b005c4134645802e1d4207dc01701f518f600b86fa86d70da41b58b10878323bc9314287850e221c1e0447d96a22d345a4976708f91266296828b269222d48a18b31278e454424c8b2a8bb30e843b345a18d924d222cec6430c961af22cdc0172616559a2ccc8c32711165e33686c08b0f0e2c5834521858e31da283d2dd193913666c4849d1cc512c633f8a751fc911f6392847c89331eb46384491920e4542147d217002e036c147447d8cfa3072201d44105b90fbe3849348878b118c5d943538e461d2219dc723187d0c7e18f87591f5e062c750431f8eb23fca188c35914250b4610991d8857b1b947b4426787121952132c5610961093e272895c84471be462441ed835228120e2c0a706210186093806082071bac08141458a72474490f86c9084a1b3cb36850c82531ddc29041098e1a2302044c54914bd01e69198e6a80c308241a94045841e23fa00bc079002e01d403880450a1204a200bc0172812022400b8cb7008a4962024c0cd176d01160d3801700f232541e285970b321674024804500e6015402b902300c235549978d59142a28ac6a681df2a4614fc52b40ed8b4228aa030c04501da018403c85990092165c29d8a1080c301140248079038a0184256850681db01e4022902300a60144695818119f1018603c902300ae100c029806100aa011c00b8c95007a349c6bc8dc11bca049410583b50b8220643d54049808a0124084857d028a32542208cdd0092011403c90230c7a1914037805700ea11e407686be838b504403c902300ae015402980170b3237946bc8dc1172a274a024c045192a014c0288089087633bc6a8404580920714094808903da18f432286bf03c6106450686e90dee16642ce813d008907b620c8c9508820c1c66e404980920716044847d1929051600b8de28253325424c80899bce005e03c80170112176400b8109a82201e4811805700aa014c2cc8ddf1a5a4c6c6158dc681db01542cb859d1fc23642044c01700ae014c03c86e90dea02246008c110289022603c80172046015c02980750b2e15dc2bc8f392822022464681ed283e24bc51d4089a82201e4811805700a6165c2cc89d91466292c99d81ec802f005c6f5404980f2165c2cc82650c39005e044824f002e05a40b583a723c23a2c6e88a3c802f02241278017009205b40b18dd1154250746b58953057e4adc51b4049802e02248f08fff049e)) (q (ReplayFast.packedGroup 6 0x1fc7bb81971c4635a484b81631e4203bc84383452baa42443cb90932eea0a0c1788305204a230ea1c80312ba51e5e0a485770eba579a3a9c20b064e41a2327c07f032e50846b44345832e01fc71186af0c9e42040cb807f1c4635a43578f77212e575484883250136141c028804b09d250846dc8e31212a058c28c8f2112b2421c47a87d1068a1eec8128757042e06cc84c95d3087a422a357c039006e3c840b08e308c9f01fc7bb9097032e35a4711809b0a0e13a4aea9091064a012c75e92631dee1d5a192c40507f20ffc849908d21160c4e25e931880ff425c3579093032e230c7db807f0ad24244aea8eb9030a23fc844407f8d5e424c03f84c50996132484689f31e4200e419283fb009e13a41899262864b032c0628e3128423ae2189c07f098a230c7db87971b1e0c4c8408757042e27ac84c89170236193a189c07f099613142648d8f06520cac192908920d20614102820b1d72409484c87530626020c96749f39b1e27ca461c6af00fe132484684cb098a363c0bf9089065223e44618f2113e71d44a7b48c382fa3ae4849810b09364254461856913e5230e849849b212a042c27488c313e75dd4460909091f30cd43ab48c381a600e48fb48c18af2104cae0407f8f2e065cafa811f010e01fc84888c12baa508492d95c091831abc849807f21221ffcafa8797023e04ec8408f21007213a418a8eb9018a061484483350eae550418090868fff10041fd908b211a0edca00407f8f2e047c03f87ff211205fc0c28fb7259e3ae23ffc6af212610142b48797023e04ecafa84e9066a41a43ab804d01a63ab4790479781fe3edc0be8eb9032e03dc01386af017602fc06e848d277e15742af86df8a8a1642357d0972aa2550c2608fb7004e05f475c9421017602fc71880dd277e42442ae85770c3710fc84a4507818202ea274cd8f026604c4092812b212642047bb8f2101ee57d419683250dbe12ec31e44d5845627f2240ce211c123884703447b8ece474c21442ef85de053c43f4431845e0ac476d442b90ee215c41f9219060a269a0d0c4f303420bd21bac627023633aa0d0c00506ea186430d84f3034210ac23e85908857186c1ba86190342120421886050bbe10aca5684f308f623049e78a011ed621dc42c88710a0e216c46587970ffd120630c860510ea49f43d844318c320dd430d81a106ea18142ef842b295a13cc218859108f615246408c6b18e64b74394886b2286230a218c37509e611f21bac6190c36177c21584f30c8e014c0288025003e01bc038890711e610c424085810af21abc2748a110a8223e473c83751c19120627981a70b2214b4a56842b0bbe23cc50380530e66015c26a84810c0a28a41c489f32556216442d887111961e5c96e8a2a93e727cc4fc8cb10f2d28a627980530e66015c26a86f924a528465208c2f1415281e5078c2f148d28160298df493ef1074bac808a93eb13cc2a8858a93b33b0c7f689d382fa3ef24d6c8190b212576279807a928f17a42f08be2927f3f6c75981811ee524f67d3871a926f2f3c5ad8381153924ce3b68ffa925f066c4db93cc920f014c93748d388b620cc9eb4881abea0c4234dc69b12a9213632e967e89bb0b3cb1483b3228a08ca259c4dd0a5e12ca413c5490f4f0e54afe431d8f4e1cec1ca847f143e0b7c1ac95f506391f5e8df94f085c71214171409fa68a027a3ded15119111e0639193690eff501492b450f9622283436144b390b61ebc426850f0ade05ec25947638bde523a32ac4f709f2401a2ecc3591b25149e1d38e0485b719a43bf41d783361ccc1b6938b0ec213e4453414b863e149c2ec82d305aa179c0eb857908e24adc5888c050236052c0b189ee83af0c7c2ec85e70a8a0b3c29381bf0ef614b42c782db03ae5a0c33387d70f7a1d8a2f3c4f109ea28322ecc5d908e611c460283b28bb317642ba85450a4e0c7c0df877b0a5a163c16d81d70d2258a441345d9863e160c27885d92c5239fc1d980af1809176618f81bf09e21f5c2c185e7279a151426d852d10ce1b142ef877b0bb24ccc1d9834901261e022ecc5d90caa1dec3c0c7bd179917662ec8bd08cab1c8c3c045278a420b1c1af836116220bcc3e586c5288e075c2c742a38bce0a8a18fc31f2e365e2427ec577044d0c7e0df84fd044e15dc18f954f1d2e3c5218fc1bf09fa089c44085771d2a3a5c3bd8527120e090c49789ef063e04f4afa963506520cd419c95f70a0a05bc1d9841d04be2ac438f865519ee234a497d50b01723c340b749078b7a0b5c1d788ff86520eca293c39327220c7c29394152bea05ba46ece891f9d22062bb8359243615d44a983112c6a058c76a89ee89fb15140df84fd08e611c460287d70a421dec29683ad07660e3416788278f7a220227ec4fd0a8a157c2c747d78aea0d6c50647cb858e0bcc1c981ff054113f60df858309fa3a5c2bb87cb2a9e0b423e5c58309fa15dc3eb85bd027a58d428280270f9637123ebd5f506a2485c4f747cb859e59640b744fd8a420b1caba86c489f70eb49c083b286a31b14aba83b285a31f5c2de41bf8a5a158441382270aee160c27984fb09fa5e241b188ff0a8a4f3c168877b17a20d4446e81be86a31cd427e84fb09e615dc0cd82df0aea2b7472981630f950b463a189070cfe404c89290b901a604c40ce87e510160d441aa870b042e) (q (ReplayFast.packedGroup 6 0x3ac40ee849f093a3bb4774957d0eba30b2021c02300e6065c02180f51d6207747b2812b1bfa497c7348179024a3b5c0308ebb00e201d421e849d1dc63ba430d8583185a14220d2c1631dd904ae0298e7d02560714734412b80a6065c0928ed71bea127c0b28eec824b009403a83cc81eb014c73e812500ae3b7402a8eb500e201cc01d820501ea3b5c09581cb1cd233842e582430fa206944868ee28397014c73e81c582c21d4a095c0551d6a010c0298e7d1bfa0954670925f1cd103d602a8eb5040a00ec0298e7d024a015c76e831507ee03d46fe8ed304aa1ed46708441249e39a4776951302c63a3a07ac0f5025639a207ac0551d6a014c73e807100de01cc03a81ca8087015475a80531cfa01c4037807300ea03d473480431da6034403f81c51d62072e67082431bed071600f8b8280870bc40298e7d01ea39a448d87d10f8a1f3401c8125032e018475d80571dba015475a807100de00940398075062a3bd477881c51d620c240e587b528723b5c02193a50c363b8c6fb843d1bf9010e02a8eb5040e01fc0308ebb00ae3b74011807303be3f841218dfd0902010caf1875d1dd1072e02b8edd004a0fdc1cd41c585e2014c73e80f51cd2246c3e887eb0072049402b8edd00aa3ad40388073062a08140d68ed9039624343dd8dfd0b3e3b8c1fb95cd1dad03d617880531cfa04940308ebb00ae3b7402a8eb5004a01d41878eb101ea04ac6fe825503d20fdc1e68ed68257014c0cb85a881eb065c7698161140901860298e7d00c20c0c07a812b1cd103d60298e7d01ea059c0b087531d4503d66fe803700c2015c76e802501ea07143e983fd07ee3bc476b943929363ac42cf86d28fa70c0c02a80531d6a082473e8127062a550207ac30300c2014c73e812702b63a3c07a81190fba203c8c987d28fff059c1d943038ffe0c0c73447ff85e2497a3e9c18900fe0e94767475382f63a3a181c3011d8501860298e7d00ae3b742578ee9095a30443a9806105e2014c1a48055004a1d0c39a834324be1b94734876106061f4c758839ba8723b5a030c75300a639f402b8edd095e3ba42568ee31822015c76e83f900a601541a4833d1cfa3ad41048127062a1d0c39a80610686203416f88cd07361eea3e9cee300a601541a4833d1cfa015c76e8eb50412049c18a803d0fa60184406958d073724341cd83a51d451f4e01e80571dba3b8c1fc80531cfa0d2402a83431d6a0824093801f004a0c5476182ff1d6246ac7278e210736097c6fe475380a639f402b8edd095e3ba4777806f10d91b4e02a8eb5040a014c73e81270da639a492f82f11b6e206a369c30302574c8c9be4043840604ac1038ebb00fe106c074804282570fec751812b038a00dc18a82090f6a1fa424e8ed7282e3ac4181881b0b3e5272357c2090fa9186e24e849f1dd23bb40a4875d0b06579a2e5c3051235018e12a830500c5141e20281350f6d0d1602692e4850722840b7407f850601fc7f183451eee141c7db8e2503120364844909724f2172c0b4861b072f4adc1cb95a90ab5186e03f8fe30b96059c71881690c3642522e5c07f1fc60d142838e251eee3edc0c490890746420407a8f210b9638c4a859087053a0c043ab94608b973c8403f8fe3068a141c7bb8fb7031242241d1908101ea421c180819f28c23c8403f8fe3068a141c7128f771f6e062484483a32102421c47a87d10f8a036402882030eae27ac10b91a501160a7484c82432a62180c3e3450780fe3f8c0ae8e310a0e42542e5861b887e42422e5c07f1fc60a0c2e595592125172e03f8fe302b63c84283849b2129141e03f89dc89d3050cafa80f729ee468425d8750883f172ca264383818655021a2c3452122039c2838f2102720e0c07f815d2b46057c7188eb9212a030c20f841309d1107e8438e3100a6022c602820321020eac09686af06020cd4403880928c241a43df942f001e126c35381ef21260894a168d1c8707141c1a290910706420430d8419083d186e1a2909101ce014c602441f88265dd21c1cfb7068a42441c187d3101e107c20c841b2126577484c441f868a4244073813900a60a0c045841f13b6130484b441f8272014c1a2909101ce022c7db83830fa6203c2838f2121260114aee9025044a42621c1c5071e4225f48434345868a141c79081970da64204843861b1f6e25f43e9880f0d5d0d16283861b02723c84843831107560cac7db908903461d4c2468053180a0fd4834804d08be00e46c790970316550cac886f11d72424c097841f204a0c14102969707061f4435383450f75107e20f80290175107e4a58dc30b66107a3a9cfb72112047c013818b01763ae2357c12d0d5d186e0ae8e3102be186a357c34906020eac47c834e8c9f098c73f8e8314dd141e28390811b1e03dc09c864f29ae46840b386fb02d20cd4718909320d21d5c026839303461abc05e8eb88d5f4254061843f21221abc3ff90968d5f04d401b954105e253da327c3ab0a0f03dc09c83290656468450f94f689d311048454345a8420e6a192c217192d0a0e0d38fe300ff065c03f8e231ad257548488283212a193c21f8e30850701fc7bb81971c4635a484b81631e423af48438519068a1abcaea9091064a026c283804b09d20a0c84c86c50ea6498c3dd85610fa2246c1788305204a23fc70c954b1b8523fe235828a8507) (ReplayFast.packedGroup 6 0x1524b9e948118350066002801b136a01440218737135e0154029807300ea4efc77f8395120618944dd85e90031006e002801b00ae014402183950499011e2a0898a80370e2400d802300a60dbc173888480371cdc02b805100e601d49df80470e86189400d8919122617a4021911b224e1144481401b80e61cdc03a80470e86189402889810036010c14081f0808f261c39b805300e63bfa00dc737003617a44d7401b87120154028801a800b001413f804700d627241c5818f1205011e002804700d71cec709404784fe2724002802500ea43a40238f3506e20f34870404780d60bc400290e900ae438c1fc80510086032402a907300a63e24151827f0d3e01c4037804700e601d401c8123123643cc3e8881d1dea1eec0c3846f21ea081c1028fc30a7e4b1c333807f21e25dbc7bc86b10a3201b422389f080d7001487482a304fe1a7c035942524be3cd402b90e300a63e241fc805100860324879869f00d6024c41b818708de3f0c29f92c721e214644fc8a771271024e33380531f12048c01c805520e6011c3e787b9068a246c10490f50e161504049860f23fa293a035c02500ea3d9481f806b07a24382035c05520e6081401d805721c6014402180531f12011c1da806b1e6a0dc621d843d21e205b4720406b87f20324091919d00d61c2440a923707bd0a8e13f80051386015402987830dba1b941a3427f800a015c0288053008609340c6978d1f210936874845121c507c6028804300ae015483a845120ed00160028395139201440218055016a03b449683a50d2a0a8a076c05100ae4c3402180531bae06042288f9080db280c8e891510f321c8448a4005800a0e240f8806d13764da446291ef161e151c43b899e80db19bc9db918500ea00941e8802100e20454028804300ae03b42288abb21fa127424f911300da445a076c5cb004a01d41e88f652206415402b910f00a2010c02a807300ea188c89388b101d907c6002805100860e2403980750ca2481c46488c510fa1d6412686d303e229042e586231132295a0f8d21310e20e24039807506e207c42e5862283e31a2c3b780510086015c02a8e012d26233c51585930cc2213c0f8910f20ee114c8a5827f12260e6416e41f180a2010c02b8055008e014c0648451089e3e4483a914b024e09fc0f843718dfe21f43b780510086015c02a807300ea16fc31188990fa622c4887844f11660dc47ae48b380a2010c16080b5121d0dc602b8055004601cc33381df04e65a1c1238370916311442e090768fa71f4c8f148998bc622643e9c451224d1b4e00287590712481c462921300e201bc012807300ea29b451d93470a5a22c433883d11bee2b22126c389240e231490988c710ba2324438868b00a2010c02b80550da61f4c5368a3b24ce22cc52796930d22177cb1483a12c2e23c4126807e916701cc03a85bf0c4622ca3e9c723119a1bfc3e98f66919b015c02a8a411ebe4bac2ef969314ad22c6002888b05e6247a3acc7591117014405a80428fa7177c45947598cda0bcc1c688fc8da742cc22890ae8ca30e344af40058712015c02a8051133a0014446911920f623344d785c111923cbc438860f25ba26a2002c7930ca20014a6c8758800b194400289c30342194402b899d000a278c52b8389119a232443e802500ea22c42ef86c50da615143e983cd15911b4e3c9855e8ca3015c4ce8389119a232c3d788c524261e4c36981a10abe068402b899d071223344629213004a01d42a283cd0ca215049a3911713a2491c51547d380de007c16780b08da71e4c36987930ef61f4c1c493470aba015c4ce8793004a01d447983cd09b619444459157135123368a89207135d222e5128a150cce1c248fe418f80aa01440c747eb8042007c445477f96621c8c3bf47dd88a658aa3e9c54b0e951d6653d8a2100ae267452b9151119220a40128075079a19445208bdf13851d4e3a086f928151bee60c89748da714b43a54687842e17ca30dc6591791172e02b80550d2257a22c1c6672e9651ba286c6812e7113760ba969b02f1135e78983351201120639194c10ba5116e57d92bb15f90fa6117921c85cb066c172863c87771a04211846308b50e7634580b511a50e6e29f92bf117a22d445f883322861ebc9a743919d0e05ca1b9c485084a4be2184cb6509ae0e44b9d8b9f06e62e844a78b4506110dce1c8894f06e62d145c04373873a2bcc1c8853906e50e461c88c0b17010e46214839126d62e821c8c39b10f10dce1c88b6f016a09bc5c38b7524662e5c1ed8687166a2e042a7961106e50c265c091d106110e6e1c5913a86bb216446493970a190c269e3915115e61eb45cb430386721becafa423b8196031471d950b1d8107ee09880d113c907a67e58ff683973fdc74c8fc2838b154c03d412b927a0d72092c5df09b65e4a07ad6292396106c62d81a309b9018e3a0922903fe44d434c81fb04760fa46458c63023a4f92020c667008101862d883bb0eb1010e76180431d46018c0ae80611d76014c1d18a4280c7010c7518dfd00c605a4776812508823b5a031ce69024a37f40218ea300c23aec03182f1025609441d3807e80c7014c73e80551d6a03d475880631ec904ae76b80531cfa37f448d87d10f8a1204a57849d1dd103d612a8ce080c73b5c0298e7d00863a8c0308ebb004601cc03a859f00c6)))) (q (q (ReplayFast.packedGroup 6 0x160e0548b3d16110fce27c8afb15f21cbca50933d0c920b741ed92a907e6446227ccaf909f2568457f44f99e5a2c142b0855308ea58c429d84652242151c0b18b091e821c2498b849d0b0513de97e80a9161111be32e8d4e80e3195427b84f90eba01c4a77846e8e3b126c78246778dba5672224c6a11082269a210c327108d0d76ad280af815e0d7422484210cee1c6498088df0a92197463280a908d631fc4a082e118ea02bc38c88df28c62cbc34193010a923194235852d182a108c5428a728cef02bc1ae844908421c7433b87990c66520238ec44906ba02a45fc46338a8e5b5463644218e3a14b4319844906ba02bc33b80a90f3210845a9868318725b7c17e88590a62329a210c42118711c76319844906ba02bc33b97792602329c43d87988c6719dcb9d80af0e861c722c3d45902e91126a4087f90b0e02bc31984488e3b30c4389c46b137918ce32e8c3108d62504b6a8547137a46146258c668893151c3fc8587186202bc5e6918510f62f8a210c46b084a1a04b6f885910de20a432e84490d56029c15593b086bb02a4210881d0cee2f343cc80af0a5e19fc212887b06ba14c45f145878cee5cea210c677015e20742a388df0dfa1c4c38c973b0f322f8c23586590cfe1dbc34f83c90a7621a44c982dd177e2ebc23a871d0842236c31985df2ae252cc2c3481d8cee1e6412780af8cee02bc3ccc0a92e7630c21f1c6e30dba0f8c2674679a1ce3cfc7f94233a32e171413540f5827219e414140af8f321584a708db3161e4614057864b01e902be1198393059e158475f80af2a1605ac0b283b306521abc40a869313dd20568e5841b2c511fae3b9943d0ea2284c29696d88fa71d043a84637879221c441493f122be1112319c22d0c6618dc904964f11911e663cc87d306ee57bc5e547d3815211743cc95ef0f7b31ec7b18c0e8f3302a422e95a50ac20b849798d1117c11e1e07d81148da75d1c2c846c7863e16422eccee327f6221c9718c228a430d6450f833d0e8257d2287c6af0a41037e0cf80de806b00d434886c70102143a01ac69108e200d21b8c2d505a607c2076c1a90c0a07dc1b182f506e203b42c645318a6210942358a8484670b3c1d583af02d608ca2cdc54912c10d6e3d9819b0ef24f34902838d0da60d6c11e859b0bb11d6639d8a1e8eaf0e6479147538e464f24a02874c8e9713242ae44cd8e963f549e78139099a0d8c1c695a503461ecc1d58a2d1c5d1d2e9e78fd506c60e3417383792826195425387668e930b542b142e5827a17c2002c00505c9018e00280628e6f00144fb4375800a0dd2369c005125d11f6002847c829700140a54655800a19520ebc00503ad184e002861284930014124436b800a0daa2f3c0050bcd143e002850e863f001418f41bf800a06fa0f1c00503c5182e002860a8c1b001430646c7800a20c20e9c00503a51abe0028c048cf300143a44223800a088a094c00502511946002867883db00140f641a9800a06a2253c005094d189e00288d48c470014a494517800a145a2f8c0051395172e002891c8b6b00146204563800a229a2aac005116d11e600285f088df0014363446d800a16d2229c0051905113e00288b8888f001462f43df800a26da1e8c00518190ed60028bba8733001458840df800a037a136c00504d90e3e0028a7886fb00144a14373800a29a21b8c00514c10dbe0028a92868b001452942a3800a2932140c005148909fe0028a2e83e30014511418f800a225a076c0051435022e0028a0c80eb00141be4033800a00ca039c005011501c6002862680df15942b18e9a80a7197c218405188ca1e1a00dd4c92a9900667a881811d01001600d8005003201440c7898080a30e4c00c4005800a1a7c03840438cfe25ba00dc7b3003300640d3801b00861e4c028805300ea157c076888b00de0e24569815711f901be076800500e6222c21180430d1601bc22f9717119220cc22b83db0b96244a076c04300ea006c3c9855f1816257a03ac019034e09fa037c01b00de2414445899880df0014037807508f20e4c0c7403f8f265e0c3de402190be15aa00fc7090a7a3e3a00dc0530036014400c81a71e25006e00d81a70031006e00c80ed029a001422f8021003e0144029857d0af2153400d875302b24ce401f854111f503b60288a04812745d43ca40579d26061c7d1404380865c6c03940438032015c00d8005003203b42be857914f6015c2a080930086279a076c27f00af006400285890b02241c4f3805700a603b40f8427f80a2014c78941f1803200142c08589225903b652d911881270144029854d141e14e447d4073800a01c6037807508f101b63318372807f270c505803f124d01561ca95be8087015c0298f56804b15548974023824e1aba00cd033000b00140218019034e008400f8023004a03b45f84019800a006402180550e960a2c4c0405580ae008400f8023004a01444468bf080870064028805300da1d2c0218f13234637d2021c01900da01c43a5805100860154029815f02d205ac5218ef307460e943ab8ab700fe39b403980510086032402a89a3120611b413c8e4b1c5901ce05a8465121501c63a5805100a601c40af8393148501c602880531e2638146fa838f0fd501b600c81a701da27240298051034e271c61288c52426006c07695551385006e038806f0042) (ReplayFast.packedGroup 6 0x2fd2020c04102a61214212853506ba06ec11a81f3253e0f2442c81091052593c4918671197107ce02081bb06ba14d4242815305ce21fc0a69669021230ea0ddc153090a14d4020835d17f621dc084c3c90e1e216442b885b10e220fc45f93f109520c148fd40f381e603c4289404182a62a8c55581530cca01045518ae926b22b42020c66502a61c3c0d381bb15d210ac29a86630f0a010445e88bb029a20a441f81088377069c0a981af838e14d467f898510e6053441588430211054e3318535079210944ab895b0b2621dc61792f32432216442b885b0bbe08442048829107e22fc22193ed134e117c067812f0f6a1fa40a984ef0d4219ec5ce81af17fe2e8a0d7c66f0d79054e0d789b9039101be0f981ba80a701bc76f85671d39008605480210b3630c2010c1530cca269417c805300421ecc0a983b10cc900862b082e10e061c8c33f876f090a14bcbbe862f00420b8c3bf8ddb1192231c46286d705b21a8c3fd91ef269a4ce4925894515dd014e33281530cfe014c3ca88c523de08b4297828d249508b633281530cfe02a40298795119221c44d2830905f231a4054835d19fe2b0a029c0a9134a19940a98721045a10d43d983712b4a46fc59588c915860e2c029422d85f21ecc29786650d9a1b3c33f80a92b4a48149e68951029a08b4468899b084e0e2c58b4153871a0fcc21887830dca1b8c8c28b0f0cde1584054837705da0de48ac91c5029e054c0af81630ca65bfc01983ad0786156c6cc930888671c8c272898f05c60d240cb83ad071221e2218c3f30cca1dbc054845d0e461c0c2728431090a18bc4c7852f0ffa0b641a4883b2672129408582f70636321c578443187e602a422e83770f790fce4b8879887b708fc0a9920087630ec44648b30876356948df89a505f20ec42f7870112a24f34116867f0ede21c4437844d0b4610ccb9a43b192a21c8c593827307164f2415888c91c8a21c42f483b10e7e10c21d8cabf16fa334c633437196624f1c3d980a9165506fe307859681db178c2f48be080e301c40768afb05fa2bfc27081bf16121bfc98b8af8837f06fc08641ed961601c40768afb0e4e24940f68b0500e20434a708b0905fa4db457f41ed80e20bf457f80ed15f61c9c90f8371119612cc57e410d85fa2bfc03883b115fa04345848db3258207b4582410d85fa2bfc29f807105fa2bfc0868b0b01da2becaaa88bf0f5e5c6c582901915f10ec607680710a160ec422d8b08876303b457d8071230a4c4c580410d80e22bac38280ed15f60bf457f810d15fa454c58480ed15f601c417e8aff09c21d0c8c284ff160210ac86b410d86e20434582437185fa2bfc0768afb00e21384bc18ddb118a2c0490992c126ea2c22086c2fd15fe36cc0868b0885fb068417e8b0901da2bec03885412aaa22ec41f935102160c4217ec1a1037f01c40768afb0e4e5384ba08b05189a2c020d0c1a1037e153c5858af900e20bf437d8b0885fb01c40768afb09be150c9808b011bb636cc58241bf95f203b457e855f15f6121c0388535252a215c42484df0e5a13e20d0c1a1161203b457d80710a8244bc18f85852e15068607680710e8615241ae971d034e162cb5d84dd1d2a0fc41d940ed83422c240768b0b0e7206fc57f855116061e820dfc1bf160a06845848071230a07b6b6a8b00837f03b458581a116125c343378afd15f21e2c38c82fc81db2be403881bf15fe1c8c07686d915f903b607681a11b662c220dfc0ed03422c240df81a1161e2c220dfc1ed00e103b60d08b0900e22be40df80ed03db14b42a18d7515f903b657c81a1161207b446480ec83db01c4582886f260215cc58041bf80e22c140df82dd0bd22be457f8975119221bc49041bf95f22c1433f8071037e2bfc4ba88c910de59ec58081ed15fa06849608b0883db0684584807115fe21bcb3d8531160106fe57c81ed037e2bf20f6c73d01da232457c8b0503422c242a192350c920fb20dfc0710e4637e20d0c1bf15fe01c40d08b0526ea14fc23588bd116a25a48a182dd0e7a2be44ba8b0b0d2e0fb20dfc1ed037e01c20f6c7df1615068603881a115fe52b458581bf8e464eac57c41a1821a0154585410d80e24db4076c07112ea2be2038cb0700e207b458281a115f6120c0868b0b01522c240d4831f15f20d8c07682dd07b64b2cb8b8389037e0dc41d841ed81522c2432d8af913662bf460c810d16161a7c903929b266e45441c48afb0e420b741b184f310ea18043b382bd043e0cfa0dfc1a1035207b43634071960e02a45848071160a196c0868b0b0cfe2bfca37853d117a22d445f886f22861ebc904836307122be4232850d275a15c2038cb0701522c240868aff037e0e241b195ed160219841f9819701522c240868b0b125651bc57d88b500e2450cad3886487e70d8c1c483b1242e24044e3855d0982046c3a482f4837f2be40548b09021a2c2c57f9207118a484caf688251601043657c83f315fa1cbc0df846d160221dc428810d0a6a216c0cd8b09117e2bac21591fa837f13dc57f8b0512ba1a041f98afd084e02a45848537253e216441981a7037e27d42c88afb08be115c1ed84f998960b7227bc3f315fa5b7c42d88bf09f213dc58244f987e62bf423682fd85fa2c021f9c39507e62be42a78aff24c22c1427c858315f50fceaf88b0509f22bec57c83f315fe)) (q (ReplayFast.packedGroup 6 0x3ef4861938100fe035c93180c91fda004c7bf817b1f7a040486990dd07f20ffc86683132195035e103821320e20c9c85040c9834e013a04dd50b02dd013e09a80131efe031c0648fed0e9e05ec0c18fbd21ba430c097917b01ae12f40bc90cd009e004c7bf8fed02f63ef4971874e809f4e0403f8fed21a6004c7bf80c71e62048c01c804b04de013c422890d21be1f443ed87970136246a097c0131efe3fb43a7817b259e3ef2064c147026a434c0638f31025e436c24f90cb082a43740c780cf01aa032471e90871d860a04a85418f818e3cc409790db093e432c20a8a51095a051c284813521a6004c7bf80ef024600e4ac290cd07f24df43ea87db031e0772097c13521a6004c7bf80c71e62048c01c804b02be05ac7de8e3d0312033c86e90c32b0a0e941d190cd00fe42841fc82130f7604bc3ed84ad26f9063e0098f7f018e3cc409180390096063c3ae807f21be03542038f58826b106409a8fbd002606ec7bf4135a95e0406aea8100818f031c0f280c7026a434c07380131efe05340c3818921ba3b0c861858102d249e41cb4135818e05a486d8135087e38f213bc0270229013e76a829d009e01fa0f2c15b1f7906ee0c383b082ff05747de413582ce031a080c0130e9d031e0098f7f1fda0404009816321b6058471e874f2baa031a080c17b1f7902de1298fec8027004c86e404f840e41c2009c013016e013c2bf84c12a8600b40808ecd0ab904be21e8c292195013e0098daf009e04bc71e80c3019e033476190d3210e160411a412f802605ac0b38f3121ae126c86d404fa1ae004c0278e3d02ce004c0b590db09363cc2027c04f219a1324afa811fa6325be2027c11f1f7a00dc05b90a121ae04d400981392a7236bc02783fb025e26fc3dd87b70f861f4440995110486034479896f909365524b4b90db20720bc42bd941707aa53d417090df0b3e41c42e085f881a30344afa412f816e428400981390426085c0ee908721be03641b990d2823f02dc85080130272504caa8815b0992435c79890cd0072013c1fd815d1c7a568c0af8ec321b6030c08f80e7025e2abc2e484412e2643040dd90ca825f080c10b80730836437a08fd0db018f10fc86940b780260e8c86180b71d86031c0c58fbc818f02dc76180131b5e1bc409c9539282655440ad815f02ba132419590d71e62436c8669071025e0fec71e80c31c061b746d783a706be09dc03f80c7048611040f285b3219502de00980b729ae009cab540b78026130426490d7219a0e9c1d183fb023e05a40b58f311c0604bc05b411f8026130486b8daf0de21b7409c953921b6126c79880f70615036621e90ca816f01fc71e80cd002603646d786f1033602f4ab5864f00523584195827720e1004e7f680b7023e435c2b290db0ac2004c0bf851909460e542ac417f802657d47f68fbd02fa5c9c761411faaa2047c9ec9726823f55444ec40b79fda004c1b4817f219a004c05b9319139e508486590d3087a38f205bc17f219a047c86b80b71fda004c12983152bea09e208fc17f219a004c09e9563005e047a0bfcfed1b5e013c1b8813d2aa23ef41df8f3100720aec850817d02fe550ca9c8ec3218600b40138101067218f44b9807f03f631441fe90c11296437a15dc3712aa23ef415d8fec877f004cafa4371802657d486b83fb1fda013c009825304f20da65708fbd057705fc19490c284f33cc401c8fed21ae04ccb7c926303bb4284107836880273fb412984c10992132c86b90cd009e0fec0ee8f31007209e485082bb1c7a004c0fd849b210e436c8508f310072013c86b8fed2df23f7461882270af21a7c0b790d325a23b0c228923f2aa60da61f990388027435c1fd804f1fda04cc2b0928706d23fb486b856521b64a1c00988c12df10da68508f31007228e407490df2e26085c3db88132df25b9496f859f0d3e17f215dc27903ba130486b84c9219a3fb426582bb0aca508486d8ec302ca274a15dd0a11e6200e486b83fb009e3fb40fd849b210e436cb7c8fdd21423fb461882270af21a7c8698a132842212c7618f1f207109e67f682790652430c0c2978a84f33fb40ee817902de0ca407f82792186061476142798a325e3c3d99217075d094e06580c52f1638f20eec4c51b5e03463e994f6816f10141b4940121a5004e76183151fda428403f8dad1b5e36a40538185218605f43a790dd1f7a03fcaa190d7080241c477082430d4e0ce400990cd2b22132404280b7010e0faa05bc031077e1d440ee40139dc2094c1228279006e084c09880d107f60dc42dd82bb016e46ac27080132e8a11543ee44019fda061419a90c285230a4444785c5005a1084b1e409b8216428417b8f7f009600e47f681311b5a36a40c1874f218643749c095d500fe434c068821326fa12b404d826f108a27b48dc84691001026e04d950b01723c048bd43f3a14236bc1048213042e41c484386f521bd0ec6ae08ec286f3057c7de437784c216ac431436987f6100486683b7219509de02683a7074601fc353827721850c661b4975306310dc602783fb03f50dbe20c858914a10be64b28500844b08a41b74061882e211c03082250b621cd4abf42e3883250ca146c1230072012c1fd9328846b1e7c23a422d917a23242d0921e8423178424a41f39c1e37f40c08e1a837708941b74153994e4c0465d41099d3e) (q (ReplayFast.packedGroup 6 0x57b42668363015207c44d6854508fa1d9c50c95a70d8e177c0f38043189e1da48e688c910fa171c16e40e7899a1cd41b1864705a60b1c16782d5002624f407381f1135a15143b386b10ac61adc04c80f481cf033c19a82d5059e035c1b194f72bda4a9426682c70152004c07388190aba1fc47e98feb135640d4837909f047608142f940e78e6a191c49e82d5059e004caa796351a6a0a0a06bd5ed0e6a191c0cd81d70255033e1b1807980260eb2021cca900823202009c0430eea067c39d978901ae01e438d95390fa601e4a7b819f008611fc03c83a70eea0e9439d80d700261c6cb7793bf2e3618ec06781a70a95004e02183a501ae1dd40cf873b00f21c6cb7783a7277e5c6c23f863b019e004c0d380e680f3010c1d383a5197a01e206bc3a5074e010c9df971b08fe18ec067873b033e48cc00981a7033619dc06b821b2e4a08cc787816702d65bbc073d25908ea063c15b9122819f0d74067878a8087048c0218cbd01ca067c03983a5074e036419e86770026069c0cb811f02be450407382c7057e0a4c0fc93331fa63c4407e852f126d03f60a8837d085a123c92e977f030e14f455440e7874e010c1d28677197a03940cf8073024603f408f815f228205741fa80d9067a004ca7680e729ea04bc99940e7874a0e9c0098043197a0364072819f00e6048c07e811f02be039c33b914102ba0cf40d3813503660c842e282610c0632bc1e5837d24b104d633b91412cce49640aa813508b214ec6184135867a1cfc0fe83411da20ed437c925d07ca0ee42ae411f867a03945218293017903f6091819f074a0e9c0218cbd067a1b9c33b815b022a03f408f948882470e9402183a7067a0c448cf895502b61cfc08f85c48203114c01040f18c72309206cc2ed0f663eaa021c043074e284c0d3895329ae1b840b4810124b201a62ad912e8087036409a806901ca04e4009810102460e9c1d282ab266603c447382c3058e3f3402185df13fa44d432e849105b9010e999944105ba1ca432e846b008503c6a7b8fc3214a3cd40bf80f106025184a7a820920e503660d38101074e0e9406c89531426535c0b486e124b237a43d5912e81b30b3c15f813500d2004c0808123074e0e9415581bb03ba14b409194f701b1077629f8bfa8377090c0ee81e516d23cac5fd865b086e22f4437850d176504d603481a70026040409183a7074a06ec7e98243057e04d45ee81e5821a077685290f11f8605a40b58f351c8225f41808c5d0fa21f148d241bb81ca069c1d3819b12a62554a6b8c31044205de306977e826b069c080812300d22f7429681a702460364afa94f70dc2496206cc2bf074e0e940bb831104be04340bf4069834e04e40098123074e0e940ad930b2b4605740af8311062a01a415f827f07ea0364073853b17ba043479a90a51c823b3c01c812d0602030caa0820f042e40fc87a83210c061712073d0f1031e04d206cc3f502be056c009833f01ce30c406c853b031f3d2418090b681b3036409ac10d16d1036618a8f35214a41cc7208ecf007204b4104838280d304e40ad831102ba568c98580130202048c1d383a5266604d419f82e901ce57940c788e7025e3cd406c9073207e3904b1281ad00d1063e00981a71fa6065c1638187154e25dc55441879f9a061c5b389770611061e1c0824f17ed04d60098101024603940d3813902b60c447e9933302ba568c1d383a5055638bca7a83f5025e0b1c0ff81351f9a197c16e8729008611945ab8381176104d67e993331f9a2aa432d82dd0e52010c2328a98825f360c18a88e71e6a429406c903f2c4a3b3c096820f14fa02ccaa04123827203941d383a505da48143d9960505ce504c985833f043638bcb929683040104361c5810c82030e941d38123020246140d3835d254a02a4757812f02be151c2ad813482ff3cd4852903f008a3f0a09acfcf1e9642e40229060825f0d748c2878d22822c3c37e80d703ce5c940ff812f17f22f9cb6a8bf4825f0aac097845d0cfe2f8c16e89472c9904be30e824f149203b47a691310936326a091c13901ee05a4b8f8114820337ec080411f8526290a080d1852e2a0c5a073c2bd0dca1bb42e5876081b32bb41bf40d78dba1262067c6dd0dca5c9419f40c9872a187a063c293242d02de06480b7002703240098f7f018e3b0c061818702fe38f2063d5a321ba508406480c71b5e38f40bb80cf019a15ec8698235210d032606480d701ce0ccc94380d91d86004c7bf818706f1039e06b856121ba117c06490d7018e3cc4b7c849b093a104c53190db08ee092c07391850551036606b85610192435c06c83f5080a570486940d981ae032408090cd023e434c94380c921ae004c7bf84af2ad64feca10802b1c7a03641e6826f00263dfc0638f3101de048c01c804b082e437c4229087074e07743ea411f8192158406395c108265be2080c0d70ac2508471e879d21a655c406c40d78192435c08f90cd07f6031c798810100263dfc0918039025e3fb40bd8fbd0e9e060c861938100fe035c5b5412f8192435c0638f310936436c1bc811f219a032486b80c71e62126c86d96f900263dfc86e857b05c20a340c481dd0746430a08fc0c9018e55c4b7c41018192435c0098f7f095e433425680c7023d032602780c91fda094c2b080131efe031c79881230072012c3a7817b0306) (ReplayFast.packedGroup 6 0xfc03ec041049e01b201fc3591426042ca70806d00823abc170853b007e01f45de86e1179500fe39193511076210c8a18839115e1e5401f917724ae19ec39f932680fb1c0c39180cf090a263c16c87fd06920c6c41d968c80b70e4c03c404186ba01f432e869f00b6044c332806d015205040a98b6917ce5b542f7804119fe30c45e8886b104222ac41688950a9a0f145d98bc308461a041ee84970d520f5c16e91350211054e1ae81130cca2aaa0a0c06d0cca044c96086730f325cec1708bd110a62eca03ec1130cca2fd4089805b0cca36cc8c28be700822f4202dc11300da066ca70805b1a0a05046518c9306220d64423853b05c201f20a0d4e10226016c0cd8d0500da4c04960852d18f60c4438182e1084a042c5c4405b86225cf403680a918621c4c02d80a92e7a30c4235835d0cba53840cd811300da5b544a08633193e1e241ac88470e7e09d202dc0a92e7a30c4235806d0216066c089867325824c0429681410e26311c393805a828301b408980a92e7a30c423592c108de0504980852d0ce61cf40548c3100da1c0c1708359107a1faa0a0c9bd18e901f608581bd00f9044eb8d8113104e46140548c310cca01b438982e125e62f82089c827015230c4089866500da0e54b8d8df32daa2f2a089c7a70cca151c087d185178d03ce05a8bac81cb177c4a3840280db03948c2810106ba02a45e68aa717c601b42148549034e06bcad6406d815204048c28be30e1a0d74553866b079203945e68535084a1dec90c81c7016e0c241c2824704aa538440893ed08ba1f3c411846b0892482c03680f3021d039608080a9175e151cbc28641015236cc07287b1085211d42e680fb8a76448a072c0e5015236cc22e86810a8e450437295ad2e3e4614080835d08c6108c5538be3177e3e1c67f821110d60b748a191cd071224d408640e5815204040728eaf2bf62fe2072c0a90a8e56b41ae877b01ca054c5138ae681cb48acbc2407788d6201203ac1b30432171431a81de80bb0c641cc405b85c20bea02cc2670395005601c803b002a3c6c6c5805d0b62016401b8e0b1096016c53186c480bb016401c803b002a3c6c6c583211e3a230c02d840b1e9a5a4c5c58f3c80b700e400a80371c16362c50b94291e86118c4d0405980b200dc01c80151c16016c0b583cf1861016e01c80151e925c7c2a08a1c80b300dc01c80151c16362c01d8f1b04be30c4532836d1e0d005601b805b00ba066c17880771c7200f4723807502260054618805901f6039470d405d80ba24ec01d803700b638ac03b8075254a238c05b8381230a287202ed5a512d5016e0b68c3122aa28744b5838f19e227a202cc05900b6017425c40fb844a1d9c3b0841505f101de03b801506da10a203bc93b00ee050408a8c31016e05b48aa8a1d12d60e0417788e280ef00dc01d803d1c8e38ac66f85a5061e1bbca2f8c3100ee16cc07d8733139901de25694f7263201da03ac7ff076600dc0ad81691cb23abc50e896b00ea14e44f441bf83023ac20ddc215040e41f20dcc8bb118e4cc20bbc741280e0d020aad421053d03d611882690c7e193a058cc8520520c1484e40a5828259aa002cf9d202223ec0c1938121e1000e0a182d30be20294001804309fe022c20e80131e12015427f8c311e32050c25f84b70ab649743bb95a902aa0014b3540a58006050c045841d05a617c416a8a59008613fc05287730cde13a435e97850d26397c3c140a58286022c021800309fe107420a82d30be20b5452c82cf02da152c244877702c6050c2ce8f09014a05dc29584bf000a045412c802d0e3e57940e040038026179cafa800302c615dc4f740038bce57d416981430be20b5452c808b083a10541fa8013016259ac702819b2a3e0bc400982cf05aa2af46f8858d146a15841ca83a10abe1ddcb67851f01ea0cdc53f8003119e344c1868687127e082c9318e331c29000e2b081bb0006344c6f88a350372085c748830c837737c468985e30bda2ea40dc85f3261906e649f85c1215a38d421e90a68163050c04582d5083a105416781b9016200a401381150336547c65589548373004c0ba41a9844e16420c7d5cf02e903561268ece819b03540668e5080a7014c6d8418786c601e20bfc36300860ecc0d484a705ea37141d9894d0d8905de24783c28087010c1ca9260827303bc66d4135871201e203ec07d27e101860308a12825f15e411a406d8a6a01b2095c3a10a4d04a63808c068247145c8be411f872a1d6207ec2eb005a03fc10e407980f20eaa07ac19b0251039e0df901c81af1dc425a40cf8ee218ba04bc16f167205e2021c2d305aa0d8c067804302ee183437287670ac618641ba85cf06cd010e07380cf06c61cd416982d501ea025c3b586e50686010c4a4829114b25652021c013059e0b1c1b18735019e0b5406b80f501ce025c3b586e506860b4c1c48043015203f427d811f09ba2ce426b411f85aa0b3c55e40fd81ce0b1c009816f2a1637d204bc0f500260b5416782c705a60d8c067838901ce010c26680a90ac6050c66087350c8e03f41a182e9012e09c42ae811e812f090404b80a102dd047e2a5851d044503f63028647065e489c3228031005a06e4249851b04e103d600982d5059e0b1c1698363019e0e24073804303a61d9cbbf8a192b4e158c932953102c615744f7404381ae))))) (q (q (q (ReplayFast.packedGroup 6 0xe0c00983a30d4e02340568d3b2dde130417780e31e2102b605692031816057c1778068815b043417c408d8d8a1bcc06a8ab280ef0e0c00986c50746136c0cb826f06b20d8c1af87410f6602dc03f81a30d5e105461880ad04d2023419594f506461a9c0dd86c103e216e42638077259e39448748fc901fa0ae20ddc2ef0ade218419781ff242610dc547408d882a004c03f826f0d8a0a7c0dd82370d4e004c03f956b011a52ec03b8e5084d3004c0ae815503f30caca108a42815b004c07a816702ba02b40aa848d03f20a8c019925d0c8219246ec4237854208dc0aa8269273a00a4ab543bd87be456a1c1c22b0346025a11ec73f0ba9040e9bb93f522e100d69e69205071a194c11f823d029e01e48fa80330c46135401a83c3182e122c08140eb811603aa08fc3950eea0d6408f87ab0705015e1b6807880330ef402b817b00310ef67b08f5102fa39ba1dccfef0e3a3fc21dacb4b02be1ea202ac55700aa156a1d8c7f10762158408580208763265c0b2900d0ebe05f4a108ee887573ba42b48ee2874f23bc73043a5841217ca1cec385154d0e5e009902a824b5bdc09297448723417c95f418faa16063a1c2c38105310e0e34d80c8853b2efc1ad829d26d6315a14ec309053a56943d98ab92bfe2c82028c65b00a10bf61ca806a837b0f244f08445037a5b8207ec8eb03123612035d3bf00d60bf407e8383070a235a17ed36b01fa2eb417e8b87246603f4111868f0a7201c416e80f3175a23a45de437f82ba39fa07ecb8700f648cc1bf8383070a1cec0d380591c0a03f4afa936b2e510e162a787a50c3e1bac291438382a6557a1bfc1c727f6089a1bec07929de2fb21bcc15701c50dd629c81ca86e31b84326855c8597178449091d7104905061c9814081d7069c1d9847905961d5c1cc807303be03aa08ec35b17a100be0178027023a3b421aec2f52e6104fe0d384ff02d20d7409f807906da1d543ad87870eee2eac1b442718a761504138435d872a0d721b3c251012227521aec15b02d2059c1d188352a6a0d9c1ae436985ea44ba1b3c52509fe403c528435d8ab2442c89784411cb50d0e11c93448683050c2f84097883a052403940218042025a19fc021126d0cce0108fbe865f00847e6431980423daa18bc02111cd0c4e0109718861f00847e9430d80423ada185c02116490bee0108b3885f3008499942f780425ab217ac02124b10bbe010946885d7008493842e980422cb216fc02116910af60108af48577008459142b780422ec2154c02119490a760108c54853300845fb429380423242148c02117810a360108b66850300844c642798042262213ac021179d09c60108c9884cf00845ed425980422d4212bc0211631094e0108b54849f008462c424d80422fea125c021196509060108c5284770084619423580422d32119c021187508c60108cb8844b0084574422380422fca10ec021182508660108c808423008463c420b80422dda102c021152908060108a8a83ff008455441fd80422d020fbc02117c907c6010871e83cb46b40b741dfa8420a6473f41dd811e030c3e080aa816302c45e241d78b1617c42c641cb884e4e1445e88b517fa24ca0e3d2b727f616420a8c423073904160b4815b0a51038e010854a81530ef4019407780ee18c2044c1c710e21fdc9b982570bbe5104038406d8bbe178c201403f8ede450c9b386da8043008401f4041a16a42dc24d8f2680431524b9e80410112008403681a70e46164426e80a901c20ebc1c49700815315241ae8105147d008604480a92e9e01b40d385490b22136c01080412e3a2f1c6ed8bca81131524a4080a9004205442c0971f2e3a02247d4858702f2009c0eb4089ae3a15240a8858102e605d40719747011105462a4971f06ba069c2c584dd1f52038c0b9810582860222037c42f0ca61b9427a839903ee571472f811d00de00ca054c543161e0d7405485432e3e069c45581050a9a05440eb8179147e3ea40e541d7acd658f436941cb9d2e06a2082d14128f21e3a080d1a70a9a041408041c18bbe17a420182fc82a715ec27e41418a9a12243d883d126425232094c3932721016e1ac805a82270d6416f873f072646ba087c25f07e1041637c82e9020a111a084cf432206127488f41018e821b02076d3bf00e10396b3283908037196c00d40cf828609fa057c80906ad01f612f82210bae0fc2005c00b284d00fe08080ed00fa00fc0578b631d5e01040368b31118e217401f872305c214bc24294c52d922d7a057c0af0a5a01b43828eaf008201f4391842505c2033c4c782f7171102be03680af01da3abc03e930101ca2a0c5f040ed961e14b4757804100fa10cc03640e580da010439180a90cfe487c464886f01da09ccb9b948f0562039403840ed80821d8c036407d80da0104757803f00fa0b84084810d0f02044c16e85e3021e2f2c96080ec821f36cc087411380823abc036803f05c201f4084810d26d2231c3c085df0e7e044c3378db327d65d745da411380823abc036803f05c201f4084810d26d2232443880af16c62a945e592c119fe2f82084c04100da1c0c08982dd288204242ef852d11da2c3c5d6411380da01043919151118e217492b81290bbe5bc45e592c117c10426020806d0e061c8ca2085df24ae23b445787af0ad62eb422f87ca80fb01f4757403f9d5e) (ReplayFast.packedGroup 6 0x40240258001008202dc09c8f0b0056405401883f907fe40047fe83b7287100c601b954105e210f41cf8ffc8057004c8048e1b1d9200dc00080410742177c20391ab2a824b84178843d000657947fe8a2d00620f32013c04b0002088402080b70742004c07495c705ae405410b81391e16000c80692e1081246aa004c3f5080a101c1ff80731f32344c7c681430b621f1a002c0272a16000406a8009008202dc015803b02ca02540b095c90026333ca1285c5000a32fc6eb8ea90ace0c041d2403b802637d2015ccab00522e0a004c0131ede009ca8585a90002035402080b70742004c004402781c2004c14b8abd1be900267858f6d01de336c10b8209202a3f7c2ff85c48003010400980090076009c015806500ce000470d80e1157a011201dc01300120104015806500ce000470d803b02c252d4a7b8df480770e8442340019fb2083c05b82ff000236d2015c3a1108e010400980091fb2083c05b82ff0076009c1ca8393071a00ac12a8e1b296a0c5475180492a8202cc0f64049825a3a34a7b8f0a80570e3405b8fd905fe2a3a004c04100ba083c05b82ff0262009c1ca801307260e344aa834f05f220243e6804900ca034c06580c5001200ac6fa81f31cfa058448d8cbe80574e0495b8c22801304c410782ff069e201c3df838905560cd40048247005606b44b381ef051246c48a84049808204c410780b705fe0d3c40487e9100e1efc406839300760e2400985f30002012419a809b062a1eec1fa809d12223ed40d6881b03de167c2df85e5181208a49508043283102766fe8e5b1c5a05f40d6881b1c2207bcaa885e523c60fec72a409b8662036c9c094b514d60a0c0b78e5b19be04dc35a404981364e04a5a80488137004c6fa81f3012a059400285672b92375a000c7e9249e0bfc12a80010155017604d80b712aa004c02e8041066a0a9c80d804d020e3ac49c094b5013a05ba083c17d20c23eccaa8905d01fa53dc78d40fd826203de01c83012a82138c2f940c3870a0c2204ec13703c90176062805d296a3ac204dcf71030205ec75893811f6501767ec80cb1c550126707817b1c210026098803b05fe0d3c40487e90392500c0049541018a032c015ceb5296a38b2013c243008202dc0098027270200ac02e8f6f1fb2049c01d82ff041e0d3c40487cd0fd2073ca01859f1fbe012447a8cbe80934e040098ea3062a012406181611c35012616780410742004caa083f504fe050c806804907f6087c800405d804e4e041678243008202dc009813100ba03e44aa8161022a58f47698163010e026c0ce87e30fca493c405809d05fe54da04eceb1270638aa04dc56128a6265a02ec02b004e4e041218041016e004c098805d05fe083c1a788090fd207240079461197d01760df8f708057009c9c083150486010405b83a10026255419a94f7054e00ac098805d1d623c6c0628039060255042f983f509c609fc09e905c80bb0bfc1a788090f9a1fa407b402b9fb23f7c7858e290b32500a013c955059e0b3415f8243008202dc00980fd1bea542c05c802b004e0274135867507a6026c08a963d02ea021c090822728a6017470d8ffd087a402202ec4ab00ba0bfc107834f0be6202468593cb0ebd03f6a7b8335008a04c43fa82a7069e20243e687e901ee3c6c4be8fb281ef0724a01800f2a423c72022cf0b1f6201147ec405d9ee205ec7d940418742017471c80131fd203f485c94b51d7605f47dc95510742017471c816502c2010202ec3a11b42004c7f48395014e01742b080fd217203dc25090b50aca42dc0978ebb02fa468c7dc40f7aaa205bc1988da1026e03dc85c88a10d6901761d0801300ba03f67bd8fe90e2e05ec9c08fb880bb0e8405b80131fd2032c083819d0fc6493c07e8255205a090c0538da1071a0ce4087810d00ba0c3c9c58c3080bb0e846d080f7026e0cc405b80131fd2032c07e8255205a0884053813302ea0794141822700ba1ad49824133abea368409b816303ae1314068410d94260c3caf2810d02dd043e09e830314260c3caf281e5021b05e42a28e18820f368409981071c2e0c0c85a40fdaa2202ac7dc808f27023aea06ac221021d03361d58ea280b314e49d7404f9c0a554402c40499fd2403461b9014804b2dcc29e820a800f001c03b8078800f0e5407e80d5034e01dc003816b13b609b46ab8f5b05ea0092003c1a7009e004c03f80fd0e86035409f807706de29441fa841d082a362c00390b321763ee471c82150d460122003c07f019a084c0868301025a0d5c404880d0f9a1eec0039520821b01fc77e8ec70092382a07ec1a709fd035606a81a702be051c0ae944b27f23c0a06ac15f034e05740d1817f18de3c0c52840ad80ee051c39b8f06811b43cc777818d1f3d01de0d3955900ee0d8c27f407780ee068c357407786c630c4207841506b21d041af80770706051c00983a327f6023405680d5076a03f41a394f50b8a1754324837f1cfe05acad440fd8d8a136c260832b111a2b342ed8257162e2c54589853d0ad9035620a80ad081e1b1406a84c1065622345668e571629035620a80830e820d1c2e281b31cf655dc2ad84d2815b06dc98f408d8026023413191c7287e05740b5847f2b52156c1b4408d80ee4fec00983a3011a05740b581f914862b3425d84c1225e1494185408d809e01dc9fd840f06b2)) (q (ReplayFast.packedGroup 6 0x4c0b284fd02c60b3c086400f802602dc020800500020cd418a800900160e541d08131018a004401c810b0602003c07b8c3704123ed483d907d01fe0e341988339002e0564b948015014213f200bc5190a3e05e43d185af1ed9005670c85591296131431e400f818a01040008005066a41e4104912d016e0c040858039026208841ca83a10026284ca3095410be60d3c00783f50ac20ec4403874b08be03a43df911300e607bc0f5811b0d120f642e18b79004a024a008c0090082004c05b8005066a0c54005801500223d14006912c802b004c05b8041000a0cd418a80090016082478e800d20f50046004817d018a0c540088efd1e9601040988001072a0e845098015033a15842b291a31e9100563f287e7101654b41aa95dd1e761d0c7a6839f059e1fb2008c00902fa010400980b7000a000419a8315001608841d0813700223f3c0b081631cb644bc7aa81d7087e11ec1b9912480230014006c1372a720342005c7790eee35746bf8131018a05f41048d411bda03fc0ac9551012a378466f80f7006e346cafa8163099237a46e485651bb900261c9801300023a8c67e80090022010400283351d6a08240988315044202dc005830305ca00347348ee31dba00e41808f808017004c7518cfd00220824098831504423ba407e8e69026e00546fe8037002e03a4ae382d700e6002c778869f07ea3b742e0803a802f3ba475183151dc603342029262802b004c7518cfd00220c5411080e100fa05b403980530b220fd400a926280233b2403e8cce801b130ca168881005a5792004c04100263a8c0988315000a000411080b704860b3412f8ec91bfa0cd475a820900123b7456b8ee9001639a41808a67285e139c057400babea132477740098082000400283351d6a082412f8dfd00263b2416782431d4604c405b80091cd20c04a178809062a299c1ab83fd07ee1d0c77887ed1dad0026000825f1bfa00dc0098ec904860104751813119fa0c540028303026e0cd47748eb507f6082400692631de20dcc06640058002088402080b700263a340028243057e0b3412f826104ba002402580110302005c147800b1d9237d40f98d13006e085c01181b30b8a04e465f80f9004e3b741fe91ab2a821d14178963d1dd1009e2e880a30151008e10b803700963a347548139197e003476e80231dd210248cc402382862962006c0371dca54fc3e1800c802f33f49c092448017002400881810026001416682bf05a2000412e826104be0b3c12180411d1a02dc1ca828f1d9237d40f980271d52082409c8cbf0056005c7748edd041200dc02583fb095e008c3dc800a804f06cc19b8917052a0e3437b40118026001416682bf05a20024000826104be0b3c12180411d1a088405b83951aba386c14780371d9237d4751808f01561f0c40b87cf0fb223d47858027202a00ac80680310232004400b900107f626fc1f082090b7e17147ef40178d3a097413086e9002e275a018cd5d095a4bd4208841f232a1ba2015c41d019d009e02582171006409c8048341201900260098f6f0002001412f8e0f019600dc69782610486010474680b7051e0c5473e808f01561f0c927880b0fc6067400481b31eea082401340098082004c000800504c234bc16682bf05a20a3c6fa825f1c1e090c7b780cb1cfa023c0558e8d249e1f8c0ce856104ba0e5400480170ab5002600980411d1a3dbc000800504be383c065824304c234bc1478e7d011e02ac92787e3033a1f0c4058315006e02dc00480278f720fd413f834f06aa0c042758ef902863e62004c21704123e8414a8f74800b0e4c90b8041004e00ac7ba8209009a004c7b780051c1e032c01b83931d1a002493185610062571c7ca89c11f421a7c20c840d1f323cdc01dc7450bf500c62b08df51e263dbc6eb856705f63e72004c027072600041d0801300623e5cae38fa1001210247cc4009806200247cb40319a5e101c1ff8fa11f1a01841cf400981d23c4c110800910da3e5a015c00123360e841c985c50c0253d4178838d00260c4419b80271ede001470780cb006e0104746802b042e0d3c2f9880d0ac20c947c880c7062a3c4c61b8ad51f3100ae8cd8fa1007617fc4b64027872600040208013004e00ac10b80310b8a466c19b838d02f600ec9c0896d0bfe3f4201dd4f5033606cc6898f131bea1f241bb829505361bda018c041005608240098ea9008200ac1048393042e41f46bf80010442036c16b95d70d621afa015c01300823a340008031254a0bc41a7880f195600a41d08d81004e012c1c980050442060401d82d70172000c0158ec903e63ba435c80370a0e375a01dc0130182036c07485f31bea01146eb4031804e012c1c98005002601047468001044202dc01889b1145a0b5c31080c101d204e40c081f31bea375c65f803700760674022c567034900ee74687e50fce200cac68d130b623b5a018c66d0057009c0258393000a004c0208e8d016e04e40158ec9006217cc0c081f3197e00dc00195411dd2033420495c71a2500c616a8393000208841ca83a100260bc4af281b529ea4c7c1c68f1705a237d465f855d1c32000c0b185910d66005a015c2d50179009e1c980050026010474692170026386c01b8d5d000201041d08ec9004e40240158217041240547ef94f500c210f47fe402b8026386c01b8ec9004e) (q (ReplayFast.packedGroup 6 0x2a1c3348005240a2b94594402b802a00942b08031116a450c9e39151240e00ac6444031802a0044ad2853d0e1251bc9ca8629259248140ab8ac0803f0054012801112fe25ec5fa801f00623cac0f68035278900c65fa8015002200c455294631492454401ac515118900c65fa80150ac2004429e870904864e5445e88b510e2450c8a88c892b5e044c3429440803f004400a853d0ac21c2422e82e10e46007c4bb81b9033221747c58979080e0d2410b8079071200047bc807f0cd25422012c025002e1172012d36b002200542b082e10e124c5c5d640158082005401a8025007e00448ed8b7f17960044ad293cd158208e40184041802a00d4012872b007e00441ad932d1795009600a8025007e00d40088c430a6e12149a5845d099a2ef201fc005002a00d40128bbd0e56120c021807100221c241c98041117622d44249143007e454416c811705b901161a480268087005401a868d0716004460c920880835554008401585fa005201ac011006a222463d403b834e00de1ac802680571eb458a4025804a0054015938f0dc20d6c5e5845d06b600449e18bf4805700540d38025002200ac29b8485006e00ec5ce4037890a004429b8015034e009401b803ba696117401cc363004d00de0088bf52b4a1ecc5718b4f039630d2015c025005631ec01ac00517e900ae008802b000a56943d98b7f158200c6aff8b28805700540088bcb0a8a05042a6963f0a82068497180f31dd5009e1d9800100f100963ef8014804716f419490b8802f0e540c3401597ae30c400887d706b656943d98c93170a2b2caff8b328023088c9b580110526005c1088231002a17ac42d8023004a0dea011c023046100960a685108047004414980170422005411a85eb24624ddc11d401587161ecc11a40118446004401181a709ea13c400a845d0fbe08c439180170422092464382348047069c11181a9071a5814b5e87b306f9005626682228023004490282228023005411a801104620904395838b029a088c6058211090e215411d40179816088a00ac7b3044500469b58222801f260c00089fe801b3fac7608185217d002e17b91cc80070004008800d0086002c618800f0f260b3c16382d500262c7400a8c030246000c2ad88e0802b00440058c0b01c500461638011001a010c0058c31001e0b3c0008013002a005c17d90f28023000400988dd001a010c0058c31001e0b3c16380010026005c0f4803109fd0036005800f0f260b3c16a80130d721acc008800d01161034011855d00aa12243bb80990042034447b40238022010c0058c31001e0b3c163800100263d5487980e30c4e005e90d8317016d0036aa3800b801e0b4c00091f50732005c006868d0f260b1c16a80130056052c01180250632002c1484025a79a190c01a859c80470b4c00091f5073200ac00b800d05aa003c16782c70086004c01183bd237e184c0f840238f26052c296831904ea07fc15b866b0da9005e2a2802a801b0b4c00091f507322f540078793059e0b1c16a8013001a179c2c8814b057a0ba410081af03fa07b48df8612801b0b4c00091f507322f5403c800f0f260b3c16380430026005c0f6800d0d8d005e15e82bb04b20ba410081af09be21dc0fe8857284a212412b872d05bd003eb8d800f002e0b1c1298889165d003e011800f059e0004009854500f2300c01280e48047003c0218017058e30c47d2971b04a61c24013400f80461534007402380860004adf8017058e094c3848b53004630c41708027a62e2c6a011c2d30026179c2c780230731005e0138037001f010c61880012b7e0b3c00980390076005c00780111e1201041bc82fb21ba486c17c404189120004163852b006313041cb4017802e010c61880390076000403c95bf059e004c3f892870a32480c0184017808630c401c803b09121ddc000807905aa004c2eb804100421abc20680168083058c244877700020b1c0688396807712243bb80010a760b3c0098c03002a1e7c0688e788073000403c95bf008630c400980e3002a078c2ad8f54802b004c1678c03132e000ca0a8014806f000401395bf059e0b4c00985e70046022c1cc96830b2215140a582eb044a086412584250cd60fa443b402b859e0b1c0098c030b22063c0014027ae36009c02180131862099427f82c705aa00042ae80bd21e63b9c0c2900a804f02dc16782c700860b54000801300d601e4013802a80630d6417c402b817a157cb5d852d063e093c1128233043219ac117868f016a33d406b4027800201ac167854502462f5417c402586b20292011c00123e9005e268832d099d005644e81748023000400981e30759003e16982d50002025c03c400d85a60b5404b81e30b3a4f32005cf9b04e900260618aa6800b0e3c0ab828b089d000676a8001000a0cd41108041016e0e8400983150012002c00682e5071a0cc4181831b001e03fcaa8942d111a010405b8b5706023d2a007c0010026212c0b7400d8082004c0078005066a02dc18a80090016404c002804100260cd47ef8209016e00447d8800d06023172008c00506720cc41c680410026000419a8fdf0412403418a83950742004400b851902ca00547648163202a4b847858409155d005e806901103a6126c26280d11e1500460028013201a0044808849b001b003478540118ac20e3400080b70742) (ReplayFast.packedGroup 6 0xac54f82bf01ea01a41d4832102d6059c2a080b080570e048b388bd10e202244e282dc805300145e9808d1861008639a83630726035a00ec53f2f224dd2004c00900f1005e6878070801b021c042805c801302dc004831d023e00269b58009002e5e5c006802b054a00a400e816b02ca561c0108553038a24240138329030e070c1434021805600740b2816b072a237200ec017005600241529797003a154c28c80810002004c1cb95f50041020604e8008803b4dac004801700560a9400e80a92f2e14b432e800d07de22f443786ab055639fc06440298012005c15287752a1602f405f9217268a077c0408029085e036a015c009054a005c01585532f2e4dac00e9587001a448c29f85d9013e2e9a015c0172f2e4dac00e9587001a1504890401780564dac00b80a5014e007432e853f015620a445e946c815714fc235865d1f065da45d240a5802e158423580a481531a0c03840a580120a94ac3809d0002004c90b8e1c813b39fc23f4017802e027204fc0b500e102763ef8c30804739c45ab4009a6d6005c0118008808301041484023a6d6007437f8023067e4d5c5ec4023a6d60074bcb830f001a150401184e5255d010654d838116b1008e9b593750039001e003802700460524020809d083214041b28066813b008caba80e68083008c0a495752bbe039a011c14900820b8c1b184ff2bee15dc01181650139008e020836309fe01dc2bb834900462372020c14906c6141420a95df159201dc27f95750082000419483931ce62cdca85843b1bad010656480770b1a0104a0a93912a1502768858e5b087a449204cc1c104cd025e3c892d4812b1c54bc940938cb65e0cacb829c811b1c54bbf876b030e0d8c30b86150002194203dc24d003b0234133808d001a007403d829101da4efc1ca81870532561c15b84e1016a43940498edf110e3e4a049c183031206348018fc52b463b7a00ec01d011b5e5c15b80ed13f609d200ec0ed2b0e00749df87750cba1a0c13382b726ee20bc4168395030e47bc44882990c561a942b9901703fe177c0fb82dd2dba19d434b94570992027ca678ec50a2209d2037c423084a087202fc0c7034e01ba027c0a9012603148a2401d88d60272006c07926d60442002d2050ef200149e691bf0c86194c00686cb02560072006c38d2d7a00349b58005071a4f34605855b0686039200ec38d067a086c06c4005800a00360d38c0b02be0e34019936b06b900161ad838d05ce003499c8005279a4d1400e94f702f20334480401dab4a05840b28a3f071a0b9c99c80e107520d6c1c695a500390036ad2800d1f520e3417693cd047e56943d9809505460262006c04f0a5a1ecc0a6835b071a5694019936b18164f340b2816305da017c0469345001a40ec71f8f3304aa0c145488205152e1e6c53e404f899a4dac605855b071a00cc33c8c308067025c1c48033009e240204ac09515c2000c1d440998ef20262046d36b01190266068837902f1025e90287b325c5017e6b095e50751013e605805f009d00ce02f936b00660236605855a80671ecc1c4813500ee0bb41ed81a317de02341739205065a1abc0a79413068a0f8c019405f80be1ecc1c48097163a06ac5044097834e240204acae127c6025c1d4405f87120014ad281a70f660e2490296bd2b9e009c02080e901a5013e9b5855a8083013c065402d8a9a00b201fc20d03b9007e0d3802d0a9a151400f95f502e62b84013401f803e1b7c01f854500be01046fa80c7012a37d40bc80270156029204ac06f1579007e016854d0afa007a037c0d506c2009a020c1a70a8a000c03786df038e00fc02080c280df069c01694210a9a031c74a8e9701364b3c0b88072805b069c01685450202583c3d883d10b1a162c27984f503e2026403781d10129026601685450b161b842c6841901321372016c0bb07a200a406e95cb005a3c4a06ec5450b1902ee2a280eb07a200a405d80dd0b1903ae016839301c900b61e8802d2c6a15142c540518a7a0142029cf1325c616f2026c053009a01ca073c003006103960ea88e51e9d006e33e85e90035037e37f87050519036e13181cd03c1035e0ec86750eca0afc1d480df276101a61508155276100be285853300d1001601780048007000c00240d581d60012069c69f17d9033e61e800480df01bc00240cd8d3e054a03ac0750009032e34f81a8818f05fc00240c5902a0012061c50f000903060a580048167184c00240af8f96001200fc01f000902ae1b5800481530b0400240a381ce0012050d1cb0009027634f83128137371400240998d3e0c1a04bc69f1361017e02f8004812b16d40024093878e0012047d6070009022e179800480fb06540024079ae360012035d6cb0009019e1cc800480cb58a40024061a0b6001202ec69f0c49015e2ff800480ab184400240538c120012026c6070009012e34a800480931a4400240438cda0012020c473000900fe238800480731b0c00240318d8a001200ec0a5003a0de40178153075e573c480402f80065af2015c39500d60a12012c741005d007e0018350802b069c01c401180ae00041e74005802a0094008853d003e56941ad802b173a2b8c9c288b52416001490296e918f500aead280250022005429e870900560e2c0188a4922a2231490993950f662a1a018c02b0716005400895a50f5a)))) (q (q (ReplayFast.packedGroup 6 0x196c00d87310c160f9c11e8709010e18ec325877d01a618dc45e4013a42e004c0008177072e0bec73c4041a5e2542c05c827702dd00b6006802d0a7e00ee00a8028805b1c2432d800d002a00a43be88bf0f5e11ac8a7401b80360e2421c802c803700b400d803b0ac2010201dc01b0cfe00cc61288c910de011401d82ab2e6d011600d846b032e006c019802d0cfe14fc9ff4033871600ca01dccfb001900b600d803b184a2324437825b008a001c016876700190116002801b008a01c42358151056d011632e800d008a1c5400d803b184a232c3d788c910de00b415b853b0249011600d803b184a232443781f70cb201141869745056d0116006873300763094464869907da0ada01dc02d0269006e00d8028805b0d8c006401b802a0036022800d00a6006c01d802d1662231c42e88c910de196c002826f034e07041c986d123fe0d4a016c005003619fc0068053028a55545e688b5005a450c7c38794808b1c24006403b808a00ec019c03300e1011e0d38026808b006c1c5803b807623149099555001900ee612801b803600340028071017602d41dd9315105d006e002800d00a6069c1c980b10dfe006ca3182bf00d20ea40f383492c5e0b7200dc00d000a02c401d86ff000a033c2ee88bd10de006c16e94410bbe213405d401b800a033c06a801a80770e4c0028311022614840f3804705b900360068025800a01ea006c00505320034002867f00a607fc59888c710ba009401d8e37052200b4030403b8bbe17bc2d681f6804b014c002800d034e07fc012803b0002011403f85f50bee07fc01d839300e2037c1468b3111961f84463885d050209e4391856105660f0405b838710221ee4031834d13bd018e13c95db032602d415b404583fe069c01280df008a24c201dc0df0e465af415582bf00e200ec32e8e4480770aac59888c710ba232443787fb050209e4391867f034e15842fb803b0c5a1aac1d38ff680774dec15b402587120c6430d82bf00d2518c0fb81db0752079c16e80df2ce1003600280530ac2197c00683890716026459888c9118e21bc3689735055621745b082b500a61584006838b000a026406f87230e8e0a341a9834b050209e418c83890a0e1fbc59888c910de21f4462828d01be158404c83530696197c33f8e37052200b4031827505ba227cb5081b103d5003632f8723000a01cc33f80530ba62324463886f10ba1c0c01d80771c8a5cd41a984810b4e38dc20284db0692069c2b08279050201c414881fb07263fd41dc8063004a003408a4077800a014c0e085d311921fec9f082b6807700ec0294073800a014c2a2867f00c30a64802827480a700a4ac3846b01f600a4235958701c2014c13780730122308c6ea802700ee04ec03080d08123038428c912480ef03748044073833e068c009816b02be05a403f8e511f923d0c05b8091161a5ccc8598203042a01dc0399127082e0422029c02908d6561c029801327f605ac0af816900fe3b8c7288fc91e8602dc0c58b0d21d20e8c8594053805211acac3805301c23754013813b00c2034406d40e1815a449206dd009004e036c06ecfc902de05f4a108ee281b714649718dbc80a7014c17d8c2280130024138402f801200ba06cc0090239030600480c081af002419940d580120f12069c009183d033e00482f8819b00244b140cb801256a2064c00905d503160048aaa818700245e140bf80122c6a05dc009176502c60048bf8815b00242ad40ab80122f42054c0091329029e0048990814b0024126409f80122dc204ec0091731024e0048b68811f0024573408d80122a32044c0091569021e0048be6810b0024613408180122d0a03cc00918d901ae0048b9280c31ddc37186eb09121c6a02dc05b00c2001401580290612508c5ab404f8096013a030c0c7008300a4002804100c2150403590eb057e01e4384839a80f311ac1168829037a2ea2035c00515324bf4078838901010186014802b0082001429e870918422a3c394946305b9010633f865b00520014121806125fa03c429e870911b222f41c48c2110de1ca416e811300c60102030c0290cfe0014015806105ba1ca429f850280c3224c33f865b000a5e0c612921f07121b2416d88bd10de044c0318b58805700a403c80850a7e00148b388b52286454416e88bd10de21c41c086690056018412182f1288201ac2ef93730fe625d45d44061a2a20b74258867f01260e24031402b800a459c45a914322a20b7445e886f070219a4030844b096219fc1c4802b00c656bc5dc4061800a0182042c009000a2ecc004802900f2459c45e866910520014385853f08c245c498b808505c22fe2042c42322ce22f4334886f106622d400283810eda031c1ee86811bfe48441eb85df048a3f045bd82dc80c3454403082dc81031a2c00288bd116a21bc8a18975253645445538a9b05ba031c32d806280f30024014806d000a2a64385839b155501b6014853f0e160afc036934908d622fc3d7839312520eba036c393019d004624487330aaa00449c581a3020a02b202ec0090ab900a6014800504ce01742db8b5c80bb30c4004800500ba2f740638071174e04440a8405d80ba00241788029000a099c3838bdd0b3e10a40368079061e3d7444d8a9e80f310a41c982f10052167c40f808e80bb0e4c178800504ce00a42cf80c706c6) (ReplayFast.packedGroup 5 0x1400080b7002a003c01480cf0176013c00b4015800e003c0098309016e0e0405895a5011d004e01b8011801e004402d8005032e001c01480bb0162118400e40118026001c0078029002a006c05b8001000601fc1288669000a068c0cf81970a7e040c0088baf00663de200dc00500e100560028071000219ec32480030052001c007800500fe005405a827b003648244628beb175d006e00280ba802b068c05e80131dde02b400a8dfd02ba05ac06540158002000c03f8251016d004e00080050346001c00780130096012405e801500360084056805d0912009454c80b51bfa00ac05b8371019d00ae000800300fe068c05e8005032e219401988cb1d9e1f841d18191016e397475d4025832e00a4544897701190086000800300fe3bbc72d81dd007e081c830807520f5006e0008013002a068c02580bd0052003c324815d02d6032c01780ad150248945564015800200a40078649000614fc73f837f02d6032c056912e802700040d180130142316c0324013800200140d1819f032e001c001800f0052005422f8012802b000401880b3009a09cc4128013116a11848a188650111004e00e8aa68023000403f82ad055e14fc05880a9014e4dd400e88bb117e117c233885d0f5e00c4059856f0bbe013404384ed05ba4ebcaa092ea801f0004063800500120a640148f63056d003637f833b2291002600280a4800f031c000c00100360092000c00d0076001c29b848525fa22d490592950002006c05f8683000e14dc24292fd116a482c94a88bd10de5cdc009801b05620222003c0130012001c05b801b001a0014067801101b10026009801b001a00149f380cf016d0006000917f001900060028013003600040678197034e00a40158051013d000600d800d001e00240108001002a066c006836d00420b14161860d2f26177c155800f00524bf445e886f0d5900861c98311001a0db41d4815b02d2059c006800f00520db4137846b2b0e433c84790b11f8e0d9c7264015812e0032009c005005a006c061800d002a006c00980530726518c752806d00d200840d181f50c1a018404e804500d50186ac3800d0dc20c444aa80e325ee505c05681671105014e0068015005214fc002801b00a6136c38497810175014e009800d002a00a429f8363000a006c0298731010e4d1c45e882901a606f2029c0cd001a00540148363000a196c00d82dd008a021c04a85df0e120e42022c00d002a0b2c0144013801a0054014853f0e6a0d8c002801b05560afc16682c9019a1834009811b04fe01143b282dd010e17846dd4045801a0d8c00a80290a7e0afc16682c90c1a004c08d827f000a)) (q (ReplayFast.packedGroup 4 0x4c0ff807d00be39fc194808300aa105c020816502da07f415484d90ea5002e00780010006005c1158067000a069c2c884db083a017c00e800d0086015c051808b0cf6004400586670cd607fa005c0c9000e177c00f806f05ba1ca414c802100160ada010c0170692177c382874c80171ca445688a510fa5a1c8a188a3001609f4038401f802e0d2400385df0e16007c7b3802118e22d1c1ba8ade80431ca4385839d29b9007e00382f10046565c5d740118002003c2ef8007002e0d24178822b000a069c033859109b6107402f801d001a015c021808b0006028c33d800901ae002406480b1018a02ec055807105ba1c943348427045e165435d400d8002003c00e82f1000e005c11581a700ce164420e805f000a177ca8180af001a00240678be9001201e4040853900210036000800f002e08ac0338007034e164420e805f000a007c0068aa6803f007400380050bbe00345e68be300b20a62006c001001e005c1158005034e019c2c8841d00be00343458f84801b005c1a480070bbe0bc415b8baf0046003200ec00f0002007a00bc047001d005661781f680271c0c38883088023021403581cb04e5003e0008013002a001c0028baf0022000c0078029075e0e2401a9206802b004c008800f00520004001853f0cce219c7bc40138026) (q (ReplayFast.packedGroup 3 0x36005800f0aea000c002828c800f069c00740038002003c00181a7000e009a005c0010005001e0078001000e00261b0835f00ce00c2003c01706c2000400781a70016001c0608008800f003c000800b034e0304000800f0006069c752801b001e0004006822f001615140378007019214b400285df056e09d400a929f00ae2164b4382dc801b0bc400b800b001a00140ff400d801e0004001807f0456019c0d3824300ca01f402f81291cfe0c9c194808307ea026c20b804102ca05b47218e63115200645b6803d27ed001e007800100160bc40038017045600140338349034e000c2ef86570cce19ac331808b0072) (ReplayFast.packedGroup 1 0x380270002003c0058009000600440008005001a0d242ef80c70e120c2459d8352800b00140088003012500460058575001d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34121 : (runProg 6 (evenMask 217) (s34121,get4 s34121 0) p34121).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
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
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6627 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h29 h38 h42 h47 h64 h78 h91 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34121 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3547,(R (R Z7473 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z966,Z4638,Z966,Z966⟩,⟨(R u4 Z1833 4),(R Z5720 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2694,Z6736,Z2694,Z2694⟩⟩,⟨⟨(R u68 Z169 68),Z3799,(R (R Z7642 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1146,Z5065,Z1146,Z1146⟩,⟨Z2083,Z5837,Z2083,Z2083⟩,⟨(R u53 Z2809 53),Z6919,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4210 u103 103),(R Z7805 u47 47),(R u65 Z427 65)⟩,⟨Z1300,(R Z5229 u29 29),Z1300,Z1300⟩,⟨(R Z2290 u106 106),Z6110,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2948 57),Z7071,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4408 u29 29),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1518,Z5394,Z1518,Z1518⟩,⟨Z2489,(R Z6453 u94 94),Z2489,Z2489⟩,⟨(R Z3181 u64 64),Z7259,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3651,Z7503,(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),Z4668,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1871,(R Z5738 u103 103),Z1871,Z1871⟩,⟨Z2715,Z6798,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z218 65),Z3837,(R (R (R Z7696 u64 64) u94 94) u128 128),(R u65 Z218 65)⟩,⟨Z1177,(R Z5109 u29 29),Z1177,Z1177⟩,⟨(R u42 Z2157 42),Z5857,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨Z2865,(R Z6943 u47 47),Z2865,Z2865⟩⟩,⟨⟨Z546,Z4245,(R Z7837 u47 47),Z546⟩,⟨(R Z1340 u94 94),Z5282,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2336,Z6206,Z2336,Z2336⟩,⟨Z2999,(R (R Z7117 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z797 78),(R Z4525 u103 103),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u96 Z1637 96),Z5416,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2576,(R (R Z6532 u64 64) u128 128),Z2576,Z2576⟩,⟨(R Z3258 u128 128),(R (R Z7292 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3712,Z7540,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1070,Z4688,Z1070,Z1070⟩,⟨(R u38 Z1942 38),Z5791,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u117 Z2740 117),(R (R Z6855 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z334,Z3880,(R Z7739 u94 94),Z334⟩,⟨Z1212,Z5168,Z1212,Z1212⟩,⟨Z2222,Z5966,Z2222,Z2222⟩,⟨Z2908,(R (R Z6998 u47 47) u94 94),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z586 68),Z4290,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1390 91),Z5301,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u42 (R u38 Z2365 38) 42),(R (R Z6292 u64 64) u128 128),(R u42 (R u38 Z2365 38) 42),(R u42 (R u38 Z2365 38) 42)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7160 u47 47),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z875,(R Z4547 u103 103),Z875,Z875⟩,⟨(R u65 Z1703 65),(R Z5557 u29 29),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,Z6638,Z2623,Z2623⟩,⟨Z3373,(R Z7367 u47 47),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3759,(R (R (R Z7565 u47 47) u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1115,Z4716,Z1115,Z1115⟩,⟨(R u38 Z2032 38),Z5820,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u53 Z2758 53),Z6885,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4158,(R (R Z7775 u64 64) u128 128),(R u68 Z372 68)⟩,⟨(R u121 Z1268 121),Z5187,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2248,Z6030,Z2248,Z2248⟩,⟨(R u121 Z2932 121),Z7023,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4385 u29 29),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5335 u29 29),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2454,Z6354,Z2454,Z2454⟩,⟨(R Z3100 u128 128),Z7189,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z914,Z4615,Z914,Z914⟩,⟨Z1789,(R Z5573 u29 29),Z1789,Z1789⟩,⟨Z2667,(R (R Z6688 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3465,Z7428,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3582,(R (R Z7478 u64 64) u128 128),(R u1 Z10 1)⟩,⟨(R u4 Z978 4),Z4643,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1838 4),(R Z5724 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2699,(R Z6745 u47 47),Z2699,Z2699⟩⟩,⟨⟨(R u68 Z173 68),Z3806,(R (R Z7659 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1153,Z5070,Z1153,Z1153⟩,⟨(R u121 Z2121 121),Z5843,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2819 53),Z6927,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z436,Z4223,(R (R Z7814 u64 64) u128 128),Z436⟩,⟨Z1316,(R Z5233 u29 29),Z1316,Z1316⟩,⟨(R Z2294 u106 106),(R Z6130 u94 94),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 (R u42 Z2952 42) 57),(R Z7079 u47 47),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4413 u29 29),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1553,Z5401,Z1553,Z1553⟩,⟨Z2498,Z6478,Z2498,Z2498⟩,⟨(R Z3205 u128 128),(R (R Z7264 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3675,Z7518,(R u65 Z29 65)⟩,⟨(R u68 Z1015 68),Z4674,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1888 53),(R Z5743 u103 103),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2721 53),(R Z6803 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u38 Z244 38),Z3860,Z7706,(R u38 Z244 38)⟩,⟨Z1181,(R Z5113 u29 29),Z1181,Z1181⟩,⟨(R u42 Z2161 42),Z5862,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨Z2882,(R Z6949 u94 94),Z2882,Z2882⟩⟩,⟨⟨(R u4 Z555 4),Z4249,(R Z7843 u47 47),(R u4 Z555 4)⟩,⟨(R u91 Z1373 91),Z5288,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2346,(R Z6222 u47 47),Z2346,Z2346⟩,⟨(R u57 Z3010 57),(R Z7128 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4532 u103 103),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5536 u29 29) u103 103),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2598,(R (R (R Z6565 u64 64) u94 94) u128 128),Z2598,Z2598⟩,⟨Z3319,Z7301,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3719,Z7544,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1082,Z4694,Z1082,Z1082⟩,⟨(R u38 Z1948 38),Z5798,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u117 Z2744 117),(R Z6866 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3884,(R Z7746 u94 94),(R u4 Z341 4)⟩,⟨(R u96 Z1219 96),Z5172,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2233,Z5982,Z2233,Z2233⟩,⟨(R u57 Z2914 57),Z7004,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4298,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1394,Z5305,Z1394,Z1394⟩,⟨(R u78 Z2390 78),Z6306,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R Z3074 u64 64),(R (R Z7169 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z885,(R Z4552 u103 103),Z885,Z885⟩,⟨(R u42 (R u38 Z1729 38) 42),(R Z5561 u29 29),(R u42 (R u38 Z1729 38) 42),(R u42 (R u38 Z1729 38) 42)⟩,⟨Z2639,(R (R Z6652 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3382,(R (R Z7387 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3763,(R (R Z7577 u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R Z1126 u94 94),Z4722,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u38 Z2042 38),Z5825,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u53 Z2762 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4169,(R (R Z7786 u64 64) u128 128),(R u68 Z379 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5192,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u42 Z2258 42),Z6050,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u121 Z2936 121),(R (R Z7030 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4392 u29 29),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u96 Z1431 96),(R Z5339 u29 29),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2472,Z6372,Z2472,Z2472⟩,⟨(R Z3104 u128 128),Z7197,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z924,Z4621,Z924,Z924⟩,⟨Z1805,(R Z5577 u29 29),Z1805,Z1805⟩,⟨Z2671,(R (R Z6700 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3489,(R (R Z7443 u64 64) u128 128),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3601,(R (R Z7485 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u4 Z986 4),Z4652,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1854 68),(R Z5729 u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2704,(R (R Z6778 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨(R u1 Z180 1),Z3826,(R (R Z7677 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1160,Z5080,Z1160,Z1160⟩,⟨(R u121 Z2128 121),Z5848,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2833 117),Z6932,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z472 78),Z4234,(R Z7824 u47 47),(R u78 Z472 78)⟩,⟨Z1329,(R Z5262 u103 103),Z1329,Z1329⟩,⟨(R Z2319 u47 47),Z6150,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u57 (R u42 Z2956 42) 57),Z7087,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z4417 u29 29),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u96 Z1583 96),Z5405,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2506 u128 128),(R Z6494 u94 94),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨(R Z3209 u94 94),(R (R Z7277 u64 64) u128 128),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3683,(R Z7523 u94 94),(R u65 Z33 65)⟩,⟨(R u117 Z1053 117),Z4679,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z5747 u103 103),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u53 Z2728 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z277 u102 102),Z3866,Z7719,(R Z277 u102 102)⟩,⟨Z1186,(R Z5142 u103 103),Z1186,Z1186⟩,⟨(R Z2210 u47 47),Z5866,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z2892,(R (R Z6958 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u4 Z563 4),(R Z4270 u103 103),(R (R Z7851 u64 64) u128 128),(R u4 Z563 4)⟩,⟨(R u91 Z1379 91),Z5292,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u38 Z2350 38),Z6234,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u121 Z3027 121),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4537 u103 103),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5540 u29 29) u103 103),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2602,Z6570,Z2602,Z2602⟩,⟨Z3339,(R (R Z7306 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3730,Z7553,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1090,Z4701,Z1090,Z1090⟩,⟨Z1984,Z5811,Z1984,Z1984⟩,⟨(R u117 Z2750 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3962,(R (R Z7756 u47 47) u94 94),(R u4 Z351 4)⟩,⟨Z1224,Z5177,Z1224,Z1224⟩,⟨Z2237,Z6000,Z2237,Z2237⟩,⟨(R u57 Z2922 57),Z7010,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4305,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1417 u27 27) u32 32),Z5310,(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2433,Z6326,Z2433,Z2433⟩,⟨Z3086,Z7175,Z3086,Z3086⟩⟩,⟨⟨Z894,Z4600,Z894,Z894⟩,⟨(R Z1762 u106 106),(R Z5565 u29 29),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2658,Z6666,Z2658,Z2658⟩,⟨Z3417,(R (R Z7397 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3780,(R (R (R Z7596 u64 64) u94 94) u128 128),(R u68 Z161 68)⟩,⟨Z1130,Z4726,Z1130,Z1130⟩,⟨Z2073,Z5829,Z2073,Z2073⟩,⟨(R u117 Z2783 117),Z6908,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4180,(R (R Z7793 u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1288,Z5204,Z1288,Z1288⟩,⟨Z2273,Z6082,Z2273,Z2273⟩,⟨(R u121 Z2940 121),(R (R Z7036 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4397 u29 29),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u96 Z1439 96),(R Z5372 u103 103),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2478 u47 47) u64 64),Z6402,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7214 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z942 u27 27),Z4626,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1816 u103 103),(R Z5581 u29 29),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2680,Z6716,Z2680,Z2680⟩,⟨Z3505,Z7457,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,Z7499,(R u65 Z21 65)⟩,⟨(R u68 Z999 68),Z4658,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1862 68),(R Z5734 u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2709,Z6789,Z2709,Z2709⟩⟩,⟨⟨(R u65 Z208 65),Z3830,(R (R Z7687 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1165,(R (R Z5104 u29 29) u103 103),Z1165,Z1165⟩,⟨(R u42 Z2147 42),Z5852,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u117 Z2845 117),Z6938,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z517 u27 27),Z4240,(R (R (R Z7831 u47 47) u64 64) u128 128),(R Z517 u27 27)⟩,⟨(R Z1336 u94 94),(R Z5266 u103 103),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2325,(R (R Z6166 u64 64) u128 128),Z2325,Z2325⟩,⟨(R u121 Z2977 121),Z7093,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4520 u103 103),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u91 Z1590 91),Z5411,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6510,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7286 u64 64) u128 128),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3692,(R (R (R Z7530 u64 64) u94 94) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1064 117),Z4683,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u38 Z1933 38),(R Z5751 u103 103),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u53 Z2736 53),(R (R Z6838 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3875,(R (R (R Z7731 u47 47) u64 64) u128 128),(R Z328 u79 79)⟩,⟨(R Z1206 u32 32),Z5162,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2217,Z5871,Z2217,Z2217⟩,⟨Z2901,(R (R Z6981 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z577 68),Z4284,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1386 91),Z5297,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u38 Z2356 38),Z6278,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u121 Z3037 121),(R Z7149 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4542 u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),(R Z5553 u29 29),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2609,(R (R Z6626 u64 64) u128 128),Z2609,Z2609⟩,⟨Z3353,(R (R Z7352 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3738,(R Z7558 u47 47),(R u4 Z148 4)⟩,⟨Z1099,Z4710,Z1099,Z1099⟩,⟨Z2000,Z5816,Z2000,Z2000⟩,⟨(R u53 Z2754 53),(R (R Z6880 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4126,(R (R Z7763 u47 47) u94 94),(R u68 Z365 68)⟩,⟨Z1235,Z5181,Z1235,Z1235⟩,⟨Z2241,Z6014,Z2241,Z2241⟩,⟨(R u57 Z2928 57),Z7018,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4310,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5331 u29 29),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R Z2450 u79 79),Z6342,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3093,Z7183,Z3093,Z3093⟩⟩,⟨⟨Z903,Z4608,Z903,Z903⟩,⟨Z1773,(R Z5569 u29 29),Z1773,Z1773⟩,⟨Z2662,(R Z6677 u47 47),Z2662,Z2662⟩,⟨Z3425,(R (R Z7410 u64 64) u128 128),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3786,(R (R Z7626 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1135,Z4730,Z1135,Z1135⟩,⟨(R (R Z2079 u102 102) u103 103),Z5833,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R Z2805 u102 102),Z6913,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u65 Z418 65),Z4190,Z7799,(R u65 Z418 65)⟩,⟨Z1293,(R (R Z5224 u29 29) u103 103),Z1293,Z1293⟩,⟨Z2278,Z6094,Z2278,Z2278⟩,⟨(R u121 Z2944 121),(R (R Z7052 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4404 u29 29),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R Z1496 u94 94),Z5389,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2482,Z6434,Z2482,Z2482⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7244,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u91 Z954 91),Z4632,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1825 4),(R Z5585 u29 29),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2690,Z6727,Z2690,Z2690⟩,⟨Z3534,Z7462,Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3550,Z7474,(R u1 Z6 1)⟩,⟨Z970,Z4640,Z970,Z970⟩,⟨(R u4 Z1834 4),(R Z5721 u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2695,(R Z6738 u94 94),Z2695,Z2695⟩⟩,⟨⟨(R u68 Z170 68),Z3801,(R Z7644 u94 94),(R u68 Z170 68)⟩,⟨Z1149,Z5066,Z1149,Z1149⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5839,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u53 Z2810 53),Z6923,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4212 u103 103),(R (R Z7807 u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1302,(R Z5230 u29 29),Z1302,Z1302⟩,⟨(R Z2291 u106 106),Z6114,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 (R u42 Z2949 42) 57),(R Z7072 u94 94),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4409 u29 29),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R (R (R Z1521 u14 14) u29 29) u32 32),Z5396,(R (R (R Z1521 u14 14) u29 29) u32 32),(R (R (R Z1521 u14 14) u29 29) u32 32)⟩,⟨Z2491,(R Z6454 u94 94),Z2491,Z2491⟩,⟨(R Z3182 u64 64),Z7260,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3671,Z7510,(R u65 Z26 65)⟩,⟨(R u68 Z1010 68),Z4670,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 (R u38 Z1874 38) 53),(R Z5740 u103 103),(R u53 (R u38 Z1874 38) 53),(R u53 (R u38 Z1874 38) 53)⟩,⟨Z2716,Z6800,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z219 65),Z3854,Z7701,(R u65 Z219 65)⟩,⟨Z1178,(R Z5110 u29 29),Z1178,Z1178⟩,⟨(R u42 Z2158 42),Z5859,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨Z2878,(R (R Z6945 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z548 4),Z4246,(R (R Z7839 u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R u91 Z1369 91),Z5283,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2342,Z6210,Z2342,Z2342⟩,⟨(R u57 Z3000 57),Z7119,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4528 u103 103),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u96 Z1638 96),Z5417,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2581,(R Z6538 u94 94),Z2581,Z2581⟩,⟨(R Z3259 u128 128),Z7294,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3713,Z7541,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1076,Z4689,Z1076,Z1076⟩,⟨(R u38 Z1945 38),Z5792,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u117 Z2741 117),Z6858,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3881,(R (R (R Z7740 u64 64) u94 94) u128 128),(R u4 Z335 4)⟩,⟨(R u96 Z1213 96),Z5169,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2224,Z5970,Z2224,Z2224⟩,⟨(R Z2909 u128 128),(R (R (R Z7000 u64 64) u94 94) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4291,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1391 91),Z5302,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2377,Z6294,Z2377,Z2377⟩,⟨Z3052,(R (R Z7162 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z877,(R Z4548 u103 103),Z877,Z877⟩,⟨Z1706,(R Z5558 u29 29),Z1706,Z1706⟩,⟨Z2633,(R Z6642 u47 47),Z2633,Z2633⟩,⟨Z3375,(R (R Z7369 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3760,(R (R Z7566 u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R Z1123 u94 94),Z4717,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u38 Z2033 38),Z5821,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u53 (R u38 Z2759 38) 53),Z6886,(R u53 (R u38 Z2759 38) 53),(R u53 (R u38 Z2759 38) 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4161,(R (R Z7781 u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R u121 Z1270 121),Z5189,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u42 Z2253 42),Z6034,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u121 Z2933 121),(R (R Z7026 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4386 u29 29),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z5336 u29 29),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2465,Z6358,Z2465,Z2465⟩,⟨(R Z3101 u128 128),Z7193,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z915,Z4616,Z915,Z915⟩,⟨Z1793,(R Z5574 u29 29),Z1793,Z1793⟩,⟨Z2668,(R Z6690 u47 47),Z2668,Z2668⟩,⟨Z3470,(R (R Z7433 u64 64) u128 128),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3583,(R Z7480 u47 47),(R u1 Z12 1)⟩,⟨(R u4 Z980 4),Z4644,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1848 68),(R Z5725 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2700,(R (R Z6747 u64 64) u128 128),Z2700,Z2700⟩⟩,⟨⟨(R u68 Z174 68),Z3808,(R (R Z7666 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1154,Z5071,Z1154,Z1154⟩,⟨(R u121 Z2123 121),Z5844,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2820 53),Z6928,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z440,Z4228,(R (R (R Z7816 u47 47) u64 64) u128 128),Z440⟩,⟨Z1317,(R Z5234 u29 29),Z1317,Z1317⟩,⟨Z2295,Z6133,Z2295,Z2295⟩,⟨(R u57 Z2953 57),(R (R Z7081 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4414 u29 29),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u15 Z1573 15),Z5402,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R Z2503 u128 128),Z6486,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨(R (R Z3206 u94 94) u128 128),Z7266,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3677,Z7520,(R u65 Z30 65)⟩,⟨(R u68 Z1016 68),Z4676,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1891 53),(R Z5744 u103 103),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2724 53),(R (R Z6805 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3861,(R (R Z7711 u64 64) u128 128),(R Z249 u14 14)⟩,⟨Z1182,(R Z5114 u29 29),Z1182,Z1182⟩,⟨(R u42 Z2162 42),Z5863,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R Z2883 u64 64),Z6952,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4250,(R (R Z7845 u64 64) u128 128),(R u4 Z557 4)⟩,⟨(R u91 Z1375 91),Z5289,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2347,Z6226,Z2347,Z2347⟩,⟨(R u57 Z3011 57),(R Z7133 u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4533 u103 103),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R Z5537 u29 29) u103 103),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2599,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2599,Z2599⟩,⟨Z3321,Z7302,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3721,(R (R Z7545 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1084,Z4696,Z1084,Z1084⟩,⟨(R u38 Z1949 38),Z5800,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u117 Z2745 117),(R (R Z6868 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3885,(R (R (R Z7747 u64 64) u94 94) u128 128),(R u4 Z345 4)⟩,⟨Z1221,Z5174,Z1221,Z1221⟩,⟨Z2234,Z5986,Z2234,Z2234⟩,⟨(R u57 Z2917 57),Z7005,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z595,Z4302,Z595,Z595⟩,⟨Z1409,Z5307,Z1409,Z1409⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6310 u94 94),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R Z3075 u64 64),(R (R (R Z7171 u47 47) u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z888,Z4590,Z888,Z888⟩,⟨Z1741,(R Z5562 u29 29),Z1741,Z1741⟩,⟨Z2645,Z6654,Z2645,Z2645⟩,⟨Z3412,(R (R Z7391 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3775,Z7586,(R u4 Z158 4)⟩,⟨(R Z1127 u94 94),Z4723,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u38 Z2044 38),Z5826,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u53 (R u38 Z2763 38) 53),Z6901,(R u53 (R u38 Z2763 38) 53),(R u53 (R u38 Z2763 38) 53)⟩⟩,⟨⟨Z384,Z4170,(R Z7788 u47 47),Z384⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5194 u29 29),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2259,Z6054,Z2259,Z2259⟩,⟨(R u121 Z2937 121),(R Z7031 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4393 u29 29),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u96 Z1432 96),(R Z5366 u103 103),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6378,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3105,Z7198,Z3105,Z3105⟩⟩,⟨⟨(R Z938 u27 27),Z4622,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1813 u103 103),(R Z5578 u29 29),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2674,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2674,Z2674⟩,⟨Z3493,(R (R Z7450 u47 47) u94 94),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3603,(R (R (R Z7487 u47 47) u64 64) u128 128),(R u1 Z17 1)⟩,⟨(R u4 Z987 4),Z4653,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1857 68),(R Z5730 u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2705,Z6779,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z202 65),Z3827,(R (R Z7681 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1161,Z5085,Z1161,Z1161⟩,⟨(R Z2131 u106 106),Z5849,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 Z2834 117),Z6933,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z478 78),Z4236,(R (R Z7826 u64 64) u128 128),(R u78 Z478 78)⟩,⟨Z1330,(R Z5263 u103 103),Z1330,Z1330⟩,⟨Z2320,Z6154,Z2320,Z2320⟩,⟨(R u121 Z2973 121),Z7089,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R Z4418 u29 29),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5407,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6497,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3211,Z7278,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,(R Z7527 u94 94),(R u65 Z34 65)⟩,⟨(R u117 Z1056 117),Z4680,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u38 Z1925 38),(R Z5748 u103 103),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u53 Z2729 53),Z6831,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u15 Z289 15),Z3868,(R (R Z7722 u64 64) u128 128),(R u15 Z289 15)⟩,⟨Z1192,(R Z5144 u103 103),Z1192,Z1192⟩,⟨(R Z2212 u47 47),Z5868,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2895,Z6960,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z564 4),(R Z4272 u103 103),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u4 Z564 4)⟩,⟨(R u91 Z1381 91),Z5294,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2351,Z6242,Z2351,Z2351⟩,⟨(R u121 Z3028 121),(R Z7142 u47 47),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4538 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R Z5541 u29 29) u103 103),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2606,Z6582,Z2606,Z2606⟩,⟨Z3341,(R (R Z7319 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3733,(R Z7554 u47 47),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1092,Z4702,Z1092,Z1092⟩,⟨Z1990,Z5812,Z1990,Z1990⟩,⟨(R u117 Z2751 117),Z6874,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3967,(R (R (R Z7758 u64 64) u94 94) u128 128),(R u4 Z352 4)⟩,⟨(R u96 Z1226 96),Z5178,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2238,Z6002,Z2238,Z2238⟩,⟨(R u57 Z2925 57),Z7012,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4306,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1418 u27 27),Z5311,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2439,Z6330,Z2439,Z2439⟩,⟨Z3087,Z7179,Z3087,Z3087⟩⟩,⟨⟨Z895,Z4604,Z895,Z895⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5566 u29 29),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2659,(R (R Z6670 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3418,Z7400,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3782,(R (R Z7604 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1131,Z4727,Z1131,Z1131⟩,⟨Z2076,Z5830,Z2076,Z2076⟩,⟨(R u117 Z2784 117),Z6909,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z396 1),Z4182,(R (R (R Z7795 u47 47) u64 64) u128 128),(R u1 Z396 1)⟩,⟨Z1289,Z5205,Z1289,Z1289⟩,⟨Z2274,Z6086,Z2274,Z2274⟩,⟨(R u121 Z2941 121),Z7037,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4398 u29 29),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1485,Z5383,Z1485,Z1485⟩,⟨(R (R Z2479 u47 47) u64 64),Z6406,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7216,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u91 Z945 91),Z4628,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R Z1817 u103 103),(R Z5582 u29 29),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2681,Z6717,Z2681,Z2681⟩,⟨Z3527,(R Z7458 u47 47),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R (R Z7500 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u68 Z1002 68),Z4660,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1863 68),(R Z5735 u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2710,(R (R Z6792 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨(R u65 Z212 65),Z3831,(R Z7688 u94 94),(R u65 Z212 65)⟩,⟨Z1166,(R Z5106 u29 29),Z1166,Z1166⟩,⟨(R u42 Z2149 42),Z5853,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u117 Z2847 117),Z6940,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u91 Z529 91),Z4242,(R (R Z7832 u64 64) u128 128),(R u91 Z529 91)⟩,⟨(R Z1337 u94 94),(R Z5267 u103 103),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2326,(R (R Z6168 u64 64) u128 128),Z2326,Z2326⟩,⟨(R u121 Z2979 121),(R (R Z7094 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4521 u103 103),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u91 Z1592 91),Z5412,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6514,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7287 u47 47),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3707,(R Z7536 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1065 117),Z4684,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u38 Z1935 38),(R Z5752 u103 103),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u117 Z2737 117),(R (R Z6845 u47 47) u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3876,(R (R Z7732 u64 64) u128 128),(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1207 u32 32),Z5165,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2219,Z5872,Z2219,Z2219⟩,⟨Z2904,(R (R Z6991 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z580 68),Z4285,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1387 91),Z5298,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u42 (R u38 Z2359 38) 42),(R Z6284 u47 47),(R u42 (R u38 Z2359 38) 42),(R u42 (R u38 Z2359 38) 42)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7151 u64 64) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z859,(R Z4544 u103 103),Z859,Z859⟩,⟨(R u65 Z1694 65),(R Z5554 u29 29),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2610,(R (R Z6627 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3355,(R (R Z7359 u47 47) u94 94),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3739,Z7559,(R u4 Z149 4)⟩,⟨Z1101,Z4712,Z1101,Z1101⟩,⟨(R Z2001 u47 47),Z5817,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2755 53),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4134 u29 29),(R (R (R Z7765 u64 64) u94 94) u128 128),(R u68 Z366 68)⟩,⟨(R u57 Z1244 57),Z5182,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2242,Z6022,Z2242,Z2242⟩,⟨(R u57 Z2929 57),(R Z7019 u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4311,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u91 Z1423 91),(R Z5332 u29 29),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2451 u79 79) u103 103),(R (R Z6346 u64 64) u128 128),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3094,Z7184,Z3094,Z3094⟩⟩,⟨⟨Z908,Z4609,Z908,Z908⟩,⟨Z1782,(R Z5570 u29 29),Z1782,Z1782⟩,⟨Z2663,(R Z6678 u47 47),Z2663,Z2663⟩,⟨Z3427,Z7412,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3787,(R (R (R Z7631 u47 47) u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1137,Z4732,Z1137,Z1137⟩,⟨(R (R Z2080 u102 102) u103 103),Z5834,(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨Z2806,(R Z6914 u47 47),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z421 65),(R Z4198 u29 29),(R Z7800 u47 47),(R u65 Z421 65)⟩,⟨Z1294,(R Z5226 u29 29),Z1294,Z1294⟩,⟨Z2285,(R (R Z6098 u64 64) u128 128),Z2285,Z2285⟩,⟨(R u121 Z2945 121),Z7053,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4405 u29 29),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1497 u94 94),Z5390,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2484,Z6442,Z2484,Z2484⟩,⟨Z3158,(R (R Z7247 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z956,Z4633,Z956,Z956⟩,⟨(R u4 Z1827 4),(R Z5586 u29 29),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2691,(R Z6728 u47 47),Z2691,Z2691⟩,⟨Z3540,Z7464,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3570,Z7475,(R u1 Z7 1)⟩,⟨(R u4 Z973 4),Z4641,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1836 4),(R Z5722 u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2697,Z6742,Z2697,Z2697⟩⟩,⟨⟨(R u68 Z171 68),Z3803,(R Z7650 u94 94),(R u68 Z171 68)⟩,⟨Z1151,Z5067,Z1151,Z1151⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5840,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u53 Z2817 53),Z6924,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4220,(R (R Z7811 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1305,(R Z5231 u29 29),Z1305,Z1305⟩,⟨(R Z2292 u106 106),Z6122,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z2950 57),Z7073,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4410 u29 29),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R (R Z1523 u14 14) u29 29) u32 32),Z5399,(R (R (R Z1523 u14 14) u29 29) u32 32),(R (R (R Z1523 u14 14) u29 29) u32 32)⟩,⟨Z2493,Z6462,Z2493,Z2493⟩,⟨Z3183,Z7261,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3672,(R (R Z7511 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u68 Z1012 68),Z4672,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 (R u38 Z1879 38) 53),(R Z5741 u103 103),(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,⟨Z2717,Z6801,Z2717,Z2717⟩⟩,⟨⟨Z225,Z3858,(R (R Z7704 u64 64) u128 128),Z225⟩,⟨Z1179,(R Z5111 u29 29),Z1179,Z1179⟩,⟨(R u42 Z2159 42),Z5860,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R Z2880 u64 64),Z6946,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4247,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u4 Z551 4)⟩,⟨(R u91 Z1370 91),Z5285,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2344,Z6214,Z2344,Z2344⟩,⟨(R u57 Z3001 57),Z7124,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z799 78),(R Z4529 u103 103),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u96 Z1640 96),(R (R Z5534 u29 29) u103 103),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2582,(R Z6546 u94 94),Z2582,Z2582⟩,⟨(R Z3260 u128 128),Z7298,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3716,Z7542,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1079,Z4690,Z1079,Z1079⟩,⟨(R u38 Z1946 38),Z5794,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u117 Z2742 117),(R Z6860 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3882,(R Z7742 u94 94),(R u4 Z339 4)⟩,⟨(R u96 Z1216 96),Z5170,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2228,Z5974,Z2228,Z2228⟩,⟨(R Z2910 u128 128),Z7001,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z589 68),Z4294,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1392 91),Z5303,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u78 Z2378 78),Z6298,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3072,(R (R Z7166 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z879,(R Z4549 u103 103),Z879,Z879⟩,⟨Z1712,(R Z5559 u29 29),Z1712,Z1712⟩,⟨Z2634,Z6646,Z2634,Z2634⟩,⟨Z3376,Z7383,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3761,Z7567,(R u4 Z154 4)⟩,⟨(R Z1124 u94 94),Z4718,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2038,Z5822,Z2038,Z2038⟩,⟨(R u53 Z2760 53),Z6887,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4166,Z7782,(R u68 Z377 68)⟩,⟨(R u121 Z1271 121),Z5190,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u42 Z2254 42),Z6038,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u121 Z2934 121),Z7027,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4388 u29 29),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u91 Z1429 91),(R Z5337 u29 29),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2467,(R Z6362 u94 94),Z2467,Z2467⟩,⟨Z3102,Z7194,Z3102,Z3102⟩⟩,⟨⟨Z916,Z4617,Z916,Z916⟩,⟨Z1794,(R Z5575 u29 29),Z1794,Z1794⟩,⟨Z2669,Z6694,Z2669,Z2669⟩,⟨Z3471,(R Z7434 u94 94),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3585,(R (R Z7482 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u4 Z982 4),Z4646,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1851 68),(R Z5727 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2701,Z6760,Z2701,Z2701⟩⟩,⟨⟨Z175,Z3809,(R (R Z7672 u64 64) u128 128),Z175⟩,⟨Z1155,Z5072,Z1155,Z1155⟩,⟨(R u121 Z2125 121),Z5846,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2821 53),(R Z6929 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u42 Z456 42),Z4230,(R (R Z7817 u64 64) u128 128),(R u42 Z456 42)⟩,⟨Z1322,(R Z5259 u103 103),Z1322,Z1322⟩,⟨(R Z2316 u47 47),Z6134,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u57 (R u42 Z2954 42) 57),Z7083,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4415 u29 29),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5403,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R Z2504 u128 128),(R (R Z6490 u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R Z7271 u64 64) u128 128),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3680,(R (R Z7521 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1023,Z4677,Z1023,Z1023⟩,⟨(R u117 Z1914 117),(R Z5745 u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2725 53),(R (R Z6817 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3862,Z7712,(R u78 Z262 78)⟩,⟨Z1183,(R Z5140 u103 103),Z1183,Z1183⟩,⟨Z2189,Z5864,Z2189,Z2189⟩,⟨(R Z2885 u64 64),Z6953,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4252,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u4 Z560 4)⟩,⟨(R u91 Z1377 91),Z5290,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2348,(R (R Z6230 u64 64) u128 128),Z2348,Z2348⟩,⟨(R u57 Z3013 57),(R (R Z7134 u47 47) u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4534 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R Z5538 u29 29) u103 103),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2600,(R (R (R Z6567 u64 64) u94 94) u128 128),Z2600,Z2600⟩,⟨Z3331,Z7303,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3722,(R (R Z7551 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1087,Z4698,Z1087,Z1087⟩,⟨(R u38 Z1950 38),Z5801,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u117 Z2747 117),Z6870,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3910,(R (R (R Z7753 u64 64) u94 94) u128 128),(R u4 Z346 4)⟩,⟨(R u96 Z1222 96),Z5175,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2235,(R Z5990 u94 94),Z2235,Z2235⟩,⟨(R u57 Z2920 57),(R Z7006 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z599,Z4303,Z599,Z599⟩,⟨Z1410,Z5308,Z1410,Z1410⟩,⟨Z2428,Z6318,Z2428,Z2428⟩,⟨Z3076,(R (R Z7172 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨Z889,Z4593,Z889,Z889⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5563 u29 29),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2646,Z6658,Z2646,Z2646⟩,⟨Z3413,(R Z7392 u47 47),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3776,(R (R Z7587 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R Z1128 u94 94),Z4724,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2047,Z5827,Z2047,Z2047⟩,⟨(R u117 Z2780 117),Z6902,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z387,Z4174,(R (R Z7790 u64 64) u128 128),Z387⟩,⟨(R u121 Z1279 121),Z5201,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2261,Z6074,Z2261,Z2261⟩,⟨(R u121 Z2938 121),(R (R Z7033 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4394 u29 29),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 Z1433 96),(R Z5369 u103 103),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2476 u47 47),Z6394,(R Z2476 u47 47),(R Z2476 u47 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7199 u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z940,Z4624,Z940,Z940⟩,⟨(R Z1814 u103 103),(R Z5579 u29 29),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2675,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2675,Z2675⟩,⟨Z3495,(R (R (R Z7452 u64 64) u94 94) u128 128),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R (R Z7488 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u4 Z989 4),Z4656,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1859 68),(R Z5731 u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2706,Z6785,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z206 65),Z3828,(R (R Z7684 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1162,Z5086,Z1162,Z1162⟩,⟨(R u42 Z2138 42),Z5850,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u117 Z2836 117),Z6934,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z490 u106 106),Z4237,(R Z7827 u47 47),(R Z490 u106 106)⟩,⟨Z1334,(R Z5264 u103 103),Z1334,Z1334⟩,⟨(R Z2321 u47 47),(R Z6158 u47 47),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u121 Z2974 121),Z7091,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z4419 u29 29),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5408,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6502,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7279,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3686,(R (R Z7528 u47 47) u94 94),Z35⟩,⟨(R u117 Z1058 117),Z4681,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u38 Z1929 38),(R Z5749 u103 103),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u53 Z2731 53),Z6832,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u15 Z301 15),Z3873,(R (R Z7726 u64 64) u128 128),(R u15 Z301 15)⟩,⟨Z1198,(R Z5147 u103 103),Z1198,Z1198⟩,⟨(R Z2215 u47 47),Z5869,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z2897,(R (R Z6970 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z566 4),Z4278,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1384 91),Z5295,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u42 (R u38 Z2353 38) 42),Z6270,(R u42 (R u38 Z2353 38) 42),(R u42 (R u38 Z2353 38) 42)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7144 u64 64) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4540 u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),(R Z5551 u29 29),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2607,Z6606,Z2607,Z2607⟩,⟨Z3351,(R (R Z7331 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3735,(R (R Z7556 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1093,Z4703,Z1093,Z1093⟩,⟨Z1996,Z5814,Z1996,Z1996⟩,⟨(R u117 Z2752 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3970,(R (R Z7760 u47 47) u94 94),(R u4 Z353 4)⟩,⟨(R u96 Z1228 96),Z5179,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2239,Z6006,Z2239,Z2239⟩,⟨(R u57 Z2926 57),(R Z7013 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4308,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5312,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R Z2448 u103 103),Z6334,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3088,Z7180,Z3088,Z3088⟩⟩,⟨⟨Z897,Z4605,Z897,Z897⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5567 u29 29),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2660,(R (R Z6672 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3422,(R Z7401 u94 94),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3783,(R (R Z7617 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1132,Z4728,Z1132,Z1132⟩,⟨(R (R Z2077 u102 102) u103 103),Z5831,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u117 Z2786 117),Z6910,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4185,(R (R Z7796 u64 64) u128 128),(R u1 Z398 1)⟩,⟨Z1290,Z5206,Z1290,Z1290⟩,⟨Z2275,(R Z6089 u47 47),Z2275,Z2275⟩,⟨(R u121 Z2942 121),Z7038,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4400 u29 29),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1487,Z5387,Z1487,Z1487⟩,⟨(R Z2480 u64 64),Z6422,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7226 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u91 Z948 91),Z4629,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1818,(R Z5583 u29 29),Z1818,Z1818⟩,⟨Z2683,Z6722,Z2683,Z2683⟩,⟨Z3530,Z7459,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3647,Z7501,(R u65 Z23 65)⟩,⟨(R u68 Z1004 68),Z4665,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1864 68),(R Z5736 u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2713,(R Z6796 u94 94),Z2713,Z2713⟩⟩,⟨⟨(R u65 Z213 65),Z3833,(R Z7693 u94 94),(R u65 Z213 65)⟩,⟨Z1172,(R Z5107 u29 29),Z1172,Z1172⟩,⟨(R u42 Z2151 42),Z5855,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R Z2857 u103 103),Z6941,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u91 Z535 91),Z4243,(R Z7834 u47 47),(R u91 Z535 91)⟩,⟨Z1338,Z5277,Z1338,Z1338⟩,⟨Z2330,Z6170,Z2330,Z2330⟩,⟨(R u121 Z2981 121),(R (R Z7106 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4522 u103 103),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1594,Z5414,Z1594,Z1594⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6526,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R Z3237 u47 47),(R (R Z7289 u64 64) u128 128),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3708,Z7537,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1067 117),Z4685,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u38 Z1937 38),Z5789,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u117 Z2738 117),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3877,(R Z7733 u94 94),(R (R Z332 u79 79) u103 103)⟩,⟨(R Z1208 u32 32),Z5166,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2220,Z5954,Z2220,Z2220⟩,⟨(R Z2906 u128 128),(R Z6995 u94 94),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),Z4286,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1388 91),Z5299,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u42 Z2360 42),Z6286,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u121 Z3039 121),(R (R Z7157 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z864,(R Z4545 u103 103),Z864,Z864⟩,⟨(R u65 Z1698 65),(R Z5555 u29 29),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,(R (R Z6628 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3357,(R (R (R Z7361 u64 64) u94 94) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3756,(R (R Z7560 u64 64) u128 128),(R u4 Z150 4)⟩,⟨Z1103,Z4713,Z1103,Z1103⟩,⟨(R Z2003 u47 47),Z5818,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 (R u38 Z2756 38) 53),(R (R Z6883 u64 64) u128 128),(R u53 (R u38 Z2756 38) 53),(R u53 (R u38 Z2756 38) 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4135 u29 29),(R (R (R (R Z7767 u47 47) u64 64) u94 94) u128 128),(R u68 Z367 68)⟩,⟨(R u57 Z1245 57),Z5183,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u42 Z2243 42),(R (R Z6026 u64 64) u128 128),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u121 Z2930 121),(R (R Z7021 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4377 u29 29) u103 103),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u91 Z1424 91),(R Z5333 u29 29),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2452 u79 79) u103 103),(R (R Z6348 u64 64) u128 128),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3098,(R Z7185 u47 47),Z3098,Z3098⟩⟩,⟨⟨Z911,Z4613,Z911,Z911⟩,⟨Z1787,(R Z5571 u29 29),Z1787,Z1787⟩,⟨Z2665,Z6682,Z2665,Z2665⟩,⟨Z3428,(R Z7420 u47 47),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3789,(R (R Z7632 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1140,Z5057,Z1140,Z1140⟩,⟨(R Z2081 u103 103),Z5835,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u53 Z2807 53),(R (R Z6916 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4200 u29 29),(R (R Z7802 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1296,(R Z5227 u29 29),Z1296,Z1296⟩,⟨Z2287,(R (R Z6100 u64 64) u128 128),Z2287,Z2287⟩,⟨Z2946,(R (R Z7067 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u15 Z707 15),(R Z4406 u29 29),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1498 u94 94),Z5392,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2485,(R (R Z6446 u64 64) u128 128),Z2485,Z2485⟩,⟨(R Z3179 u64 64),(R (R Z7254 u47 47) u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u91 Z958 91),Z4634,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1828 4),(R Z5717 u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2692,(R (R Z6730 u64 64) u128 128),Z2692,Z2692⟩,⟨Z3543,(R (R Z7467 u64 64) u128 128),Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3581,(R Z7476 u47 47),(R u1 Z9 1)⟩,⟨(R u4 Z976 4),Z4642,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1837 4),(R Z5723 u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2698,Z6743,Z2698,Z2698⟩⟩,⟨⟨(R u68 Z172 68),Z3805,(R (R (R Z7651 u64 64) u94 94) u128 128),(R u68 Z172 68)⟩,⟨Z1152,Z5069,Z1152,Z1152⟩,⟨(R u57 Z2095 57),Z5842,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2818 53),Z6926,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4222,(R Z7812 u47 47),(R u65 Z431 65)⟩,⟨Z1312,(R Z5232 u29 29),Z1312,Z1312⟩,⟨Z2293,Z6126,Z2293,Z2293⟩,⟨(R u57 Z2951 57),Z7077,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4412 u29 29),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R (R (R Z1524 u14 14) u29 29) u32 32),Z5400,(R (R (R Z1524 u14 14) u29 29) u32 32),(R (R (R Z1524 u14 14) u29 29) u32 32)⟩,⟨Z2495,Z6474,Z2495,Z2495⟩,⟨(R Z3184 u64 64),(R Z7262 u47 47),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3674,Z7513,(R u65 Z28 65)⟩,⟨(R u68 Z1013 68),Z4673,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1885 53),(R Z5742 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2718,Z6802,Z2718,Z2718⟩⟩,⟨⟨Z228,Z3859,Z7705,Z228⟩,⟨Z1180,(R Z5112 u29 29),Z1180,Z1180⟩,⟨(R u42 Z2160 42),Z5861,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R Z2881 u64 64),Z6948,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4248,(R (R Z7842 u64 64) u128 128),(R u4 Z554 4)⟩,⟨(R u91 Z1372 91),Z5286,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2345,Z6218,Z2345,Z2345⟩,⟨(R u57 Z3002 57),(R (R Z7127 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z4530 u103 103),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u96 Z1649 96),(R (R Z5535 u29 29) u103 103),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2585,(R Z6562 u94 94),Z2585,Z2585⟩,⟨Z3263,Z7299,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z88,Z3718,(R Z7543 u47 47),Z88⟩,⟨Z1081,Z4692,Z1081,Z1081⟩,⟨(R u38 Z1947 38),Z5795,(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R u117 Z2743 117),(R (R Z6862 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3883,(R (R Z7745 u47 47) u94 94),(R u4 Z340 4)⟩,⟨(R u96 Z1217 96),Z5171,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2230,Z5978,Z2230,Z2230⟩,⟨(R Z2911 u128 128),Z7003,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z590 68),Z4296,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1393 91),Z5304,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u78 Z2384 78),Z6302,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R Z3073 u64 64),(R Z7167 u47 47),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z882,(R Z4550 u103 103),Z882,Z882⟩,⟨(R u42 Z1726 42),(R Z5560 u29 29),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2635,(R (R Z6650 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3378,Z7384,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3762,Z7576,(R u4 Z156 4)⟩,⟨Z1125,Z4721,Z1125,Z1125⟩,⟨(R u38 Z2041 38),Z5823,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u53 (R u38 Z2761 38) 53),Z6895,(R u53 (R u38 Z2761 38) 53),(R u53 (R u38 Z2761 38) 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4168,(R Z7784 u47 47),(R u68 Z378 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5191,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u42 Z2256 42),Z6042,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u121 Z2935 121),(R Z7028 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4390 u29 29),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u91 Z1430 91),(R Z5338 u29 29),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2469,Z6370,Z2469,Z2469⟩,⟨(R Z3103 u128 128),Z7196,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z917,Z4620,Z917,Z917⟩,⟨Z1799,(R Z5576 u29 29),Z1799,Z1799⟩,⟨Z2670,(R (R Z6698 u64 64) u128 128),Z2670,Z2670⟩,⟨Z3472,(R Z7441 u47 47),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3586,(R Z7483 u47 47),(R u1 Z15 1)⟩,⟨(R u4 Z984 4),Z4648,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1853 68),(R Z5728 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2703,(R (R Z6763 u64 64) u128 128),Z2703,Z2703⟩⟩,⟨⟨(R u1 Z176 1),Z3823,Z7674,(R u1 Z176 1)⟩,⟨Z1158,(R Z5074 u29 29),Z1158,Z1158⟩,⟨(R u121 Z2126 121),Z5847,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2822 53),(R (R Z6931 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z461 u14 14),Z4232,(R (R Z7822 u64 64) u128 128),(R Z461 u14 14)⟩,⟨Z1328,(R Z5261 u103 103),Z1328,Z1328⟩,⟨(R Z2318 u47 47),Z6140,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u57 Z2955 57),Z7086,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z4416 u29 29),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u96 Z1581 96),Z5404,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2505 u128 128),(R (R Z6492 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨(R (R Z3208 u94 94) u128 128),Z7274,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3682,(R Z7522 u94 94),(R u65 Z32 65)⟩,⟨(R u53 Z1027 53),Z4678,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1917 117),(R Z5746 u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2726 53),Z6827,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3863,(R (R Z7717 u64 64) u128 128),(R u78 Z268 78)⟩,⟨Z1185,(R Z5141 u103 103),Z1185,Z1185⟩,⟨Z2198,Z5865,Z2198,Z2198⟩,⟨Z2891,Z6957,Z2891,Z2891⟩⟩,⟨⟨(R u4 Z561 4),(R Z4258 u29 29),(R (R (R Z7850 u47 47) u64 64) u128 128),(R u4 Z561 4)⟩,⟨(R u91 Z1378 91),Z5291,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u42 Z2349 42),(R (R Z6232 u64 64) u128 128),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u121 Z3026 121),(R Z7135 u94 94),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4536 u103 103),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R Z5539 u29 29) u103 103),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2601,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2601,Z2601⟩,⟨Z3337,(R Z7304 u47 47),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3729,Z7552,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1088,Z4700,Z1088,Z1088⟩,⟨Z1981,Z5809,Z1981,Z1981⟩,⟨(R u117 Z2748 117),(R Z6871 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3954,(R Z7755 u94 94),(R u4 Z347 4)⟩,⟨(R u96 Z1223 96),Z5176,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2236,Z5994,Z2236,Z2236⟩,⟨(R u57 Z2921 57),(R (R Z7008 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4304,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5309,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2430,Z6322,Z2430,Z2430⟩,⟨(R Z3078 u64 64),Z7173,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z890,Z4597,Z890,Z890⟩,⟨(R Z1761 u102 102),(R Z5564 u29 29),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2649,(R Z6662 u47 47),Z2649,Z2649⟩,⟨Z3415,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3778,(R (R Z7594 u47 47) u94 94),(R u68 Z160 68)⟩,⟨Z1129,Z4725,Z1129,Z1129⟩,⟨Z2055,Z5828,Z2055,Z2055⟩,⟨(R u117 Z2781 117),Z6904,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4178,(R Z7791 u47 47),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),Z5202,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2267,Z6078,Z2267,Z2267⟩,⟨(R u121 Z2939 121),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4396 u29 29),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u96 Z1438 96),(R Z5370 u103 103),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R Z2477 u47 47) u64 64),(R (R Z6398 u64 64) u128 128),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7201 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z941 u27 27),Z4625,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1815,(R Z5580 u29 29),Z1815,Z1815⟩,⟨Z2677,(R (R Z6710 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3498,Z7456,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,Z7495,(R u65 Z20 65)⟩,⟨(R u4 Z990 4),Z4657,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1860 68),(R Z5733 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2707,Z6787,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z207 65),Z3829,(R (R (R Z7686 u47 47) u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1163,Z5087,Z1163,Z1163⟩,⟨(R u42 Z2145 42),Z5851,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u117 Z2843 117),Z6937,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z493,Z4238,(R (R Z7829 u64 64) u128 128),Z493⟩,⟨(R Z1335 u94 94),(R Z5265 u103 103),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2322,Z6162,Z2322,Z2322⟩,⟨(R u121 Z2976 121),(R Z7092 u47 47),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z758,(R Z4420 u29 29),Z758,Z758⟩,⟨(R u96 Z1588 96),Z5409,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6506,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R Z3233 u64 64),(R (R Z7282 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3691,(R Z7529 u94 94),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1062 117),Z4682,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u38 Z1931 38),(R Z5750 u103 103),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u53 Z2735 53),Z6833,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z304,Z3874,(R (R Z7729 u64 64) u128 128),Z304⟩,⟨(R Z1203 u32 32),Z5159,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2216,Z5870,Z2216,Z2216⟩,⟨Z2898,Z6976,Z2898,Z2898⟩⟩,⟨⟨(R u68 Z574 68),Z4280,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1385 91),Z5296,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u42 Z2354 42),Z6274,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u121 Z3036 121),Z7146,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4541 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),(R Z5552 u29 29),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2608,Z6622,Z2608,Z2608⟩,⟨Z3352,(R (R Z7342 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3737,Z7557,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1098,Z4704,Z1098,Z1098⟩,⟨(R Z1998 u47 47),Z5815,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2753,(R Z6878 u47 47),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z361 68),Z4122,(R (R (R Z7762 u64 64) u94 94) u128 128),(R u68 Z361 68)⟩,⟨Z1231,Z5180,Z1231,Z1231⟩,⟨Z2240,Z6010,Z2240,Z2240⟩,⟨(R u57 Z2927 57),(R (R Z7015 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4309,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1420 u32 32),(R (R Z5329 u29 29) u103 103),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z6338 u47 47),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3092,Z7182,Z3092,Z3092⟩⟩,⟨⟨Z899,Z4606,Z899,Z899⟩,⟨Z1765,(R Z5568 u29 29),Z1765,Z1765⟩,⟨Z2661,Z6674,Z2661,Z2661⟩,⟨Z3424,(R Z7408 u47 47),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3784,(R (R Z7622 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1134,Z4729,Z1134,Z1134⟩,⟨(R (R Z2078 u102 102) u103 103),Z5832,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u117 Z2788 117),Z6911,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4186,Z7797,(R u65 Z415 65)⟩,⟨Z1291,Z5207,Z1291,Z1291⟩,⟨Z2276,(R Z6092 u47 47),Z2276,Z2276⟩,⟨(R u121 Z2943 121),Z7048,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4402 u29 29),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R Z1495 u94 94),Z5388,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2481,Z6426,Z2481,Z2481⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7237 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u91 Z952 91),Z4630,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1822 4),(R Z5584 u29 29),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2684,Z6725,Z2684,Z2684⟩,⟨Z3531,(R (R Z7460 u64 64) u128 128),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,(R Z7502 u94 94),(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),Z4667,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1865,(R Z5737 u103 103),Z1865,Z1865⟩,⟨Z2714,Z6797,Z2714,Z2714⟩⟩,⟨⟨(R u65 Z214 65),Z3835,(R (R Z7694 u47 47) u94 94),(R u65 Z214 65)⟩,⟨Z1176,(R Z5108 u29 29),Z1176,Z1176⟩,⟨(R u42 Z2154 42),Z5856,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z2859,Z6942,Z2859,Z2859⟩⟩,⟨⟨(R Z541 u79 79),Z4244,(R (R Z7836 u64 64) u128 128),(R Z541 u79 79)⟩,⟨(R Z1339 u94 94),Z5279,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2334,Z6174,Z2334,Z2334⟩,⟨(R Z2998 u106 106),(R Z7108 u94 94),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4524 u103 103),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u91 Z1597 91),Z5415,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2560,(R (R Z6530 u64 64) u128 128),Z2560,Z2560⟩,⟨Z3257,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3710,(R (R Z7538 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1069 117),Z4686,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u38 Z1939 38),Z5790,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u117 Z2739 117),(R Z6853 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3878,(R (R Z7738 u47 47) u94 94),(R (R Z333 u79 79) u103 103)⟩,⟨(R u96 Z1210 96),Z5167,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2221,Z5962,Z2221,Z2221⟩,⟨(R Z2907 u128 128),(R Z6997 u94 94),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z583 68),Z4288,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1389 91),Z5300,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u38 Z2362 38),(R (R Z6290 u64 64) u128 128),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7159,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z869,(R Z4546 u103 103),Z869,Z869⟩,⟨(R u65 Z1700 65),(R Z5556 u29 29),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z6634,Z2613,Z2613⟩,⟨Z3359,Z7365,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3758,(R Z7561 u47 47),(R u4 Z151 4)⟩,⟨Z1114,Z4714,Z1114,Z1114⟩,⟨Z2030,Z5819,Z2030,Z2030⟩,⟨(R u53 Z2757 53),Z6884,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4145 u103 103),(R (R (R Z7768 u64 64) u94 94) u128 128),(R u68 Z371 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5184,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u42 Z2245 42),(R (R Z6028 u64 64) u128 128),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u121 Z2931 121),Z7022,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z4380 u29 29) u103 103),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5334 u29 29),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6350,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R Z3099 u128 128),(R (R Z7187 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z913,Z4614,Z913,Z913⟩,⟨Z1788,(R Z5572 u29 29),Z1788,Z1788⟩,⟨Z2666,(R (R Z6686 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3430,(R (R Z7422 u64 64) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3791,Z7641,(R u68 Z168 68)⟩,⟨Z1141,(R Z5059 u29 29),Z1141,Z1141⟩,⟨(R Z2082 u102 102),Z5836,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u53 Z2808 53),Z6917,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4209 u103 103),Z7804,(R u65 Z424 65)⟩,⟨Z1299,(R Z5228 u29 29),Z1299,Z1299⟩,⟨(R Z2289 u106 106),Z6102,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z2947 57),Z7068,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4407 u29 29),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1499,Z5393,Z1499,Z1499⟩,⟨Z2487,(R (R Z6448 u64 64) u128 128),Z2487,Z2487⟩,⟨(R Z3180 u64 64),(R (R (R Z7256 u64 64) u94 94) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u91 Z961 91),Z4637,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1831 4),(R Z5719 u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2693,Z6734,Z2693,Z2693⟩,⟨Z3546,Z7470,Z3546,Z3546⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34121 ok34121)
