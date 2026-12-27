import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s16533 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112158239801420) (lf 90117) (lf 90117)) (lf 8707709974640019669132) (lf 6912794663) (lf 95666571755566)) (node (node (lf 11476770955) (lf 1022431474152505358) (lf 11476770955) (lf 11476770955)) (lf 1515577) (lf 679987) (lf 98964099989532)) (node (node (lf 10256632912558071889926) (lf 972881979761164350) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 125907840311491) (lf 3162391) (lf 94566053789740)) (node (node (lf 55528894341157) (lf 7969822186842263846938) (lf 55528894341157) (lf 55528894341157)) (lf 6510223437) (lf 3490139) (lf 1035926878798266420))) (node (node (node (lf 1335435) (lf 125351037190228) (lf 1335435) (lf 1335435)) (lf 8781505959783715651726) (lf 1007727) (lf 102263507845178)) (node (node (lf 1171471) (lf 1022425977131155478) (lf 1171471) (lf 1171471)) (lf 94905178124557991190806554) (lf 2007269) (lf 102262634922012)) (node (node (lf 10268893333) (lf 855787292689154060) (lf 10268893333) (lf 10268893333)) (lf 598087) (lf 3440941) (lf 8412553062806469427246)) (node (node (lf 88859811120682653817520134) (lf 855787294031331360) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 12544308436063486623764) (lf 3285391) (lf 125351037157430))) (node (node (node (lf 581639) (lf 8456454230) (lf 581639) (lf 581639)) (lf 3959840787) (lf 1663147) (lf 125353386082394)) (node (node (lf 5436219409) (lf 1022435873407041568) (lf 5436219409) (lf 5436219409)) (lf 1564735) (lf 1007707) (lf 6443188252)) (node (node (lf 12550627467) (lf 855787292823371790) (lf 12550627467) (lf 12550627467)) (lf 1679563) (lf 3522875) (lf 95665565417518)) (node (node (lf 11879653541) (lf 7969849215037097885734) (lf 11879653541) (lf 11879653541)) (lf 103971162662587912732344344) (lf 3187075) (lf 918836584336949306))) (node (node (node (lf 1253509) (lf 8456700000) (lf 1253509) (lf 1253509)) (lf 6936804533563976614036) (lf 1040495) (lf 94566053412892)) (node (node (lf 14161191059) (lf 124807187660848) (lf 14161191059) (lf 14161191059)) (lf 1548465) (lf 3293449) (lf 810742499382820908)) (node (node (lf 1564827) (lf 846764700942467094) (lf 1564827) (lf 1564827)) (lf 130305886822541) (lf 3342673) (lf 98962086985780)) (node (lf 6862972516324592599178) (lf 193520556769312) (lf 9060384796) (lf 102262635184186)))) (node (node (node (node (lf 548871) (lf 1026932871938179148) (lf 548871) (lf 548871)) (lf 26941189316623) (lf 1108016365720846502) (lf 98965106982964)) (node (node (lf 11476885643) (lf 1022413882368851988) (lf 11476885643) (lf 11476885643)) (lf 66524279119897) (lf 2007219) (lf 5771804700)) (node (node (lf 83573018345606) (lf 1022435875957178438) (lf 83573018345606) (lf 83573018345606)) (lf 1026930679425286276) (lf 3293463) (lf 1026915281496997932)) (node (node (lf 88255274414894044227608580) (lf 972880883940524058) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 14027432137) (lf 3408225) (lf 102260621656118))) (node (node (node (lf 7158066364012550996100) (lf 125351037239380) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 3288719405) (lf 811051) (lf 9060401236)) (node (node (lf 1215997189164187654) (lf 1022418280818081818) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 846779546229620890) (lf 8523817079) (lf 112158239719452)) (node (node (lf 10805780629) (lf 120958896668684) (lf 10805780629) (lf 10805780629)) (lf 5973352521) (lf 3391797) (lf 918829987267182638)) (node (node (lf 1035923583015338118) (lf 990896382364074016) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 48934106488855) (lf 3482023) (lf 6443188278))) (node (node (node (lf 1630343) (lf 126451891093590) (lf 1630343) (lf 1630343)) (lf 12550824099) (lf 892973) (lf 9060679776)) (node (node (lf 14026940559) (lf 124807187562532) (lf 14026940559) (lf 14026940559)) (lf 69823216672815) (lf 134156258083004) (lf 125351037239324)) (node (node (lf 15944730714125) (lf 846764700808249364) (lf 15944730714125) (lf 15944730714125)) (lf 44535388872717) (lf 3195205) (lf 98962489393204)) (node (node (lf 1400875) (lf 891816092124102704) (lf 1400875) (lf 1400875)) (lf 1777816) (lf 3383707) (lf 102260621869114))) (node (node (node (lf 1384593) (lf 1022398488668962828) (lf 1384593) (lf 1384593)) (lf 9002857885867424645268) (lf 16040911023) (lf 95663149137948)) (node (node (lf 14161240211) (lf 103366441852984) (lf 14161240211) (lf 14161240211)) (lf 1515681) (lf 3260685) (lf 837764094328520748)) (node (node (lf 1318945) (lf 846777895082197014) (lf 1318945) (lf 1318945)) (lf 14027415751) (lf 3473749) (lf 1026919677798563892)) (node (lf 11068532859376786292772) (lf 1876195) (lf 125351036682247) (lf 102262635233338)))) (node (node (node (node (lf 548899) (lf 112158642733132) (lf 548899) (lf 548899)) (lf 91277957943850287122169870) (lf 991335) (lf 98964973010996)) (node (node (lf 80999653353768227677749252) (lf 103364026130452) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 11511308765289616048152) (lf 1728691) (lf 8053506076)) (node (node (lf 3825410071) (lf 124809335472216) (lf 3825410071) (lf 3825410071)) (lf 12027736542807803314182) (lf 3211553) (lf 95663149203502)) (node (node (lf 6641602578041397330052) (lf 990906277566218266) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 6107603027) (lf 3457381) (lf 112155823800374))) (node (node (node (lf 565253) (lf 125352379449428) (lf 565253) (lf 565253)) (lf 11879686313) (lf 1941731) (lf 8926462036)) (node (node (lf 1140973581) (lf 1022407286104293408) (lf 1140973581) (lf 1140973581)) (lf 1548475) (lf 8523800663) (lf 125351037141020)) (node (node (lf 14563942553) (lf 7969669057857863204878) (lf 14563942553) (lf 14563942553)) (lf 14027399367) (lf 3178809) (lf 1026916379263664174)) (node (node (lf 335911) (lf 972880884611612708) (lf 335911) (lf 335911)) (lf 53332287348821) (lf 3506547) (lf 8053850166))) (node (node (node (lf 335897) (lf 8456503386) (lf 335897) (lf 335897)) (lf 31339638464533) (lf 1941733) (lf 125353252077668)) (node (node (lf 14027071633) (lf 1022418281623388198) (lf 14027071633) (lf 14027071633)) (lf 12819325103) (lf 1720444884832075838) (lf 125352379449372)) (node (node (lf 1319067) (lf 846777894947979284) (lf 1319067) (lf 1319067)) (lf 121509793849541) (lf 3211591) (lf 837768492509249588)) (node (node (lf 11745468587) (lf 855787295641944120) (lf 11745468587) (lf 11745468587)) (lf 50033349713947) (lf 3506559) (lf 102262635135034))) (node (node (node (lf 1646761) (lf 1022408384273760268) (lf 1646761) (lf 1646761)) (lf 34638441930791) (lf 1657385143260282928) (lf 95665565057052)) (node (node (lf 83417800140907063963435012) (lf 1022431476971077688) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 13356277955) (lf 3244303) (lf 94564040474668)) (node (node (lf 10625756950164750401552) (lf 936852086653059094) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 1712271) (lf 3408215) (lf 1026919677798596660)) (node (lf 95119232770189) (lf 1876069) (lf 8053293063) (lf 1026922978078392378)))) (node (node (node (node (lf 1138823) (lf 126450683002964) (lf 1138823) (lf 1138823)) (lf 131403384938639) (lf 991273) (lf 8926462006)) (node (node (lf 918813498284261508) (lf 1022435872601735188) (lf 918813498284261508) (lf 918813498284261508)) (lf 11585104751532957909034) (lf 8121131061) (lf 102260353220636)) (node (node (lf 5972893717) (lf 6493992581253686394892) (lf 5972893717) (lf 5972893717)) (lf 1035937878814244998) (lf 3260709) (lf 837765193840148526)) (node (node (lf 1368103) (lf 7674638256163890004000) (lf 1368103) (lf 1368103)) (lf 48933972254741) (lf 3309929) (lf 6443139126))) (node (node (node (lf 1613957) (lf 6443188310) (lf 1613957) (lf 1613957)) (lf 3691421747) (lf 1958091) (lf 8053768197)) (node (node (lf 2214731789) (lf 124807187529760) (lf 2214731789) (lf 2214731789)) (lf 12685058221) (lf 8121131097) (lf 6443155484)) (node (node (lf 50029725442067) (lf 7674566188674247294990) (lf 50029725442067) (lf 50029725442067)) (lf 14564335817) (lf 3391803) (lf 95663954772014)) (node (node (lf 466985) (lf 846777896155938854) (lf 466985) (lf 466985)) (lf 53332287348761) (lf 3408249) (lf 126451891093558))) (node (node (node (lf 1253511) (lf 1035953265466703968) (lf 1253511) (lf 1253511)) (lf 11363716796102272647188) (lf 1941677) (lf 9060728952)) (node (node (lf 1812127763) (lf 1022431475763118118) (lf 1812127763) (lf 1812127763)) (lf 1564849) (lf 3178761) (lf 783720899605282860)) (node (node (lf 12819112079) (lf 972880883537870868) (lf 12819112079) (lf 12819112079)) (lf 114912724033677) (lf 3375437) (lf 918833285802065972)) (node (node (lf 12550791339) (lf 972881985733853246) (lf 12550791339) (lf 12550791339)) (lf 12765696388194831515674) (lf 102263641554972) (lf 1035930175722405946))) (node (node (node (lf 1812045835) (lf 1022431474018287628) (lf 1812045835) (lf 1812045835)) (lf 65424767508503) (lf 974947) (lf 98961684070428)) (node (node (lf 810731505810817156) (lf 124808529936464) (lf 810731505810817156) (lf 810731505810817156)) (lf 97926090784102505085681668) (lf 3195157) (lf 94564040491052)) (node (node (lf 11208532131) (lf 7674638252865355120666) (lf 11208532131) (lf 11208532131)) (lf 16040648847) (lf 3359067) (lf 98964100350004)) (node (lf 130303739076749) (lf 1099008066820260004) (lf 94567060471852) (lf 1026932871938080844))))) (node (node (node (node (node (lf 548869) (lf 112158642454604) (lf 548869) (lf 548869)) (lf 8707709976289488437388) (lf 108203214782563297027211302) (lf 95666572099630)) (node (node (lf 13624254603) (lf 1022435872199081998) (lf 13624254603) (lf 13624254603)) (lf 66524279136309) (lf 111830139851395718072385586) (lf 102258474139676)) (node (node (lf 10256777027746147745798) (lf 1022435875822960708) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 125907840344261) (lf 3211543) (lf 1026915279752134700)) (node (node (lf 88253503491431971867082756) (lf 855787293628678170) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 6510223433) (lf 3539291) (lf 98964503199796))) (node (node (node (lf 1597579) (lf 126450683035732) (lf 1597579) (lf 1597579)) (lf 8781505959783715618958) (lf 909387) (lf 102263507894330)) (node (node (lf 1215980696489771014) (lf 1022431474689376278) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 855787295844221098) (lf 2007221) (lf 102263037575196)) (node (node (lf 10805780631) (lf 882808890453426188) (lf 10805780631) (lf 10805780631)) (lf 5436416069) (lf 3457325) (lf 837765196256067630)) (node (node (lf 783718705347707014) (lf 936852087324147744) (lf 783718705347707014) (lf 783718705347707014)) (lf 102762974708232082422267924) (lf 3375473) (lf 126450683002934))) (node (node (node (lf 1171591) (lf 8456503382) (lf 1171591) (lf 1171591)) (lf 12550840499) (lf 1071986468854513834) (lf 8926462042)) (node (node (lf 9731956877) (lf 124809335013408) (lf 9731956877) (lf 9731956877)) (lf 34638576148527) (lf 1007675) (lf 125351037190172)) (node (node (lf 102264984453258) (lf 936852086116188174) (lf 102264984453258) (lf 102264984453258)) (lf 13758980291) (lf 3350935) (lf 1026916379263762478)) (node (node (lf 12416524453) (lf 846777896827027504) (lf 12416524453) (lf 12416524453)) (lf 103972048106303450790821912) (lf 3219847) (lf 918836586618650682))) (node (node (node (lf 1384581) (lf 1035953267077333092) (lf 1384581) (lf 1384581)) (lf 9002857885867424759972) (lf 909359) (lf 95661135872028)) (node (node (lf 10403111059) (lf 103365905178672) (lf 10403111059) (lf 10403111059)) (lf 1548449) (lf 3326217) (lf 94563637575724)) (node (node (lf 1237135) (lf 7969714098252183502870) (lf 1237135) (lf 1237135)) (lf 130306960629901) (lf 3375445) (lf 98964100251700)) (node (lf 1417261) (lf 193520556703776) (lf 9060401180) (lf 102263037837370)))) (node (node (node (node (lf 155659) (lf 112158239883340) (lf 155659) (lf 155659)) (lf 34637904994319) (lf 1071983720075411622) (lf 1026919680013271092)) (node (node (lf 13624369291) (lf 1022418280415428628) (lf 13624369291) (lf 13624369291)) (lf 11511025036863824265240) (lf 2023635) (lf 6040240156)) (node (node (lf 1253401) (lf 1022435876628267088) (lf 1253401) (lf 1253401)) (lf 1026932878448541828) (lf 3326231) (lf 94566456688684)) (node (node (lf 125906229436579) (lf 120958896783386) (lf 125906229436579) (lf 125906229436579)) (lf 14027432081) (lf 3440993) (lf 102261024309302))) (node (node (node (lf 106501) (lf 8053850196) (lf 106501) (lf 106501)) (lf 3288719401) (lf 614443) (lf 8926216276)) (node (node (lf 1171595) (lf 124807187480602) (lf 1171595) (lf 1171595)) (lf 855786745484361882) (lf 8121147479) (lf 5772050460)) (node (node (lf 12416393365) (lf 990906276626694156) (lf 12416393365) (lf 12416393365)) (lf 663625) (lf 3424565) (lf 918829987535618094)) (node (node (lf 1384489) (lf 990906277968871456) (lf 1384489) (lf 1384489)) (lf 12618104419557713788998) (lf 3359091) (lf 125351037190198))) (node (node (node (lf 204817) (lf 8456699990) (lf 204817) (lf 204817)) (lf 12550824083) (lf 7315693645) (lf 8926511200)) (node (node (lf 10805715085) (lf 1022431475628900388) (lf 10805715085) (lf 10805715085)) (lf 12819325103) (lf 1720444884832141422) (lf 8053850140)) (node (node (lf 18143888187405) (lf 6493992585651732906004) (lf 18143888187405) (lf 18143888187405)) (lf 12249124497688531386436) (lf 3260741) (lf 98964502659124)) (node (node (lf 3154485291) (lf 936852088397889584) (lf 3154485291) (lf 3154485291)) (lf 14564262040) (lf 3408255) (lf 102261024522298))) (node (node (node (lf 1646737) (lf 1022399588180606988) (lf 1646737) (lf 1646737)) (lf 34638441930803) (lf 1958063) (lf 95663551791132)) (node (node (lf 7748434236364146507923) (lf 124807187726392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1450145) (lf 3326221) (lf 837764097147093036)) (node (node (lf 53328528777241) (lf 7969822184643240591382) (lf 53328528777241) (lf 53328528777241)) (lf 1712327) (lf 3490133) (lf 98964100268084)) (node (lf 11068532859376786292748) (lf 1892579) (lf 125353386082332) (lf 102263037886522)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6040502356) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 91277957943849737030778894) (lf 991333) (lf 98964502642695)) (node (node (lf 81000833945388945089052676) (lf 1022424877485293588) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 12416622761) (lf 1108019663920054450) (lf 8456159260)) (node (node (lf 5972893719) (lf 846758103201513484) (lf 5972893719) (lf 5972893719)) (lf 98531217821732469624815622) (lf 3244321) (lf 95663551856686)) (node (node (lf 8412490009117514285188) (lf 6493992592248802672672) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 6107619411) (lf 3506533) (lf 112158239719478))) (node (node (node (lf 1155205) (lf 125352782102612) (lf 1155205) (lf 1155205)) (lf 11879686289) (lf 1941707) (lf 9060679764)) (node (node (lf 2214731791) (lf 1022408385615937568) (lf 2214731791) (lf 2214731791)) (lf 103916399665325) (lf 8523800631) (lf 8053751836)) (node (node (lf 14564139161) (lf 7674539167076483022862) (lf 14564139161) (lf 14564139161)) (lf 14564270279) (lf 3277113) (lf 95665565368366)) (node (node (lf 335909) (lf 7674701308757696561188) (lf 335909) (lf 335909)) (lf 66526426882133) (lf 3539315) (lf 8456503350))) (node (node (node (lf 598057) (lf 125352379449434) (lf 598057) (lf 598057)) (lf 11363716797751741530148) (lf 15906676941) (lf 126452763656294)) (node (node (lf 1204243) (lf 124807187578918) (lf 1204243) (lf 1204243)) (lf 1564861) (lf 3195139) (lf 125352782102556)) (node (node (lf 10805764239) (lf 990893083023835156) (lf 10805764239) (lf 10805764239)) (lf 112713566560397) (lf 3227975) (lf 837768493180338228)) (node (node (lf 12550774955) (lf 936852088934760504) (lf 12550774955) (lf 12550774955)) (lf 1558312547387064394) (lf 3539327) (lf 102263037788218))) (node (node (node (lf 7379454317793767374980) (lf 1022418279878557708) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 34638441930775) (lf 958563) (lf 95665967710236)) (node (node (lf 83418980732527781374738436) (lf 972878681226281016) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8338874188302428700867) (lf 3260687) (lf 1026915279752036396)) (node (node (lf 1297089471455625232) (lf 972880883672088598) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 13624729743) (lf 3424599) (lf 98964100300852)) (node (lf 103915728511141) (lf 6778560549) (lf 9060679708) (lf 1035930176930496570)))) (node (node (node (node (lf 1204359) (lf 8053768276) (lf 1204359) (lf 1204359)) (lf 7010555477762724118670) (lf 13282196221107966115880) (lf 8926511158)) (node (node (lf 7527046280383705464964) (lf 1022405086409916438) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 11585104751532957909018) (lf 7852564565) (lf 102260621656092)) (node (node (lf 3825475609) (lf 846766899294666764) (lf 3825475609) (lf 3825475609)) (lf 1646665) (lf 3309861) (lf 837765193974366254)) (node (node (lf 30239724216359) (lf 846777895753285664) (lf 30239724216359) (lf 30239724216359)) (lf 64327403610133) (lf 3391851) (lf 8456405046))) (node (node (node (lf 122887) (lf 125351037190230) (lf 122887) (lf 122887)) (lf 3959857203) (lf 1958059) (lf 9060679766)) (node (node (lf 5435957261) (lf 1022421579755667488) (lf 5435957261) (lf 5435957261)) (lf 1548469) (lf 8120901689) (lf 125351037157404)) (node (node (lf 50031738724379) (lf 846767998940528654) (lf 50031738724379) (lf 50031738724379)) (lf 972891882211819716) (lf 3440955) (lf 95665565384750)) (node (node (lf 11342766245) (lf 855787294433984550) (lf 11342766245) (lf 11342766245)) (lf 66526963769429) (lf 3424633) (lf 126452293746742))) (node (node (node (lf 1384583) (lf 125352379449440) (lf 1384583) (lf 1384583)) (lf 101716973625493) (lf 15906480301) (lf 94561624227868)) (node (node (lf 10134659219) (lf 1022435873809694758) (lf 10134659219) (lf 10134659219)) (lf 1564833) (lf 3211529) (lf 810742496564248620)) (node (node (lf 1319055) (lf 120958896734228) (lf 1319055) (lf 1319055)) (lf 121510062301325) (lf 3457357) (lf 918833286070501428)) (node (node (lf 11745452171) (lf 120960776110168) (lf 11745452171) (lf 11745452171)) (lf 1810636) (lf 5637373957) (lf 102262635151418))) (node (node (node (lf 1812062219) (lf 1022435872064864268) (lf 1812062219) (lf 1812062219)) (lf 34638307581975) (lf 974931) (lf 98962086723612)) (node (node (lf 98966046916740) (lf 118759873077336) (lf 98966046916740) (lf 98966046916740)) (lf 97926681079912863791333380) (lf 3227925) (lf 94566053756972)) (node (node (lf 11476967587) (lf 7969786158045244817434) (lf 11476967587) (lf 11476967587)) (lf 1958031) (lf 3391835) (lf 98964503003188)) (node (lf 6936768500368374268044) (lf 1099004218327990436) (lf 1026915281966759980) (lf 1035940071327039564))))) (node (node (node (node (node (lf 90119) (lf 112158239834188) (lf 90119) (lf 90119)) (lf 1433647) (lf 135805189808295) (lf 1026916381478387758)) (node (node (lf 10403045515) (lf 1022405086275698708) (lf 10403045515) (lf 10403045515)) (lf 66524279136297) (lf 2023669) (lf 112155286749212)) (node (node (lf 84023517546404981246148614) (lf 124809335308356) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 918844288368394372) (lf 3227927) (lf 94566053838892)) (node (node (lf 88255274378863047984037892) (lf 882808891392950298) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 6510223377) (lf 3318163) (lf 918836583665713206))) (node (node (node (lf 1335443) (lf 8053801044) (lf 1335443) (lf 1335443)) (lf 8781505959233624260750) (lf 909355) (lf 112158239719429)) (node (node (lf 9961448974183116652550) (lf 1022435872735952918) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 855787295844221082) (lf 16443547829) (lf 112155823800348)) (node (node (lf 12416393367) (lf 936852085981970444) (lf 12416393367) (lf 12416393367)) (lf 5973286981) (lf 3457327) (lf 837765196658720814)) (node (node (lf 8486285992611741450374) (lf 972880884343177248) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12544308434414017740820) (lf 3408241) (lf 8053768246))) (node (node (node (lf 1237127) (lf 125352379449430) (lf 1237127) (lf 1237127)) (lf 12148170915) (lf 893029) (lf 9060679770)) (node (node (lf 10805715087) (lf 1022408385884373028) (lf 10805715087) (lf 10805715087)) (lf 69823216705591) (lf 2007261) (lf 8053800988)) (node (node (lf 18143888236565) (lf 972880883135217678) (lf 18143888236565) (lf 18143888236565)) (lf 13758980235) (lf 3547567) (lf 95665565466670)) (node (node (lf 12416589993) (lf 855787295105073200) (lf 12416589993) (lf 12416589993)) (lf 103972048137830297584074776) (lf 3416479) (lf 918836587021303866))) (node (node (node (lf 1646725) (lf 125352782266468) (lf 1646725) (lf 1646725)) (lf 9002857885867424759956) (lf 8523735087) (lf 837765192095219740)) (node (node (lf 12013723795) (lf 1022435874480783408) (lf 12013723795) (lf 12013723795)) (lf 12416589985) (lf 3195149) (lf 94566053494828)) (node (node (lf 1564815) (lf 846767999477399574) (lf 1564815) (lf 1564815)) (lf 8707800064226900869260) (lf 3391829) (lf 98964502904884)) (node (lf 26941055131661) (lf 827491) (lf 9060433948) (lf 1026922976333529146)))) (node (node (node (node (lf 548875) (lf 1026932873280389196) (lf 548875) (lf 548875)) (lf 34637770711055) (lf 843877) (lf 98964972961844)) (node (node (lf 1155085) (lf 103364025933844) (lf 1155085) (lf 1155085)) (lf 94300641405253634983526424) (lf 2023603) (lf 6442893340)) (node (node (lf 1677910037) (lf 124809335406672) (lf 1677910037) (lf 1677910037)) (lf 1630279) (lf 3391773) (lf 810743596210094126)) (node (node (lf 99517413531813) (lf 7674728324857902694426) (lf 99517413531813) (lf 99517413531813)) (lf 114912656949392) (lf 3490145) (lf 1026922976333217846))) (node (node (node (lf 172037) (lf 8456503380) (lf 172037) (lf 172037)) (lf 3288719377) (lf 109412288176133264657432618) (lf 9060434004)) (node (node (lf 1433743) (lf 1022431474957811738) (lf 1433743) (lf 1433743)) (lf 12685107381) (lf 8121147447) (lf 6040485916)) (node (node (lf 14563877013) (lf 990910674673270796) (lf 14563877013) (lf 14563877013)) (lf 729161) (lf 3522869) (lf 95663283666990)) (node (node (lf 2751782949) (lf 846773497975144484) (lf 2751782949) (lf 2751782949)) (lf 12618104419557713788950) (lf 3391859) (lf 8053801014))) (node (node (node (lf 335889) (lf 125351037239386) (lf 335889) (lf 335889)) (lf 1482805) (lf 7315693613) (lf 9060728928)) (node (node (lf 11879456909) (lf 1022435873675477028) (lf 11879456909) (lf 11879456909)) (lf 1564859) (lf 14093884496544902529086) (lf 8456503324)) (node (node (lf 10477894764999764770828) (lf 846766899831537684) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 12249124497688531386380) (lf 3342661) (lf 7527109350565335220276)) (node (node (lf 3959791659) (lf 972880885416919088) (lf 3959791659) (lf 3959791659)) (lf 14564262040) (lf 3441023) (lf 1026922976333430842))) (node (node (node (lf 1384601) (lf 1022405085738827788) (lf 1384601) (lf 1384601)) (lf 31339772796967) (lf 7449747505) (lf 95663954444316)) (node (node (lf 1220629) (lf 1022421581366280248) (lf 1220629) (lf 1220629)) (lf 855787295642878112) (lf 3162383) (lf 918828890037256236)) (node (node (lf 53328528777233) (lf 855787293360242710) (lf 53328528777233) (lf 53328528777233)) (lf 14027382927) (lf 3539285) (lf 98964502921268)) (node (lf 11068532857727317475340) (lf 1859779) (lf 8053293061) (lf 8486529196882861523002)))) (node (node (node (node (lf 1138821) (lf 6443155540) (lf 1138821) (lf 1138821)) (lf 97318524477583) (lf 827433) (lf 98965107228724)) (node (node (lf 81000834017453136398098436) (lf 1022425976996937748) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (lf 12416622745) (lf 8121131109) (lf 918836583665713180)) (node (node (lf 2214797333) (lf 846761401736445964) (lf 2214797333) (lf 2214797333)) (lf 12027736550504451858438) (lf 3277089) (lf 95665565122606)) (node (node (lf 8412526037914533249156) (lf 846768000148488224) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14161559698) (lf 3408231) (lf 112158642372662))) (node (node (node (lf 1220741) (lf 126451891093588) (lf 1220741) (lf 1220741)) (lf 797232803100295312) (lf 1941675) (lf 8926511188)) (node (node (lf 3288473615) (lf 1022413883174158368) (lf 3288473615) (lf 3288473615)) (lf 12685107381) (lf 7986667575) (lf 8456405020)) (node (node (lf 7969822190145161576596) (lf 6493974567954688507918) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 14027399365) (lf 3309881) (lf 95665968021550)) (node (node (lf 3825606697) (lf 990906278237306916) (lf 3825606697) (lf 3825606697)) (lf 53332287348809) (lf 3252619) (lf 125352379449398))) (node (node (node (lf 79791760605869320014184452) (lf 125352782102618) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 11363716797751741530132) (lf 15906676909) (lf 126452897923174)) (node (node (lf 1543675923) (lf 1022421580158320678) (lf 1543675923) (lf 1543675923)) (lf 12819308705) (lf 3416479) (lf 126451891093532)) (node (node (lf 12819112087) (lf 855787293226024980) (lf 12819112087) (lf 12819112087)) (lf 121509793849485) (lf 3260743) (lf 837768494790950964)) (node (node (lf 11611234443) (lf 972880885953790008) (lf 11611234443) (lf 11611234443)) (lf 1558312547387064346) (lf 9060139036) (lf 102260621885498))) (node (node (node (lf 1138699) (lf 124807187365900) (lf 1138699) (lf 1138699)) (lf 65425170178103) (lf 958547) (lf 98959670804508)) (node (node (lf 83418980840614172431630340) (lf 1022435875017654328) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 1613893) (lf 3326223) (lf 94566053740588)) (node (node (lf 10625756950164750401552) (lf 846764701210902554) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 1663119) (lf 3211609) (lf 98964502954036)) (node (lf 97318390243469) (lf 107598678076771388835266596) (lf 8926511132) (lf 1035930177333149754)))) (node (node (node (node (lf 1597575) (lf 8456421460) (lf 1597575) (lf 1597575)) (lf 8781505959783715651750) (lf 893003) (lf 9060728886)) (node (node (lf 918828891447050372) (lf 1022418280549646358) (lf 918828891447050372) (lf 918828891447050372)) (lf 11585104751532957843482) (lf 7852564533) (lf 102261024309276)) (node (node (lf 5972959257) (lf 846773496364531724) (lf 5972959257) (lf 5972959257)) (lf 5436416071) (lf 3227943) (lf 837765194242801710)) (node (node (lf 56628540203047) (lf 7969822190140798730272) (lf 56628540203047) (lf 56628540203047)) (lf 12544308436063486623812) (lf 3457387) (lf 6040502326))) (node (node (node (lf 188423) (lf 126450683035734) (lf 188423) (lf 188423)) (lf 3557187603) (lf 1859787) (lf 9060483162)) (node (node (lf 3288604689) (lf 1022425977802244128) (lf 3288604689) (lf 3288604689)) (lf 1548461) (lf 13872496543863466033208) (lf 8053768220)) (node (node (lf 50031738707987) (lf 846773496498749454) (lf 50031738707987) (lf 50031738707987)) (lf 6107537483) (lf 3473723) (lf 95665968037934)) (node (node (lf 11879653543) (lf 936852087726800934) (lf 11879653543) (lf 11879653543)) (lf 53332287332377) (lf 3449251) (lf 8456699958))) (node (node (node (lf 1646727) (lf 125352782102624) (lf 1646727) (lf 1646727)) (lf 134702591025301) (lf 1957999) (lf 94563637493788)) (node (node (lf 10403094675) (lf 1022418282294476848) (lf 10403094675) (lf 10403094675)) (lf 12685090977) (lf 3227913) (lf 810742496698466348)) (node (node (lf 1564833) (lf 990906277163565076) (lf 1564833) (lf 1564833)) (lf 130306155323533) (lf 3490125) (lf 918833288486420532)) (node (lf 12550758563) (lf 53332287299617) (lf 8926167068) (lf 102263037804602))) (node (node (node (lf 9597722763) (lf 1022405085873045518) (lf 9597722763) (lf 9597722763)) (lf 93696104730989123407855654) (lf 811091) (lf 1026919677798285340)) (node (node (lf 98966248267908) (lf 124809066807384) (lf 98966248267908) (lf 98966248267908)) (lf 97926681115941660810297348) (lf 3277077) (lf 94566456410156)) (node (node (lf 12013887651) (lf 846777895350632474) (lf 12013887651) (lf 12013887651)) (lf 1071971074081079438) (lf 3440987) (lf 1026919679140855860)) (node (lf 8707709976289488486564) (lf 9003074083391570215076) (lf 94566926450732) (lf 112158239785036))))) (node (node (node (node (node (lf 155655) (lf 112158642487372) (lf 155655) (lf 155655)) (lf 34637904994343) (lf 1108016365720846534) (lf 95666438078510)) (node (node (lf 13624270987) (lf 1022408384810631188) (lf 13624270987) (lf 13624270987)) (lf 66524279136281) (lf 2007267) (lf 5637586972)) (node (node (lf 10256777044238822162438) (lf 1022431477910601798) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 8412634141899923931268) (lf 3277079) (lf 1026915281094344748)) (node (node (lf 88255274414891845003001860) (lf 936852086921494554) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 12396644407632368042000) (lf 3375457) (lf 102260219002934))) (node (node (node (lf 1597587) (lf 8456454228) (lf 1597587) (lf 1597587)) (lf 1450033) (lf 811083) (lf 112158239719431)) (node (node (lf 1215997189231337478) (lf 1022405086678351898) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 855787295844155546) (lf 2023543) (lf 1026932871938015260)) (node (node (lf 14563877015) (lf 972880883000999948) (lf 14563877015) (lf 14563877015)) (lf 598085) (lf 3375413) (lf 918829987132964910)) (node (node (lf 1035920284480454790) (lf 120958896832544) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 12544308436063486509076) (lf 3457393) (lf 8456421430))) (node (node (node (lf 1368199) (lf 125352782102614) (lf 1368199) (lf 1368199)) (lf 12148170899) (lf 893005) (lf 8926462048)) (node (node (lf 11879456911) (lf 1022418281489170468) (lf 11879456911) (lf 11879456911)) (lf 69823216705583) (lf 1810621) (lf 8456454172)) (node (node (lf 18143888236557) (lf 846761402273316884) (lf 18143888236557) (lf 18143888236557)) (lf 1679437) (lf 3178821) (lf 95665968316462)) (node (node (lf 828759099802173604) (lf 882808892869345328) (lf 828759099802173604) (lf 828759099802173604)) (lf 1777864) (lf 3359103) (lf 102260353433658))) (node (node (node (lf 1253521) (lf 126452293894246) (lf 1253521) (lf 1253521)) (lf 9002857884217955877012) (lf 1958119) (lf 918829986595848220)) (node (node (lf 12013756563) (lf 124809335144496) (lf 12013756563) (lf 12013756563)) (lf 1515697) (lf 3244301) (lf 94566456148012)) (node (node (lf 855771900466610318) (lf 846773497035620374) (lf 855771900466610318) (lf 855771900466610318)) (lf 8707854109071898132620) (lf 3424597) (lf 98962087002164)) (node (lf 26941055082509) (lf 843875) (lf 125351036682245) (lf 1035930175722487866)))) (node (node (node (node (lf 286739) (lf 1026932873683042380) (lf 286739) (lf 286739)) (lf 91277957943850287122169894) (lf 8121016421) (lf 98964502642693)) (node (node (lf 42334217805837) (lf 124807187431444) (lf 42334217805837) (lf 42334217805837)) (lf 11511308765289750265880) (lf 1859763) (lf 125351036895260)) (node (node (lf 2214797335) (lf 120960775381080) (lf 2214797335) (lf 2214797335)) (lf 12027664485213765386246) (lf 3178785) (lf 810743596881182766)) (node (node (lf 125906229502117) (lf 7969876230037792391194) (lf 125906229502117) (lf 125906229502117)) (lf 5839167571) (lf 3514795) (lf 102262634922038))) (node (node (node (lf 303109) (lf 1035953265466703956) (lf 303109) (lf 303109)) (lf 11879702701) (lf 1958125) (lf 125353251864660)) (node (node (lf 1187857) (lf 1022435873004388378) (lf 1187857) (lf 1187857)) (lf 12685107373) (lf 8523800679) (lf 6443139100)) (node (node (lf 12416458905) (lf 6124994650483552600078) (lf 12416458905) (lf 12416458905)) (lf 13490512069) (lf 3424567) (lf 95663552102446)) (node (node (lf 3288670247) (lf 855787294299766820) (lf 3288670247) (lf 3288670247)) (lf 12618104419557713690646) (lf 3424627) (lf 8456454198))) (node (node (node (lf 598033) (lf 8053850202) (lf 598033) (lf 598033)) (lf 31339638579221) (lf 7315497005) (lf 125353252028516)) (node (node (lf 14026940557) (lf 1022413883576811558) (lf 14026940557) (lf 14026940557)) (lf 1564847) (lf 1720444884832141374) (lf 1035953265466703900)) (node (node (lf 10805797007) (lf 846773496901402644) (lf 10805797007) (lf 10805797007)) (lf 12249124496039062568972) (lf 3162439) (lf 837768492375031860)) (node (node (lf 3959808043) (lf 120958896963632) (lf 3959808043) (lf 3959808043)) (lf 14564262040) (lf 3473791) (lf 1035930175722389562))) (node (node (node (lf 1646745) (lf 1022407284762116108) (lf 1646745) (lf 1646745)) (lf 31339772796951) (lf 663601) (lf 1026916379263352860)) (node (node (lf 46732801187861) (lf 1022425979412856888) (lf 46732801187861) (lf 46732801187861)) (lf 4765294659) (lf 3211535) (lf 94563772039212)) (node (node (lf 1297054836503805968) (lf 882808891124514838) (lf 1297054836503805968) (lf 1297054836503805968)) (lf 1958097) (lf 3359063) (lf 98962489688116)) (node (lf 97318390292621) (lf 1859747) (lf 8926461980) (lf 1026922977675739194)))) (node (node (node (node (lf 1204357) (lf 125351037157460) (lf 1204357) (lf 1204357)) (lf 105015105872015) (lf 991305) (lf 125353251864630)) (node (node (lf 774698310208405636) (lf 1022431474555158548) (lf 774698310208405636) (lf 774698310208405636)) (lf 101716906541208) (lf 8121131093) (lf 102260219002908)) (node (node (lf 3825410069) (lf 846764700271378444) (lf 3825410069) (lf 3825410069)) (lf 15503777987) (lf 3195173) (lf 95665967775790)) (node (node (lf 8412526040113556504708) (lf 846773497706709024) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 48933972369429) (lf 3260777) (lf 6040485942))) (node (node (node (lf 1351813) (lf 8456699988) (lf 1351813) (lf 1351813)) (lf 1466419) (lf 1958115) (lf 9060728916)) (node (node (lf 5435957263) (lf 1022418281220735008) (lf 5435957263) (lf 5435957263)) (lf 12685107373) (lf 2023654) (lf 6040502300)) (node (node (lf 1269787) (lf 846764700405596174) (lf 1269787) (lf 1269787)) (lf 14564270277) (lf 3359035) (lf 95663552118830)) (node (node (lf 401449) (lf 846773498109362214) (lf 401449) (lf 401449)) (lf 66526963769431) (lf 3375481) (lf 125352782102582))) (node (node (node (lf 1187975) (lf 8456699994) (lf 1187975) (lf 1187975)) (lf 93091568007182266614972436) (lf 1941709) (lf 8926511224)) (node (node (lf 1812111379) (lf 1022425978204897318) (lf 1812111379) (lf 1812111379)) (lf 1564857) (lf 3514795) (lf 8456699932)) (node (node (lf 1319063) (lf 936852086518841364) (lf 1319063) (lf 1319063)) (lf 121510062301381) (lf 3342663) (lf 837768495193604148)) (node (node (lf 11745452195) (lf 936853188714823742) (lf 11745452195) (lf 11745452195)) (lf 1558312547386998810) (lf 102263507337244) (lf 102261024538682))) (node (node (node (lf 1006739467) (lf 1022425976460066828) (lf 1006739467) (lf 1006739467)) (lf 31339772698647) (lf 958515) (lf 837768490630152220)) (node (node (lf 83572884127876) (lf 124807724630084) (lf 83572884127876) (lf 83572884127876)) (lf 55531042086981) (lf 3178773) (lf 94566456393772)) (node (node (lf 2617548835) (lf 846773497304055834) (lf 2617548835) (lf 2617548835)) (lf 1630351) (lf 3277145) (lf 1026919677798645812)) (node (lf 130304007577741) (lf 1099008066820260036) (lf 9060728860) (lf 102263038083130)))) (node (node (node (node (lf 1204363) (lf 6443188308) (lf 1204363) (lf 1204363)) (lf 8781442908838841073806) (lf 909411) (lf 1026922978548154426)) (node (node (lf 918828891648401540) (lf 124807187447830) (lf 918828891648401540) (lf 918828891648401540)) (lf 11585104749883086422042) (lf 7852433461) (lf 1026922976333217820)) (node (node (lf 5973155865) (lf 846777894411108364) (lf 5973155865) (lf 5973155865)) (lf 5973286983) (lf 3309863) (lf 837765194645454894)) (node (node (lf 88858040197222780681601030) (lf 990893083829141536) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12544182333624451366932) (lf 3539307) (lf 6443155510))) (node (node (node (lf 319495) (lf 8053801046) (lf 319495) (lf 319495)) (lf 3959873587) (lf 1859755) (lf 125353251864666)) (node (node (lf 5436088337) (lf 1022431475360464928) (lf 5436088337) (lf 5436088337)) (lf 12685058221) (lf 1040507) (lf 8456421404)) (node (node (lf 12550627475) (lf 7674638246268285353998) (lf 12550627475) (lf 12550627475)) (lf 6107521091) (lf 3506491) (lf 95663954804782)) (node (node (lf 12416524455) (lf 972880884745830438) (lf 12416524455) (lf 12416524455)) (lf 66526426865689) (lf 3506553) (lf 918836584202731578))) (node (node (node (lf 1187973) (lf 126451891093600) (lf 1187973) (lf 1187973)) (lf 103915996881045) (lf 909415) (lf 1026915279751708700)) (node (node (lf 12013707411) (lf 103365904982064) (lf 12013707411) (lf 12013707411)) (lf 1548473) (lf 3260681) (lf 810742496966901804)) (node (node (lf 12819062927) (lf 6789122477532624715798) (lf 12819062927) (lf 12819062927)) (lf 121509793800333) (lf 3244369) (lf 98961818550324)) (node (lf 12550758539) (lf 193520556769360) (lf 5637373959) (lf 1026922976333479994))) (node (node (node (lf 10403029131) (lf 124807187382286) (lf 10403029131) (lf 10403029131)) (lf 93696104730989123407855638) (lf 811059) (lf 1035926877187244060)) (node (node (lf 1237015) (lf 15235514556) (lf 1237015) (lf 1237015)) (lf 97926681115943860034904068) (lf 3293461) (lf 1026915279752085548)) (node (node (lf 1351717) (lf 7674674281662374150170) (lf 1351717) (lf 1351717)) (lf 1712209) (lf 3473755) (lf 1026919679543509044)) (node (lf 8707709976289488486540) (lf 1892455) (lf 94566053412871) (lf 112158642438220))))))
set_option maxRecDepth 524288 in
private def p16533 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xfd622583f494df13a427e4a6d945615dc1e14a6b88f6108c1e94a6982fe0bd41fe4a3f847216ba157c2af147d299e0e8822094cb07442214a6387220f521fac2f707e929860c7826694bf13541eb4915894a245252ec20106be0ff252dc3a10aca172a52cc4a507ed294621383d285970b2c5284a5787660e7252ac18f07f1294e0ef82a694a3076450b4a2d945a05ba527c4dd09e12936038806d079d0ebe18683ae949711040ff4a4980ce0e32523c18f08aa0ff2521c4b10762287c4f583e0947f074c151424f8a9a159c2d783a1049e12f2518c1d3142d28960408096942f0ab45064a098596245a4fec5c707a6108c26549fb8b020f52234c469080d27de2bd83d28a870be42a1805493bf160427145d388a2174a4eec2210446075c0d3491783b20a8a48ac18f04c5174e25083f68b3f0cf42cf4593873a15ac2c94233867a0f4a118c233046201ca2e4c54d0af917160e782a08b8715cc1d545bd85e20c622ddc33d13b9025601580948ab313042ac45b5867a27ea2d9c037141116c601989fc8b570b144fb45a98986245a2d3c03d147d168625f89148b3f130451845978586285a267c4bf099d0a76261829c81e300b40784185805e06120c3c02f030d060e017818285f700c417d42f980620be217ec03105f902460158090812700ac0494105807a0412081c03d0205041e01e8106820300f408040f5805a03d2052c03b014902a601d80a8814f00ec05341a1807e06820cfc03f033d0bfe01882fe831300bc0c440f3805a03ca2c7c4c313bd0c46020831086270104189430f80820c3a18ac041062914362e2850c8acb17142b244e18b9213822b7c5c90add152e2d0854a8a33168428c44e98b4213a22aac5a10b2d13ce2d084f28aa716842aa451d8b6a1472282c5b50a0913ee2da84fa8a8b16d42a9452d8a8a14b22b5c58f0ad515762c7855c8b3b16a42ce45998b52169a2b3c5bd0b7514ae2de852a8a9b16f42b345438a8615322b0c5430ac1155e2a185568b0b16142cc451f8b0a147a28dc5850a35004e2e180128a93170c2a444838b66120a271c5b1090513862d58482885b167c216405589c6015226dc4e100a9136626d805489a7136402a401389a6004a1a7c2f70896126c1a7808d040205fc1fa45418a8215142e984cc8533130c14c42a189860a8214dc4c305350a7e261829e87af13041eb43d389820f4a1eac4c107a90f6626083d887eb0f941fa4a1183762842509c0471425288e1f48a24940f06ec503435d819e0d720d1c0470345069602381a4834f011c0d341a9808e06a218cc0490631064e01b8192813b00cc04e409980660262179c3ed05e503ee01a80fa81ef00d407b4109808a042204dc0330135027e019809e81f300d407c40fd806a03f21fcc3e907f10fee1f483fa88170fac205440987d61022203c3eb080d064601b8190832b00dc0ca4197806e065a183c039060d0c1601c8304861700e4185430980720c221fec3e907f9278e0238a22810f021c2214975936e270c13b8966889b11340c081e88a4716a42914917839e278a48ac39307a917062e08917029225d22e0c1450296245204ac055148602522c8c5a90b21028e01d80a289bb16d426e80548a2f015428b81828a03170428045ad8b8a16b42414a458aea13e62e184f89487139426d4a418a2605d251fc0d5020514be2de852e8b5f16f42d784828a53171429444ed8b8213b2272c5c309c9190606880728c7f190431f8072947b158c1d045178a2e136a26fc05509be15da51dc043044928e60998072946f15042a28582946b130c16284ce8ae716f42b949fb898604ec4fd4a338a8a150250cc4c3058a2862518c39307a528be2358442945b1454515c4df00a914d62c2853494530e4c1d64a2788c2132a2cec59d085916360ec82cb054d15e62e4857889a312fc26844cf8966133a26bc4d70b19283e02a8a0f05210f2623084b309950f1e1e3806f0791100e1f3840294070d045014a2583760fe2511c3eb07de06922c0c4d70b0115ee2e2857a868b0d141a1802889ab13542bd4a2187da0fbc014455b8b52156a2d1c5c70b45280e22d8a02943f1184266c4bf099928761f484a108a20fe250dc43b05620a8a2cdc59b0859286611f8298942f073c11f82a0942b10dc2178a14899712fc2654a1589420fe22acc3d3069a15e42e485588a4b16a42924a13834611a40d34a11808e068c23482e4941f14cc26fc5a109bd09a601b81bb02f20652130c261091209a2070c4f90b86144206fc0e101be124a506c2430545282e01a812b00e528260bc8193032212941324a0782f2064a502c1bd037607f2501c1d308852806233834108850d7601981f906ba026a4ffc1b5051527f604b809908b607f204bc033012d145e2e1851685cb06ec4fe42dd85aa0b9416e89c493fb011c0bc81a680030034002800100aa0c3c26c854f8b82153a4fdc29f09020f624fcc2cd13e514de2e4853693ef12fc11f84b30542279c26649f593d60f7a26ac4d50b9527ce0e982af054d14e625f85390a7e135426b85cb0b02132c21183d693e3116415e81fe93c30f9424e844d13c127be121826687ef0fa41fb49ed830203bc4a649eb8b8e161a4f4c3010051279e2e589e58b8a14e24f1c23b053127860c083f48b3717142cd49df847e0a7a4eec4c107220f4a2e3c5c90b8d) (q (ReplayFast.packedGroup 6 0x16c21f867f046207f203ac2bd087e123c03a80190036050c0b082a280eb0fa422c8487057a2c4c21f848f07de227403a8067019a223a03ac459057a2c4c0c4818d02d210fc33f807300ea01fc5758a2101c60f1c09a410b955a134a03ac10b08b20af458983ed07d2121c0c48309031a10fc33f848f07d60fbc1008195049a099406e8121025a288403a808511d623dc43a88fd10fe227c19681b9006202e425d803b09a628ac2768533014a0a341028277034a234a33fc037006608020c4c18d1626116424382bd099210fc24783e907de0174032806b00de01c418d87b5113a062433f888f8402065454e82648cff07d4575848f090e098c475888f0cfd062644e81e311d606e408d88e503ea01fc54c8aeb119228841af835b1126223c07188f711f2227c1f980bf007a0622472ca9d1635227621f848f07d20fbc24381ff03fa2bac44e47b5831a116424382bd099210fc3678b210f6a07fc03588e111ca02641ad846f11f1239603788d5803e03da3dac2bd031a1b3c590806f1626121c24788ab028e21d40fa826301f914c609683ce843b03dc132418d878e0fb41f48459090e0af4264818d061201c4589821d07d60fbc0d3853105d622da298c459057a121c2648b13031a087421f848f07d20fbc29882010f6a070444ec26503291ed63dc82eb0f6a12ec4604531857a116424384c9031a0fa41f68b1c843b10fc1f483ed163a07fa0c6cb2305d60b6c247843f057a11640fe81ff07d22c4c24384c907de0634132819500e22acc47e821d161623dc25d839915fd087646e846f11e1063622c843f057a07fc065803303fa2c4c24384c907d60fbc0c687b902522c0455f824d0036007c06981a700e6026418d835b043a14c444e84bb114914c64678531097623aa298c03d11ea242c48188db11ca0444060803104ee27fa10ec8cf043a14c4485846f11c9087621f8437043a237446888ed113a081c13d87148a63047c14885310a02227c080827304ee2352591c2bd11711ee609080db01ed1ed645983eb07d222dc44d82770f6a10343dc488f911e0944464418d80da063407e4a8586b60262462c1b3036223120c4ca850311145e0bb85169643223c0a288aa963f02e405f8878812313e40484b1d86be0c2a589c459090e0af42648b13163a0d6c1ed4893805a00c44494b1d887e0b9c0ff4b1385ce2c4a58dc8750296223a58cc01900ae026258bc25b15d92c5650281a696270af45844b1191f20f7447e4b0f865623e2467c1b70362233a586c89907ba225a585c897111311bc44448b5917e11bc45a4b0991f211bc4704ae382662b8a583c50702052c162ce853d053d239e23788e68d9f0fa41f586ce96071acc412813b0fa12c0609480fc95ff0fa41f588359062103441a46d581ba03ea367c6d50822104c3674aed87d20fbc57648598822104c42c45378a6e149a57ec10f02052286020803d11412bee1f583ef034d2be621583d895ef04ec57ac39307a92bce1f483ed06112bc61ab8335060d2bae01a8aea8dab0fa41f586d1081a1b52577c12b01f919fe1f483eb0cfe103433e4ab3819e2aca576c1c303292bae06e807f14412ba625084c894ab118425484cc89bf129452a43c189be0f024ffc4db0a6a27fa573c31f05de0e6418983c30aa615da572c45507ed049e0938ae386660f2a570c2f106112b7e28884f901e12b760df81a695b705e40c84ad9841a26da546c393151909a61348408849309240ee82a295af114c18083fc9483116c10049eb877619be25489eb07c119b62db84bc8cd712c4265466989ba2902333c6710cda0ac433984a908c2132c2e884d7082619bc250866b0cce0e0433483de8cd7115c33584c8959701fc1534a0187d62802334c3bb0cd119ae254866d15961314334866b07760e4451385cd0a9a0e7417a841307ee19ba56ac5290b712b4e266842505312b4629585670b5e09541cb84bc959f08e42704acd839a0a62565c669092e19c2564c48d04c52b1e12189ef04c604ac07b49eb93d6132a2d1c5a30995295622a8a54958b1c64388c2c50e21037e06f8abe833f08340cf4aaf868211ac55744f5861e155c27a4abb9576134a06ac39901aa03d21b1c36306aa110a561c24903ba0aa2560c0f1051614d427f4abf825203da55ec55f070d068613d840103412aee2808100957300ac05d84d2956f052c0794ab58aae142a559c35b0719003e080800f033d2ac655883bb076e1bba558c6f507621bea557c45b14c92ab628085a695570c8426e429385260bb2554c459154f128c2644aa5823203541d481048097012c02684bb05192a8e0738492954303540794a7181e629c42d34a9f8376068a048c0f10016024254ec0dd01ed2a6e26389a0953301fc04c4a9784ee05dc0d044ef80ee028c04984e509dd29be5378092952b01dc0524a9388f211fc4f3c4cd13ce0a62548c081019e0262547c1c3032503660878a8701b213c42828102892b126c24e84950ec52a3625583b707552a2e26084bf10ad2a2627085b6933302d40598998950f01ec0514935817e02dc49a4a858a36136a541c393071e209a540ca810f06127c41b4a81892e12643b245bd865e16f20c1c177030529fe0fa819294fb134453dc9eb07c529e609680fc94ef092c1544a75876203bc1c783a094e7032c04f4a7189f2140a225c4d707c1) (ReplayFast.packedGroup 6 0xb402980250aea2a5448e80eb127a04cc4e580b7155504ce00f8a9881d7259c2d8894f0a1e0f1c4e68967007a035417f830d003e009450981a70346085c20389c5091a122c13980eb138604cc04b4a95804a15d44b383c7139a143c4a78a9503462ab405d80b1139624f43208217025e271456fc27313852ab601e832d005a014c555c4d30a9e0c5254ac9670b6326dc4ba827b05b915d61ff840116150bfe196802d00a6034c013806b015e032c06289ff0312247449e84e705fb2c2403b8203868e024a06ac967007a0f1c4e6832d0a1e253c0168053004a16c44e483a90406265c06a89c705fe02bc06580c513fe134c48e893d09e2153c54a8315040a100459540d5878e27341d4832d0a1e253c1cc82ef01aa26b41f982fd0a9215d457583c285ff0bfc4e58335139e0d5c1c64a9986b2026217fc3c7139a143c17f894e8783247419dcb23139d0bfe01e832d00a6007c4e78b23123a2ab455c4203939a0cb400f814b140a080c48e89cf067601ac591419585fe09341f883f3032a26b2101c02d00a6007c0138145029628144bb891d139e272c101830307ba0f022d8c9670b6200f41e389cd065a143c4a7802d00a6141c548ca2b150b0dac1bb89cb016e24f22d8c967007a0f1c4e6832d0a1e253c016805301a60094080836b06ee272c49e80b709a613b40538205034616c2537c93d0076293e5278a8689df0c141a3835909de2472502c14b123a273c0678a848b6326dc4ba851184f62b7a0a8c15102b614444bb454781c625dc016805302a6144649e80b713fe13c4543425b8672096a287c94f022e270c08a8b1a88ab13fc29a8290826304c41e74353819e0d6c54885b086070e64584835f138d080e05780bf15320d6c4e541fb83f610d410142d58036038c4bb81450292265c48e8123113d096e09880d11205066e05d80b1155505ce05d89ca81ab0ea4086802505de0e640cd80d5049a06541f882fd02e6151a0cdc3a909ee05ce2a7830e829f02fc05989cb06e224f2092c35b139d014e02981b91385026e0f883630131014e1a98173139204944b381ab004a009c0d981b1135a26dc12d81a7129e0ffc0298193078e27340cd845b0136053a0cdc17313920d4c1268025036626b40d581b1136e068c509825b129e014c0c983c7139a07440ff812512ce0144069802711c2224c28189cf09f20d8c06a814f8616271a099c2d5029e299a048c14b02ea02442884053804a05cc0d581b1136e069c1ff8353024a06cc4d6825b129e27244b38053138e026c1e389cc813701441d4841915cd014e0d989ad06a6063c12d894f049a034c00f805300d60cd419b83031396273404d891d1636014402683dd0296066a029c02502e606ac0d889b7034e06cc4d68353031e04cc1ff825b129e09344e4812512ce014c028804d01a6009c1e58305139a0d1c174899708aa142e48e835f139d11561d4850b02960c4c078800d14dd04ce0128173035606c44db81a707fe0d4c09281b3135a096c4a7824d1392259c0298051009a034c013806f00ce04cc0978305139a265c1a383a908aa24740a580f109ee13f42a784e9140a0c4a22ac01f012d0d4e0d58025004e238428781b3036226b44db8191032a2b940d18a1308aa074414b81ff088601bc1a983048a17155c285889295bf0b5c4e2450f82e6009424281ab036226dc0d38a13080d066e56f817082e72c6c57189cd00a2013459681730a1e14040cd4b2d87ba0dac4e5419b824a259c028804d0356034c012837706d624f44e583dd020205cc28784ed014e08140cd8b2b834626da594c35f123a2c9e0a48ada95cb06445728194964b052448e80cb16470d7c04c4b1396462472092c1ab0372270c0928b128c83006c00b83350c812c8e1a38b2181960262589c297049a036c4a780e312ee034c0dc89c316262c6e174899696270144026814502df03c427c816e961f026448e4b0b834e26da584c399060a271a57fc2f1065e0c121a4c0bb0692024a575c4bb15792b6e03c8092957b0ba44e14ab3863a0c3a555c9cb15530db449e4a7980fa030c04c4a05801a024a447c0dd111d27fe0208aaa9207005c00d807291fb005400c8072812313940484595807a28b2201c5ad0b2a100a47cc35f060923b602082ef0a8523ae2338408810702040418442800f00b40ba85110a2613e426e800701e5029610680a491cb06ec56d4189805a0622469c2ef08020c42455c0c3012d227e01980cb00e5227615f8aa891270ea408140d781ae0944078428b89b614d4145488f825a03da444c1ad02ee061a417c5531456000c18740e182e2038407947ef80620c9451547b5866a0d5c182448780f60292146c0851441036605980d8846322bc1ee88ac84030f7447a41f5816622020d2c411105d063608e81151131062651584fd01e501d60c481a500ea06320b7c51102dd063622c82bd090e13245598b0880eb0694247843f057a01d415483ed07d2121c0c48309031a2c4c0fa82630d9e2c844758a791156232447b88fd07e612ec3f7813b10a5069603a818d057a1b3c090c8ab028e21d203ac2bd087e116403a8121040207040ff412188b210fc15e8075140a06ac036806900b60fb41f4848709920624184818d15322bac1a3835b11260f3c09081c111f2234c5878b11017e00fc4448115026b137455e412180da))) (q (q (ReplayFast.packedGroup 6 0x3144e580bf0656042a064c5070b4d0316003897701ba253c0698afd021e007c5028507005a00f4001806d00e2014c0138371127a02cc2778a2b138e0c94052c3cf1399001e06c893d000e0dc44e54007807a043c0698afd0a0e001c28184e5000601c40298027017e273c03989c711f22474070830480e700c41918a2a800f000c0348053003e051c48e89cf067602644e3835b0062272c05f8005865628aa001c0050006273409680a50795000e003899700e624f405980031396001406d8967021e03744bb803d00a6009c4e787b5138e00c41928a4e814b001c4cb8073127a02cc00189cb000a036c4b3810f007a014c069833106720cd44e489cd138e224c3f7850680e7000c4e580c900e624740928a7880e7001400189cb00e6273405289c701b6259c0038997021e03744bb803d00a6034c05c8147018a05c43f7850711262cb44e440738036005c096833900e5031605289c70062001406d8967000e265c087803d00a6144c28a84dd0fde0c6c4e6812d1205029600189cb004e1ed44e74003800e265c00280db12ce03744bb8053003e0cac051891d014a00c44e3800301860cea001c0a5000600141958007132e02fc06e8977004a24f406289c9150e13c42a28575062103160528031138e009c1978305014a00c44e38053000a03744bb80db12ce001c4cb832b0146142a052c0050656001c4cb80bf01b6259c08780dd12ee00f402984d309da0294543893c814b014c00280db12ce001c4cb832b021e00f405f84d3014a0ddc4e440a5800a036c4b380d3000e265c08780dd12ee1404276854f00a60cac051891d017e006c00b8025112615d44e6812d150e24f40618073066e271c17783108147051c01580bf0013043c2ca4007800a006c094800713960024481889f123a0cac06e897701b6259c062893d00f200ac057803d00a6028c27884dd022614c44e64009800a036c4b3800902222af2004c009139a0ccc4e48337138e00c400389cb00a60542004c31b000a036c4b3803d01ba25dc0298025022600244e4832f138e00c454284d309da056c0ae893d138a121c10281a300f602944db4009800a036c4b3831b000e272c01283a90012153c2ba8314801300244e380db12ce044c18d806b007a014c00f8ab90781002617780db12ce0ea408980d311262ad45594007800a04a406d896701a6006c00b802504b6034432089cd00e6271c089831b066227241d482ef1126141c2a98278800b014c069801f0036005c4a7802d0a1e0f1c4e6832d01aa038c4bb8173000e048c00289cb01a2190403989c706620e644e4804111da06241a38149161d001606a800702460f1c4e6894f000a0e644e38009008200ec4e4893d065e03144814009803e253c06a80e312ee001c1e389cd000a0e644e389cf164a05cc196850f005a014c01384d909ca002403580cb16122474070c34715b500264a7801f01aa038c4bb8007078e27340028399138e273c287832d00a605cc01684d309da2c8c48e807901460412002c00702e603540718977078e2734196850f129e00b402980d3003e009400282d5029201ac48e89cf1642054c5918347127a271c01d8a2b09b213f42a4819501e9001606a8007024605cc1e389cd065a143c4a7805301a6007c00d8017031203cc020803b000a002427e89c9127a13a42a580c500e60cbc4e3834916260be2003c17301aa038c4bb83c7139a0cb4287894f00a6265c0a2813313960f7407089c70732001a070c3dd01c625dc0a280d301c20f740718977028a0cb4016805305fe0cbc4e48313808219a217fc9cf07ba038c4bb8145065a009c5848303068e247403c8093040713ac2b083868267253c06a80e312ee265c0a28173078e2734196850f005a014c06980270266247403c8313066a0bfc26c818909ca080c584431382e60f1c4e6832d0a1e253c02980d3062504ce4a780d501c625dc4cb814502e60f1c4e6832d0a1e014c06981330627271c1cc818905ff010401d82fd95522722099c0cf026505ce06a8173025d09e62ba831282e703541b8893d0166055e0ab8996825f272c05f80b7132e04160a9893c81d70e644e389cf065e2bfc181835702e6247206ac3c7139a0cb4287894f00a6034c4b3803d01aa03ac4e38399031229c41d48a85139103ae06a8967078e2734196850f129e034c08280eb132e29c4196812f020a00f417e8278825f00f40168053066a272c05f812e85fb273c196802d00a6009c5848303068e0d5c48e89cb01720f7455c89ff1456153c273857701260f140068411062509e64e7832d007a00b4029802713920cbc57f830306ae24744e580b9025f0f743344105807a00b402980d3004e0ea44e4832f150a0dac26e81891396157c1d88b09068e0e1a075c01f01d62474065833a81d703ac4e4832f01aa259c01e83c7139a0cb4287894f005a014c0698027020a270c0978903015e031426c8189127a139417e410593920cbc196802d00a6034c01388e311be12ec0d3839b072e2c2418483f1020a272c10bc357139d041601e80bb1572136c2808585020a106c137827704f2117c20141a781e629141e140eb81aa259c01e83c7139a0cb4287894f00a6034c00f802705fe03ac55285030a0213e407989cf1646247455c89cb066a0d5c58440eb929e143c1e389cd12ce00f406a82ff065a) (ReplayFast.packedGroup 6 0x130c5824157839611320aac4bf08ca073c163859d0a7a15fc150848107b1054e047891a810302740408aca82a308ec566414f882606920a4c45314b904ce24482ae8263045c560412f867a1562075c4b301d5039625280e48253107c5494127837616ca074c23f01d1049608a8ab6809f0ad40274123838229fa05bc0b71331043606089348217130c2cb41078cce1992082c07d1155040e1978ae081ff0cdc57940fd894a291a07ac179142103ce01b8a0681d70b142a08a1881d3073416282988153091c05440e5831e291c1af8a4081c304ec1eb40db946e0a7a06bc3d709aa133206ac1c5147103460e08190819f033c04f40c9832229640c940c583b6086404340b388d60df2058c42f087607f2044c08b0112110a054c245005102960bc8a9e8137088c21d821a80f7118c108407788a22ba2029c4890991013e50684a3086a1322009c1cf0b5500460868aa0800b28ac2bb83c48007000c038806d014a0044002896701b6253c0718977000601c4013804f0026026c58483b113960d1c4e78303123a02ec1018b26809f0c7c03d89c880270324002896701b6253c02980d300262724020804f0312053c0ab404f800a259c06d894f01c625dc0a2815680270324002896701b6253c01680e312ee014c009837714dd004e0028967025e009c001807103362474002896706320ffc23380c901b6253c072805301a6007c01288e106d20db449e8013038606ec054835d1386013c07984430976121427e81f104ca15540cb83f10835004e00289670166265c00180c901b6253c02980d3135a004c0df89c30976094403b401380060ba40e340118022272403d80c9000a259c06d894f005a038c4bb800300e2014c06980270026273405889c7018a03440e181bb138626dc25d803f034e03ac58484d9068e273c2728b2881a302c44e380c50026273400889c900f60324002896701b6253c01680e312ee000c0388053004e26b406880eb16120d1c4e7835f123a2c9c27384fb09ba035c01f89c3037e26da068c0b1138e031400989cd0022272403d80c9000a259c06d894f005a000c02980d301e6069c27e84bb138606fc4db803f15210316002896701b6253c0718977000601a400f8149078102c600989cd000a259c06d894f07320bd400889c9000601c401380b1009e121440d84bb1386070c4d683fb07e6205a058c013139a00144b380db129e000c0df81bb138626b413084bb04a21daa009c0110026272203dc00512ce0cb409389cc80270014093896680230c84064800512ce036c4a780e312ee000c00f8013136e06ec00881450292265c4e7891d06a6151c4e54011800a259c06d894f0192000c00989b7037626b40df89c301c625dc06b800512ce036c4a78053019213f427f85350a3213dc2a78003002626dc0df89c3037626b41288315061e00440c3840f0521004e009807b127902a6002896701b6253c07189770292031448e407b800a058c4b34013800a259c071897700f602c4059899702aa271410680130152004427a40b1800a259c07189770082032406d894f005a014c52740138026100418a4013800a259c071897700f6010406480db129e00b4001806900a6034c00f85510a9e004c26982ef016e02c44e389cb15322472064c00512ce036c4a7800300da01c408c80a4800b000c0368071000a044c0524005800601c40368005014901de22a80f4809f23ac18c400781d22a8a002c005007a000c02980d307522724542836b13960ca4003897701ba253c0168a2b0a0e040402781bf0a2226da025c0770095013e4e18005075227241b589cb0652014c01e8a85000e25dc06e894f005a28ac28380d3020209cc0b089c4800f00141d489c900060dac4e5832906ee24f4542803d01fe014c0698a8709e2141426e8101005e26b40e181bb12e900160038997009e00144e1404f809e273408980d30206142429a804f139a044c003899700a605744e2827309760a3a04dc00300e2009c1cc8b09042e271a027ca4d0005012e0588092800b0b7400181bf136e070c4d68177000a014c13d804b0a12147c0d0819f05f9012e0698106800b001c4cb800301a6272c002810d0222253c4e181bf136e012c16e827b020d012e00181c3135a06fc4db8071004e142428d804b138e0fcc444824d1601012e58083050612097422983f8800b012c002894f065603744bb803d000601a402980d3003e238402789c70206141c28084f3145620bc55c8a87005e272448e8097013224f44d6837906e60d84039c1f10885013e025803d00a6034c0398b0680970cac001806900a6034c00f80bb016e247449e809714f2078c1a381030a12140c28d8549009626dc0dd89ad139e2c8c4e383f305f600440c2404b81a602dc49e80bb123a2384002894f0206141c2a985090a36000c034801f012e078c0368053139e2c8c4e3804b13920de404d89ad0306093407e404b85de2aca002c02d007a014c0648005016e24f405d891d009e032428c8553000e265c001806901a6007c08185090a6a05644e289cf1646271c06889b7037e2b7c02540d1800601a400f809703c6238406889ad01360de446989c881a3014c0bb83f3030903160018069003e238404b809b139d012e0018071037e06ec4e189ad04a2012c09889cc800f00f4029810f000e25dc06e894f005a)) (q (ReplayFast.packedGroup 6 0xc52093c0d1059a125c06882c1095a049c3f586cd10a2130c11f83910276067e14c81a50915066e2358328824f0344166812681fb063c07e835f03f5049e0cd823f095a03440cf82cf07f6049a0cfc0d103360b041678a550b962794074823f095a067c26f83fb0db1067e11f84ad07f60d720cdc19b08a2104c3f2419b81a20b0452a85cd0a561a7424b819b0ea60a0c11c841301de095c19887e4833703441608a550b9a153424b84a308261f9418a87d6824f1c7c094870e81a3034409387b30f521a34230819b0e9203bc1e5879e83371ecc23082b104860a9409b839a8293125c15540d181a205243bd82390506049c15884970d9a1214077889104aa2234293832f072221420a4c0d10c9a192c09382b10492128c0278a310486283415281df02e204fc0c283da8267019c11a40d183d2049c15880d108b20abc4f98133046e13240cd83db08b2132409b81d3029205fc22684ad092e17342e5852b030e1dbc360828301de095a0cdc127055e08dc4f98137095a113424b85cb0826061c42640d1824e07a41588249042e128403b80d1054e0a940ef824b08be0f6a068c127056207a410b807707b6049c0a080d0830f15ec1c883d9084e061a068c1270562121410b80d108a212841918249053a09140cd84970722067a122c4ad04da180c09f8028833f04dc25f85cd0b9615ec1ec8427048a04fc304802883371dbc360873f01de0b244aa40d18562092403b81d90b1a282412583db08a212841fb83e906a2110c068819b033e117a10bc1270562121410b835d0592104c36482d50eed085e09382b10b1a282409b8237091e0c7c26e849706da085c209857d0d921ddc29584e381de0a0c12a436d8826202218fc1d908ae0d0451742d581de25520f4c12705620b2c0278a310486128c1528a0d03be09240b883db063e0e4409b81c906da12b4271826d0b9615ec1ec841d027e2b1c0bf82d50b9e148c11481e889c7090c152813708c210b439c431f89460db4256863d0e7e09b42e68567030a037418f883889bb104c426445f88a60c8c0ca829d00b600a222ac0450086059a16ac5f9030909b61648352824f09b43d9826d10860ecc1e3845f0722115422884a1024e08fc25684c305aa23ec1d98409892e102222fc26d10a10b561d9838f095a125c15d82df0ef60a0c47982d488ab09b4209885c834311640d0426d824e09b43d484610d1a04ec1cdc42d0f3d083e09d839114aa083c2e5426d824e0b1452a85cb13ca15ec2e6823f0952130c1e3826d08aa20e424586b8851f0e6c52a412985060b1411f84a909860d24094828e87f30a5407b41a1845e06821d1c1cd08c203aa19dc1cd01d509b61c8838f1071071607784e108bd049e3c587eb024e1f5c1c7844d0b9a15cc2b383ac824f1fac25f8a550b9a159c3c584ad092e0f1c3eb838f0766071422a8901050209b411b8413067627043f284a30576114426f83f9074603b409343ad895a0ecc0e28273075913562a082a089a70cbc3364455892e1152245c13b15f20a82243ca3506c2173420f85ae890b1b5407d824b0549117e293825488ab0e3c1d989010b5d11362548a26885b168426a866a883702240a143618982132c2e683610b950c7e251831f04c9096e0e6844904b50c561c7831485ff153424b82ff074d102627085630609100e0cb89ec87ff08ec0e68181053e14dc12c43cf89560f3a1d1c3b3071e125c2a682ff07450ff611d84a907f70b1c23281cf13cd0f3e24b838f0766138451e43cb8722125c1d98a5b0cd50f162d783c38afa0f4a1e0c3a10b920f4a1dfc44104410e6e2e589e502a10e662e185cc83ff10ec0ff43018a9a0e82179c30105e50e5e24b83bf051212f21bcc1cf053d0dde24b838f076612ac47d85ae86e711142ce436d806e00d4133436b815a026a1b4c5810b750d862d7857b14a10d3e25f834e86bb104c3a1435388ca13321a4c53b06910d3e09484830b5e28cc1a4c5cd15a504a6214812886771d4c122878a86670d041b2433182fe12841fc40078112001a197c4ad159d0ca622c807514c90c8e01c803707f90c8624b854d0ace12f423d8304863f0a040e242ab871e0aaa18cc55b06950c561d9830585fe0e7212dc25b053d0c0e077861085ff0bd41fb42fd828a0e82147c4ad051d0bee19e834c851f08e414742f988a60fda177c0ed07410b762b584e285ab2a240e2429d86020fda107c57b13ca0f64215829c838b125c0e241fd871e295a003c0070285069629d83d9084e16ba0d0c1d1034a068407a81fc83331494107819908110aae1d983a08533130c2be85830b5e28cc21482a0851f125c5684279806e00cc0fd425d894a298212dc47f0b3909162568a3e8447023c22781ea843b04ac54e421b83a6090c15982a8830b12940c2421987ce138210bc391040508362c8855b069d080e19e83d88133020c04c41f1819a027a0c2c45307ee06141fc41c7932e24740a38976838b12ac1d984bc834f104443141a583fe29e404d41a183fe29e453340d181a228520cfc0850135066e4728a14832b06441fc4189889207aa0c3c4c1072216b20c2c18b13d1060e0ec82d1055505e619e842d0b3a28cc2bf85b482ef19ac1c989f70b9505ce03f809c82e3090c0b880dd13de2a3c132417184862b1c0c9806d038608720b1c485159105760ec8a0c82b3) (ReplayFast.packedGroup 6 0x1ee42018a971135031e07f88c102261ee444d4085917e0cac44284f510da02ec45a8085022e046445b80c71181021627d88b1014e22cc01f81b3005e00e41f483ed09b2139404288a709fa2c9a042c0a71166010c1f783ed010a038c014889b01a60ca413d815f117513f61a3830a89eb13d453c44fb89de22d40f988b889d713ac04044f78bb217cc06b85d489eb0d7c46144f385a2028421e843709e20df419ac33515e513c61f585bc851b0fa41f68335051913be20388c289db0374579806f01ed0ce619c83cc89d70fa41f5885889d3235404b42d185a22412271c35b019d032e0658097003e2afa168c4c711ed085602184e2837b0ce429840a7837a08544f1400f814e003c27841838306011c21b843f05a228ec0c1c48f0305138e01a83ef07da021406e8028880310044834403880622f226ec32d0656242a203c3e907da2bc2200c40111b1100e20088b286b30fac1f78adc8307060c09f814114410aa60b082a8860f1e543ff8811024e1f120e0c3e907de0702146c359060d094612888cc834f0fac0d38413081a219a0d3c3e907d6069c43241f387d20fbc0f981c18382064a071c0e305190dce1b9808086070c0c2fa43ad8dae1e0c077883686e70344416430181a2020212ec4a9092e10a422f866c838b2a6c4d441a984860eb20cec4c10722127c0e240eb81de0c02040c0810fd203ac0e781cd0e8a0a3c38240eb810203ac3f4415d87ca0dca075c86108c203ac3d8408184ba0b340ae82b10b1a1d143d8885f033a2b0c0d48081137509a625180a5034606fc131425d859a100c42d815d0562020412e8705054a0a9c2468243087609a43bc8181135d100e0ae82b10c92191c16682b395860a941538489091a092c21a843b03be0fdc20382f1005105764278861010205742e5857b026e298c415415d899e1ec2040c86101021d1416487b081030b04158824904ba1c14324864703b2057448b858d0912092c0a086cb00520acc4058081011e0f6c49442b38d961de412e8705053a20ac07d840310b5097615987b110c20b2412e42b3856e074c16682a7026e0a8c11b87b107561de443084b3143e172c415884f093e061a07dc0fb0daa29da12ec28f0e89086e159821b0486097410e891487570b345184311890211ec16385410b8909be21488610762212a080c3ab14520c441378ab5020112e6093871c81ab00fc06a417b82f60782252c1270f5d122e1738260890f1f2c06b879883d7121c1f180bd017207aa243c0c1017607aa22fc57913f910a61dd80d0884b0cf40bb44098e2a0b1439143f587220bdc1d243d1858a1eb21e5c2c70e750ece25987ac863f12cc18f416f88c2134203dc22900f5045608a816e875b0ab4152414f829e20d21cdc69b024e1a2a1bbc44d06db0e044fa42338b12161c2bd85c7046611ec50f41ad835a1f9a097c44f011e04ba1aec4b1144d06b63ec87cf07620e3c3fa87f3035a173422643378472127c2d641ad892e15341ce841305ea174c3f640d5835a145a007c5050a3a003a063c3370072010c06380d4869f0ecc2dc85bf0af6159426b8a63029205141f0434983b228ba198c33d0b390a76229829c865f126c1fa4329807e2aea127c499049d0c8e2be85830b5e28cc214829e81cb0ae4072427d8276298a093c12701ae0a120cfc45704f9049e0cf812707760f1c10bc90f098e23ea0cfc1270776125c25684c3047e16bc2c580d7033e104c10b84a108a20b5210bc80f07020f7a0cfc23f092e130c25684e10ac616b410b8457033e12840d2419f895a16e42b880d7047e104c3698855075a067a10bc12707760f1c06b84ad047e1afc10b876d09860eec2098847094a114415d88fb05ab0eec20442878a9a0692142c391071e210213fc451064509f615d8aa6842f125c2568283042e2b5425e41e988a212841dd84970a9a0c120eac2f50ba504a6209877e81fb0e04223847081af04a416284ad047e130c07e846114aa173c2e685cb0ba214bc4f284d703aa07a42ee85db0bbe178435782d50cf2128c14c807707b6035c072865d0652121c25c84ad07c20f7c1c28383050a09f413f81b100110a16143828514590ca623e83d109860734224859c85ab0b1452a85cd0ace12b41418499097a0a6e1db86aa83d30b1452a85cb13ca08fc09d829a83ab0b1452a85cb13ca03f4094862b0c5a03a437881d5094622741ed841301ca20820eac31505aa1d8207ec0d10776125c25682c514aa17342b384bd0506172c4f2854d047e104c18f8129098603a407e84a303aa114426f81a50df107561e38377107503f636f877108b212840d2876681cb03940c780fd03aa2b5c17381e8863f08fc261831e833f04ec0cf431f8722121a18ac41310410b5622882c5095a08fc1418499069214ac19882528557104c414429988261ac20cfc4c3092e0e440cf40d78542109421580d6851f02b4167822f08d6299a136c3b707bd04a609482bd057609b424c828e84db0aec15e812904da0a3e1d186da84db0af4162823f095a0d2429581290506094c0bf8a1d058a0a3c20986f2848b11f41ec42038276080a094c4ad092e0b1411f834f071e04a415e82bb14aa172c4f280e90db9085e24b823f09c5083e48f899b028e25f20f4c0a91229004e232801281a3049c34681270f661ea406882c1041e0b343c541a5892e)))) (q (q (ReplayFast.packedGroup 6 0x110c0ef829d00510346026849f071e0b72063c481053d00460088182817f004415940bb80220392058c011030902a600880a8815f00441a24029802200a2053c40905920b1c3c7402f805e0352051c0d1090d025623283108127125c0fe409189360fd2042c4a304c501f6251826680cb128c13240638986096a030c4a302e1017e22b8a00809b127c53a404b86f60dd422140398702167c2bc858704d900de1178a67013603d405840278046009c0a14009828e002201ac4a3048e099a019c3a708ea0e7a015c2d7055d002601580b9001100b61148156802300b400886510826195a00bc4c7133d005626081788023005c0088039057a116433f81d30c420b1c21d81c904f2089c00a860d08ca01442d484a7095e14f40cc8652802300e42fe80170452005401c860d007217f401c804b00be00440318235006e06044d680370066246401a894b05620b8c032814b1325012e016864e8073005401680170022018402f806300960a5c01c823500fa0ac420985fb0c1608a414189c28073012c06b8459057a19fc0e9804c802b005401c807d0097104c025407d81ae0136209804c8073005401c801708ca17f430c833b0c41019600b85d707fa17ba028c23b07f500e601a8037057e122c13c4017802200b430284130c0d005601a803709460ab44f74011802a005c00885fc802f00b400a8011082617ea00ac015005a193c016862f002e182c01c806100be018c0328617050618fc020c39104b9005e1658050802b104c318849b002a18340c08017056217bc31080ef0082190a00bc0150c1a18c401a803700fa253200ac039006a005c00a803705760b2c2f782610c42050c321861905ae0b1409d898280fb03bc2f7407988f6289a038c18102a5004615e8010808304ec1ff4039808200e202ac9131292051c4a340518096049c026c02d0c3d012e01686168083186c32b863505961844141806300c20a5c01a83030562254201cc61b0c6a195c0938622805b128413f401183a2116433f400d808e010c22084390449002e18086ae800b07bc512400185a203fc0028001001606c41ac88da80170004002800b000206c4006800505a2034c2038085005a23641ee8010805b0d64002401180a201340d583e907de0d644438871118a2bb40c9824d03c60242005c00b07d20fbc0918359119d00360008005162e002e1ac88c48003001416880d3080e137404283e907da0004485800b163a04ac43d8a9d115e028c3dc88a4801700040af89090016021416880d3080e242c05f83e907da063444c802d13fe144c185835f007221ea005c2d101a6101c002808505be2c42000c2d101a6101c0428011010a000400282d101a6101c26e815f008204741f483ed009600b426c805509ca13e42ab830b05a2034c203815f010a0f74483834706be21e40a580930016003409283b1061d012e042800107ba001416880d3080e13740af8041023a0a041f483ed161a2c74095830b012a01c443c834709b2139403c400185a20fa41f684fd01a60b4420384dd000a057c0004039810a052c0ba40018082021408e828105a2101c01c83e907da2bcc185805d00de0d7c58f807109b201542728561070e241c43c8079012a22b40a580930096000444083a901c6228a03cc14715b501c6016802f00560464434404186b2031a008c0af014e2c7c03e8b22800b0b4406980710022021405d840709ba0fa41f6830b02060d1c1af887710f621e4439804109760f7405f80050f7221a40168134800b21dc020887b10d60ea431c800480e310fc1f4843107d60fbc0d581b7037206cc0d888dd118e23440c981f31629004604282d100e200440a58147111613b4454401185a2034c20380710022021405c802b01761374278831311dd01c60088085017200ac05d82d101a6101c26e83e907da01c403c889915e60c2c081806f068e242454e89ff115e139c0a3815a80f3021405c802b05a20fa403c81470206101c1f483ed15e60c2c0378347012a04d402088a10f72225204ac897153a22b203cc4bb00f20212038c011010a02e401580bb05a2034c20384dd029613c403884bb00f317c4334407180e22422008c08501760b44069840709ba0fa408b8b0d002223d40388103121101c60dc8085029602e401582d1008227fc273802b09b213e41f483ef07da2bcc1858071068e024c04a800b03c603c40c982508023021416880d3080e045c586814b017200ac05d84dd00720fac1ee88f1097606e403c815f120e010426c84f900220ec4579807115f610044244011886e10f400888a3008a038c1be415f89e20b4203cc08502960b440698407017208c403c84f1120d01e603c802b07d20fb44ff84e709fa024a08bc085017200ac05d82d101a6101c1f483ed15e60c2c081806f068e2a741188079028e024c273811713fe24241ee8906822f045c0dc820081a70b4419a80d282b7024c02580791106085445740d385a20fa41f6843101a610f41b3830a823321bc58b8872822f06e40d988f1162e232a069c2d1051a243447f82e111cd031e020803f11ad02ee08e811b11e9029e05f81f4810b02140ad808509e60b8c43f408585a213cc43e84ef116a22fc1f483ed010a02ec4368b1d1185021627d80a7010a22cc01f88bf065622c40d9802f018e136c28f82e7116e22cc0d983e90206) (q (ReplayFast.packedGroup 6 0x55e0f38156832b0b141638712830f10c421e836481a71d443b682c70e1900a652980288127000c15881b3031e128422880d300b60654166846103a627cc1578137046e07740ef84a9092e28041fb82f5089a17342e5854d030e024c208883c83bf18ec216864483bb18a4216862c81a70b3415880770366063c2508451027e0fa414e83f706a2034c014843b02820a9a0eac391024906ce15883db00ed06c652f8150831f0b341244175867a11840d8815081e31b14363868b02ea17342a6856701e219ec25186b708261b0c22881a50d5905d61ae86b681e3126414184b30d8212f41db86b680ab170402a400f8412003a074c17501e206cc11b818f0b9627940748acd0cb503a607881d501ae063c2e589e502ea03a4330418f83aa03c40d98a55146a1a420bac0f103aa063c0ee80d70da2035c36281750d65077634784130d21075634986d703aa03c20ecc39102560d82078c2430d3a1a0c35081b309121a8c26785cd0826153434f84510d3603c434b41b3848606cc34181d9020e0b2435141d9848606cc35081d9092e1a5a0ecc1b304861a740d982430d321a0c35084ad091a0edc351835d0b9a15cc2b38411097a06b413983af08d106ce0d982c50dae075609386b4821304240b341b389121a4c348844d0b9a153434484130d1e11440d2868683630e0409985ce802300441a44133888e156c0ea834a81e30e4424b80f080db01b40994025804a007c0f041af876227d41ae41ab87620db41ae417988d605e20d1c49b093e19f206dc1cf01b5067625984af09621e8a0ccc34108ce0df20c8c2c70e2106362c383e080c715fc2c1855b0a4628cc1a6822308da018a0c2c683030708e4259836082f302b44ee40918ab615ec26b809082eb126c18f417193ea05ba0adc2c9020d055e1f980be826b04ec21641298276049207dc8fd1206050a00ac1cd089e0052063c9e50af604ec07083d50856031a05fc65f0e121c1c23087030dfe05442e685cb0a9a15ec37980af87760e444f58a63092e0bf2048c33d088e0e0409a83d6805711bc1364003815e1ebc16680af00060b2c38b861d04860ac412482a3055e0a940ef86e7026e00ac030813f016100ae3ca80910055000e05780030e9502be00182b1015e0d1c05f80fb07b601dc09440fb815e0d1c16683db009d02fe1a382cd01f60b2c0d48a31026e1c2c42b80bf00561d1a07dc0030f0502be00180af0f0602bc15882cd027e092450681a91462077c408865901620182057c0fb095a000c3bd875d0252000c3ba82b10eca0e44166813f0492185405784570982069c250815701a61e0450d83e7046e0b5209fc24b027e0a920abc615015e069c250846701a503ee15882cd04920b2c121804f141a06a451882691436077c09f83db00c203ec0588049081503ee05884110ca9000e1668002817f02041c0881081231e541c087b280570cf40ba4003856200ac2508451049a2a04242800310ae2a2c41b83ad0722024417387bd04720fdc17a83a512aa22344a8856304ea1382048c2b10056000c42b8837072209341d684a11516121403b83db1502114404880bf0f79024615884a1012201da05fc23907ee1c2c17a835f074a2554446894f1226158c2b684e103ce14b413a825280070ac4126848500562a042508451017e000c1c8842907ee0bd41ce856b0b7e03ec349814b850612b425e40fb885203bc1e389588123114407d400385620244015807707b61284228800301f7074c4f8835f07ed000e31b824900ee114425083f7053a1bdc1a8800305460a9c12580e5828200a2001c637034e10ec0ec80d300061cd205fc02b0942114405f40038452000a048c02b08a2128404880bf904e1b1c3d7842901de056a048c2b100560bac173807707b60dcc1268a8109421144048879b0d6a08e414180bf0a520fdc1af899b04aa052c48f40bf8f3612b414185b9097a0edc40e40918492069c21480910c3a0d0420887bb08ce034c09f80be81230e442608239050612b416a8321084e0f0a015c091106602440ab886501ca1edc141845903a6093415886d307b603ec07784c912a6122401541578122219407287b7095a08e424c8855098211640e9883308521b4c1c880ef074228042b1821910c50246072845903a609342098091081a280443340919022215c19e845903a60ac441b820d0ad20eb404840e581ca2154209885681cb05e411c80e510ca0a0c25682b10da6093441980ef033a223457788e881cb12741f28179098205c41c880e508520a0c25684d281cb055c0b881790722060424e83e50472130412683ad04b2149c27084b501c905e60bc83910f3505e63cd815705621edc0c087bd093e0934214840f0f7605e43ca8457140207740cb83c7136105e617b8593065d05d622484c10396118c11484710b4a15ec122859a82e3104c41b415b893e08e414184ad02b5057e51181a282b712f42dc85650a5200cc534825682af1c24209870a82a701bc52441518952132a09ac3e3028e0bea095c423083e0f12092c9fb01fd048e1b480fe823303fc50f84d10b0229aa007c1af001d045e25980ff0b0212fc1c883d30846109c26683370b9503fe2e8816e81f308fc09d82a081eb198434081510d4103c61dd830481b7167c09d80da81cb211c209884a81c7130419840d581f200940c840d388a6) (ReplayFast.packedGroup 6 0x206a038c6fb0df21264230844d0b9a172c2a6857b033a1bba026c24b0fa9007e05186fd1096000c24c87dd04760734420813b01d60a7a008c01101460344258804d0726117c2c38071076e0f840698461003e04d424b874e81a70b3415883c7090a25640a2822480e312c425f8461044a095c09b8093059a0ac4152877d046e12540ec8762809b0d740aa85cc8023028c02880d10022126400f80a309320edc1ae85cd0a9a159c026814b0f2d00b60ff87de803f12c41db839308be16dc2c383df065612f420880d2802300441ae85cd0a9a01344128b030449004604982cd0562063c0cb846106ba07d42e785cd0ba2148c2a684d7009a004400f80db00e20f84112842502ee051c376880d085606040f640118682115c00888310dea00b439940db87720ed41ae85cd0a9a01342e884d70b9e148c2c881f508c2007c038842502ee18943768627101a10ac19f89e1082a07ac2a140718e02214c038880481a712c41c9845f0b0e0f840b5846106ba08940bb83610b9a04e419f85730201034602880a3000603443c186130c1e1dd4370875709560edc063813b039a15c42c485b915ea2a341f083df0b060c740b6816b14660a7c2c78477097a106414540d18006028c06984ab0932036c068849901dd036e051800301a60edc3f184c3078e209c10b81a881a7215c3fb82630e1503461c9823b02760912060c1cd047604ec29c829e812b093c2e6405181a2036c1a080a3033603040a4809508c2014204ac7670ea21c34069813b012a0492028c15900a211ec12a84a9079604a2028c4cb0b9a172c2a6857b00a212640ce825b0f8d06761dd839114c60bf44f540518fb6014439d41598faa1cdc1fe883e829301d422d81d31406024c4fc8a0108ba04dc13a819d0b9615ec531881b08222062060c341033607cc230835d0b9a17442a684d702b203040aa8225026a0f8412b874f028a05220aac54d02aa1d84123877282b30d742e685670ae6153423084b102b201341db8499097a105c208828904320e4c112817706c204e419f8100843309a43e441f380ea116c0e98a03012627e4500845d026e06742e685cb0a9a15ec2d0815582aa01343b884130ee5055618a882481a3036c1a080a30006066c068884b0eda21043ee873d093204ec11d837901d7088c40e853b050a03aa068c2bd15062a0406887570f061dd43b2827d0afa104c0f4877e81a32a0c11183c701de130c11d88fb02aa12ac24180d11466209c39a813b06f1055642b883704fa172402640ef84461f8c3fb87d3098212ac077804d069e08642b184bd072e1044213833f0ade105c068823d0201036e05180db00a60a3c0f9825302aa1dac3b38759012211320aac46102aa12a402887290e6e02440a84155907e200439d844702a9094e12a87d50f82024451341f388c20d742e884d704a6095c1db826d06ee07cc09a875a84af1d5409a877284a70d742e6856708c212c412983b70932052c1bb878500a20972129c4b104a6014409a874084a7095c3f0405388b20adc16683db00a60aba123c38f03d10566258835d0b9a153402687d100a21cca06dc0a300060a3c06d884b0eda210440187dd0e7a126411d813b067a111c0e7846304a6056206dc0db0f061dd401c875c81b709e406d880710220e4c09d84ab048e0f5206dc279057a036c1db83c707b6276a06dc23b10ae036c3a342798fc61f1401c87f6803f05cc539801e8123173c2e580910ba1098e11d81cd02760a7c51b8af4848b091457a41098962098a00fc09d013e041400f8067021109d641f826f882620ea101c79d1026049c41f40638892073409d8203067a023c031425b80a21cb200ac33d04b60052134c0510e5d099e252885684cb209406b879684c712a425987a482ab04ec19e825b02a9097639581350e51096e239825284b3137c3f84257884a1f0a12ac4a909621f6a0ffc1ff10a5094e23e847908fe09141ec41a9847606a2125c0d70f3906a607783ce806f0b3c01b40a386e6028c1258461059a0c040d48137102a10b440f425186820042125c0a30126020418082aa848f08ec24c824589860c8a101c393040508e61b88166816b0b340d4400f816a003a0c3c00105ea061a118c7d1076e1f1a060c0c107760ec43b540c18ebe0edc3b1403d807a00ec498407f80fe0302117c2e7010907861d886bc823f0a6c35941138226047c4af410f8236043c4b5419d833a132a088c11112c505f60be83bb07621cea0bec733076e1cb20bdc17b03c205f404240838886020c0bd422588c210b2111c26f103a0edc1d88836843f1b5c35a86a3024e1a4a10cc3910781085622f85868117022c0a1420d86860bca080c481020102ee25180ba814702040518372841311ac1df80b2814f029c10487f705861ef2104c0a70e8d080627b85f683ff035c3d541fd92b6269c0a2898a81d30984074806483f3168c23841f5888a112405f40c181ba050a05bc0b70181003e088800e8053092409f8028815302a403241f38e9a0e043a9400f84ee003a0f7c11b141d079e4ab8145130d077e2198a4a83bb10bc0ff41d7935626440a2895c836725a44e8827b137101ce0fc8072807f00f401f40b7817a02da060c0b7018206ca01fc03f007624ba0e8c43503ae0744064410d90b2020205bc0b7021a24fa043c1db010e087a0d9c0b51271))) (q (q (ReplayFast.packedGroup 6 0xe0418c807880c3076c04380c5044101764e681b513a9016e0ab800d0ced0166186819c80a70af40d040238982076200ec0110d45005e19e804500f10036006801707e20ac40c7841300461aca00bc00d003a01640298017008d0166158800d031e01640498107031e0b3409f805b016901663588023859a020a00bc003014611841588381067a01e40998599106202fc07e81b1045204dc2c68730801b0ac4166813f001a008c02c80770126005c1ed405981460ac4166824900ba018400184610022068c04b805902a9025e1c88461095210a402089eb0382104c0dc811b082e0e142f385e914590176158805d059a0924362808380220186518806101690176158805d059a092415282af00c200440cd405d84860044078405b8282005c03040598722000c0c1869080af112c07f404f8252128c38d872309561c9451384130b9a1c842a68451034a1c62026c497096612fc0ec826b0081012605181a7023d010e02186e8808f1ffc02487270ffa011c165804c8093011c3fe84130ff2174c57f8a1d08a2128402482050316057c233840a80931fec20887fc808f00443524045867a0e0409940438dc6035c37a4037904e00a60c3801d8d5a00a4008882500861cbc3cb8827059229542e78411104602d42cc8525003a063c23286f100c2072c2248229024201dc23880a107b60dfc01b8198803b0ab400e40438d5a0b2c0084037855a128c166813f001a063c50b8a3105e210d41fb806080530eac00ec0110d5900360068028803700340544019801a02ea00bc00d0161003e505800d835200440068243003a012402182b501f60562006c0570032003c04b80590036003416d816101ee013a006c00d05c6026a006c00f00b6015c00682350086011404d82e901a5003600e82cf0019003e0d480110086003c15c8036801f06a400882b9010602cc16c82d7003a011c022804301b6028c02c805d079a04941ee800f002d03ee21d844106f902ce04d80838352004415c82db05d2077a027c1a9008601140b382d300a900760d4801101060074027819e8137016402b8043008a016c02e80fb02cd013e0c080470036006402184c70286115417582e90136077a00ec1a90302028c008837f00360074121804f025a129c0d9800308c202ca0c0c05900ae016c02e81dd05b6060416981a900aa07f41ad8b1883bf011402182eb01a5077616680fa83a711840fc41c1842a0f7a059c9f5099500360248043001a02ca0d9c1b30c660edc31441b388520ec431d41a9840206a42f28137000608942f141a98be602d404984130bd504b626283950259069e21481e080f315fc2e7807907a5055600886808253004407740f9849a0042070c13b025203fc23d84810b020384215842309a9026616284b301fe1604070842b0846150407c4075858a1e4a002c099000a01d2083c21b012501c61c8807081df19cc083866301ae19c2069c04701a6055430040d381a60ba4077419d896219ac1c983988337104c361410d821a1a0c1638662832f1c4c25c8740830f09943e4410f821e1a52073c1270dcd000600080e6800b0004002409980020262039c00100e5001e0008006810f0004043415b8002106a025c001009502260008088829f000455740c58002031206fc00101bd04b6000849282130424359412b84061f52090c2290421043e34280d70d510436162815a802b04ec00a4029849200a2084c68701ae1a5a065c6a1058a1a42064c00100aa04e404c807d88de043a03ac1f703e101ae1b08421025500061e3800107d60fa40868911029e0ec421486bd0002044c47f40018d9e131c000848f002201d40cd4001800205a4035837f034e0424051846114f6132a035c07d00ea0004065818707b5000603e806b00ea138c263800105da05840904001962e0004470406b80fa131c03a80c90a6204b4447806b09d2048609086ce819322d458884ea80fb131c03a807d091e0fa41f780c9032d01f6247807d00221b3a0a7c3e907d6053a064c0c900c9066e0e0822e82af19e433a81270d01000600083e910ea055c46440c980020bd421883ef03860322041c05d00ae0e32039c073010506361c5838901f5060600d805901ed0516214823082270aec00841118136101410440e781ce106a087c997129e05144bb40eb8226043c088899c81cb07740ef837c8053039401440d381d6034a0acc2a9054505560aa81b312da09dc4dd40cd8e0208a43a04099819a02620aac1b304e609c44b24099800a0262075c20701d503be4e880ef1389003e4cb899512c2003c49b4113823a044a080c9a5020226220a5c4130f99049609289cc829326844c1814512a904e60f389a28243048445c40db93a625c44e580db128504964ea8973128a003c4df4101828e249a077c94112da003c4dd40eb841624ea068c925130e051c06840db801e26f2069cad912790016066800506c503464d584c71345005e00b899a8183115c128407188be0632028c0c70b9501363df80d70f21007e0f485cc80230144008801f0eda1dac3b3844d0b9601340638750809b1dac04984130ed1007e051801f00e2034406984a9093201340608461089a17342e5854d0af606743e340d38fb60e8c3d240d181260b34158818f090a065c068826f0932118422685cd0b9615342bd8413033a205a068c84513da) (ReplayFast.packedGroup 6 0x119416382c90f12132c1c8801e8013013c0cb80510899001e0018007009e03840cb400788a2000400184a3095211941a985cd0b961534143857b015e04aa002c001000612a400380ef08ca001402d84a3057600342098009021a0424266800f0b990026254869f0d86021c3584005801a0024001800109520014043839a8013000c00380ef08ca000434d86970852126425484bf072205440048094800f001c0018013021e004c000800b000e024c20986a68027030400181090002002c02d846107361264254808707220612005c0010006002c25482cb02120e6c22680870722173420981e90d3d001e0068006801f1144000842906420bfc14080ed01d1002623e847f00d5001e00580070006000400480d70d16001c005801700050026000800302ea1a6a003c0030002028c14c81ab08261aea002c10900070014001821e800b028c0028007011e078c1a3800107020024209800f0026054c0678339125a0edc423811300ed004e49589b514e6027c0b9809d00d2019c0eb80210326035412f8076801f00141a383da80130014000817f0826287442a8039108d001e008800700060004209800f0012049c12c400f89be20ca003c00300021bac07386f6800b000c1838007001e000400a8007001e004c15e800300ee006400240138026007401286b50dee04ec0e6879b0b1e14fc2c08af710390096001821f0002049c250845702761e9c57a82870af9007600080159066049c04b401384ce00da007c00700061fc43e287e300061fac3518001001e067c00c87d30dd610a41c880130a4215f42c58a6307a60f843ee842b028e00ac0c4401383d20002007c0030039001e2098000800b004410f4001800e001400680010195001e00086d6800b000436b800d000200143628001000e1a8435486b30d22045c18f81550936227400c86d0800f020400380ff0b020e441e9841d03aa05bc2e589e50b9e16642b584610002003c23883850d4203d4354813d049a128c009804900ad004e1ee811500660e8417a849b05f21b42007c081000e03fc26b8461000206dc23783df14fa0cb41de80bd0bda17c4516400780021aca002c4610102111c1c0800501fe020c19e8233024616042ae8031064e05dc03c834d07a60f7c53e8599011a11f405c811d01fa038c11381b70392079453689f10bfd0016362800181f2055400a8001000a0034007800707b62272007c80501c21f0a003c005002a02040078091010200542308005001e173c2cc80fd0702000407c815505761c0406682cf000d003e50f81190765002626f8096800f023c49080cf13ad00160068001002a11840408007000a111c1c0833d012201e451383c90ab6166423d847905f603f409780e3011a089c0e489f10dc9001e00a83d10135001603a87c28003003400a8081000200140b480a7000e03843e88a430fb5001e0148a43107d0016000800d002a00140538007026e002404d87ad00261d02004c0e103aa1f42003c0f902aa003415d80a7033e00d40a482d900f900161e3800701f205540cf8001001a115c00a82bb010200941aa8009014e04140f180c301420234076846102aa05941bd804b02de01cc00281c90b9e0bb41498525001e0c6c4ec802702fa05b40b583dd042600bc4d9400981f205540cf802506be002400387b901da003400a82bb0102059c16082d705b205bc05b85cd0ba2153426b803b007a05c41f08383008a26044bd898f036a00fa022cb030066275402e803f806207ba01dc01501f205540cf835f011a000400682bb0102009c1ee817d007e24cc4bf8979131a00ec1158031064a07ba01fcb03035e25c406c8942804f05bc2e5850d029a2c0c52187a5107e02643ed40258012001c00080f902aa067c006845705760204068810107ba0ccc0128019014e040c0e282d902ca0392012c7b9004e02ac025802507f205ea013c16705b2071c558822902f9002600380f902aa067c000800d08ae0aec01380dd043a2a7403f808b00de0d94184801900da05841764007801a115c00380dd06de056a003c0f902aa067c0de835b06ae0dfc3dc8001002a118415d8081020208e416082d705b203ac10781c7036a0a44299817d045a08a455881fb014a0dc401f87ef14fa25bc19689850012248a000c0f902aa067c22b82bb059e0004003801a806b01541ad8138803711ac05681670f7201541ad80c8800f0b3c07c8155033e115c15d84a305d60ba40a780ad06d6001c23580df00c20984032801b05ca03cc24883170419001e2468163096e017c088808506ae0742000c0f902aa003401382cf08ae0aec251846b02b60224003800101ba00d400d82e7052a02b40bc818d0221005607c8155002a215c0cf88370722000c3fb813b09861ef411f80450e16006443283e50936212c25a89df15e901163de80030fee215c09d8837039a163c29f858114c5005600187f7002a04ec42b40159022000c3fb84c30102215c19e87bd002a0b3c3a384630089005640887bd10ae0cf400187f70986020403180150e16014c3a38045839e042c29e804502ba2192031c81100061fdc231874700a61c2c031884a813700343f040978f6e1a3c3d084610f56003409a878c806b037401a81c300c902160df81bb0109021e1c8845f0ac6125c21481270082008c1d081b9047609040984083867a)) (q (ReplayFast.packedGroup 3 0xdc22680910b96011c22b819f018e05142268091008e11843378169059e006c09b82250f8d00260008003057610a4004800b08a2128c22685cd050e04aa004c4970952008c1c88041046e117c14080650ac60bba003c003014600140008007001210a40078013032e06541648788802701342098096801f125c254800b072201c407f81d50ad60bf2005c413005900260008003006e0024070814a800f000400180a305760014254807707b600640038461008600dc22684490b9e149400480e1009e072c114841100f6074c0d680a106fe06643e3814500b100260c88ac505921e1a003c0010006028c25480070012) (ReplayFast.packedGroup 0 0x4008800480030034000800301460aec00280070012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16533 : (runProg 6 (evenMask 217) (s16533,get4 s16533 0) p16533).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 29] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  intro h30 h46 h52 h56 h64 h78 h79 h91 h96 h103 h106 h111 h124 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u47 := (R u111 Z2401 111)
  have u112 := (R u111 (R u103 (R u79 Z2436 79) 103) 111)
  have u109 := (R u111 (R u103 (R u79 Z2442 79) 103) 111)
  have u107 := (R u111 (R u103 (R u79 Z2445 79) 103) 111)
  have u127 := (R u111 (R u103 (R u79 Z2447 79) 103) 111)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u128 (R (R (R (R Z3311 u112 112) u120 120) u124 124) u127 127) 128)
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have good : Claims4 f s16533 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5677 u107 107) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1127,(R u52 Z2623 52),(R Z4196 u91 91)⟩,⟨⟨(R u65 Z207 65),Z6078,(R u65 Z207 65),(R u65 Z207 65)⟩,Z1394,(R u57 Z2928 57),(R (R Z4796 u78 78) u124 124)⟩,⟨⟨(R Z514 u15 15),Z6581,(R Z514 u15 15),(R Z514 u15 15)⟩,Z1744,Z3422,(R (R Z5169 u109 109) u124 124)⟩,⟨⟨Z882,Z7348,Z882,Z882⟩,(R u56 Z2044 56),Z3739,(R Z5411 u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5762 u106 106) u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1179,(R u53 Z2727 53),(R Z4410 u124 124)⟩,⟨⟨Z281,Z6206,Z281,Z281⟩,Z1473,(R u126 (R u121 Z2977 121) 126),(R (R Z4823 u78 78) u124 124)⟩,⟨⟨(R u68 Z574 68),(R Z6839 u30 30),(R u68 Z574 68),(R u68 Z574 68)⟩,(R u52 (R u4 Z1828 4) 52),Z3530,Z5229⟩,⟨⟨Z941,(R Z7444 u30 30),Z941,Z941⟩,(R Z2159 u46 46),Z3823,(R (R Z5475 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z5795 u107 107) u109 109) u127 127),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u57 Z1254 57),(R u117 Z2751 117),(R Z4628 u109 109)⟩,⟨⟨(R u4 Z353 4),Z6330,(R u4 Z353 4),(R u4 Z353 4)⟩,Z1553,(R u57 (R u53 Z3122 53) 57),(R (R (R Z4876 u78 78) u109 109) u112 112)⟩,⟨⟨(R u79 Z639 79),(R Z6992 u30 30),(R u79 Z639 79),(R u79 Z639 79)⟩,(R u117 (R u103 Z1900 103) 117),Z3596,(R (R Z5289 u109 109) u124 124)⟩,⟨⟨(R u68 Z1008 68),Z7600,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2264,Z3866,(R Z5523 u107 107)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z5851 u112 112) u124 124) u127 127),(R u68 Z165 68),(R u68 Z165 68)⟩,Z1335,(R u56 (R u53 Z2808 53) 56),(R (R Z4765 u78 78) u124 124)⟩,⟨⟨(R u65 Z422 65),(R Z6454 u30 30),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u128 (R u96 Z1647 96) 128),Z3357,(R Z5087 u127 127)⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R Z7192 u30 30),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,Z1969,Z3696,(R (R Z5374 u106 106) u109 109)⟩,⟨Z1070,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z4012 u78 78) u106 106),(R (R Z5563 u109 109) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5687 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1135,(R Z2661 u116 116),(R Z4288 u112 112)⟩,⟨⟨(R u65 Z218 65),Z6122,(R u65 Z218 65),(R u65 Z218 65)⟩,Z1410,(R u121 Z2934 121),(R (R (R Z4804 u78 78) u91 91) u107 107)⟩,⟨⟨(R (R Z543 u91 91) u107 107),Z6634,(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,(R Z1762 u106 106),Z3428,(R Z5182 u127 127)⟩,⟨⟨Z890,(R Z7357 u30 30),Z890,Z890⟩,(R u103 Z2057 103),Z3759,(R (R Z5423 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5768 u106 106) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u56 Z1186 56),(R u53 Z2732 53),(R (R Z4556 u106 106) u107 107)⟩,⟨⟨(R (R Z307 u15 15) u39 39),Z6250,(R (R Z307 u15 15) u39 39),(R (R Z307 u15 15) u39 39)⟩,(R Z1498 u125 125),(R u57 Z3000 57),(R (R Z4846 u78 78) u124 124)⟩,⟨⟨(R u68 Z583 68),(R (R Z6844 u30 30) u46 46),(R u68 Z583 68),(R u68 Z583 68)⟩,(R u4 Z1836 4),Z3564,(R Z5249 u107 107)⟩,⟨⟨(R Z969 u91 91),(R Z7457 u46 46),(R Z969 u91 91),(R Z969 u91 91)⟩,Z2198,Z3830,(R (R (R Z5481 u91 91) u109 109) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5808 u107 107) u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R u121 Z1279 121),(R u56 (R u53 Z2757 53) 56),(R (R Z4664 u112 112) u124 124)⟩,⟨⟨(R u68 Z367 68),(R Z6362 u30 30),(R u68 Z367 68),(R u68 Z367 68)⟩,Z1571,(R u126 (R Z3209 u125 125) 126),(R (R Z4883 u78 78) u112 112)⟩,⟨⟨Z657,(R Z7072 u30 30),Z657,Z657⟩,Z1937,Z3633,(R (R Z5320 u91 91) u112 112)⟩,⟨⟨Z1023,(R Z7645 u30 30),Z1023,Z1023⟩,(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124),Z3881,(R (R Z5543 u106 106) u109 109)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5958,(R u68 Z169 68),(R u68 Z169 68)⟩,Z1340,(R u117 Z2845 117),(R (R Z4774 u78 78) u106 106)⟩,⟨⟨(R u65 Z431 65),(R Z6493 u30 30),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u128 (R u96 Z1651 96) 128),Z3376,(R Z5105 u106 106)⟩,⟨⟨Z758,(R Z7238 u30 30),Z758,Z758⟩,(R u103 Z2004 103),Z3712,(R Z5384 u107 107)⟩,⟨(R Z1098 u30 30),(R u121 (R u117 Z2538 117) 121),(R Z4027 u78 78),(R (R Z5569 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5706 u124 124) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1153,(R u56 (R u52 Z2671 52) 56),(R Z4310 u127 127)⟩,⟨⟨Z249,(R Z6131 u30 30),Z249,Z249⟩,(R Z1420 u32 32),(R u121 Z2944 121),(R (R (R Z4810 u78 78) u91 91) u124 124)⟩,⟨⟨(R u4 Z554 4),(R Z6674 u46 46),(R u4 Z554 4),(R u4 Z554 4)⟩,(R Z1788 u39 39),Z3470,(R (R Z5212 u91 91) u106 106)⟩,⟨⟨Z911,(R Z7384 u46 46),Z911,Z911⟩,(R u57 Z2089 57),Z3780,(R (R Z5444 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5776 u106 106) u124 124),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R u96 Z1219 96),(R u117 Z2738 117),(R (R Z4578 u106 106) u124 124)⟩,⟨⟨(R u4 Z335 4),Z6294,(R u4 Z335 4),(R u4 Z335 4)⟩,(R u126 (R u96 Z1530 96) 126),(R u57 Z3011 57),(R (R Z4862 u78 78) u106 106)⟩,⟨⟨(R u68 Z590 68),Z6912,(R u68 Z590 68),(R u68 Z590 68)⟩,(R u68 Z1851 68),Z3581,(R Z5271 u106 106)⟩,⟨⟨(R u52 (R u4 Z980 4) 52),(R Z7526 u30 30),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,Z2243,Z3840,(R (R (R Z5491 u91 91) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z5822 u109 109) u112 112) u127 127),(R u4 Z155 4),(R u4 Z155 4)⟩,Z1302,(R u126 (R u117 Z2784 117) 126),(R Z4690 u127 127)⟩,⟨⟨(R u68 Z378 68),Z6406,(R u68 Z378 68),(R u68 Z378 68)⟩,(R u79 Z1593 79),(R (R Z3235 u47 47) u64 64),(R (R Z4891 u78 78) u124 124)⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R Z7118 u30 30),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,Z1955,Z3644,(R Z5331 u107 107)⟩,⟨⟨(R u117 Z1053 117),(R Z7688 u30 30),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2313,Z3885,(R (R Z5548 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5978,(R u68 Z173 68),(R u68 Z173 68)⟩,Z1346,(R (R u56 Z2883 56) u64 64),(R (R Z4781 u78 78) u124 124)⟩,⟨⟨Z461,Z6510,Z461,Z461⟩,(R u65 Z1689 65),Z3385,(R (R Z5149 u106 106) u109 109)⟩,⟨⟨(R Z780 u15 15),(R Z7251 u30 30),(R Z780 u15 15),(R Z780 u15 15)⟩,(R u111 (R u103 Z2012 103) 111),Z3718,(R Z5391 u109 109)⟩,⟨Z1108,Z2560,(R (R Z4039 u78 78) u124 124),(R Z5576 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5756 u106 106) u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1174,(R u56 (R u52 Z2684 52) 56),(R (R Z4358 u91 91) u124 124)⟩,⟨⟨(R Z276 u78 78),Z6150,(R Z276 u78 78),(R Z276 u78 78)⟩,(R Z1469 u30 30),(R u57 Z2950 57),(R (R Z4817 u78 78) u107 107)⟩,⟨⟨(R u4 Z561 4),Z6794,(R u4 Z561 4),(R u4 Z561 4)⟩,(R Z1815 u107 107),Z3493,(R Z5225 u106 106)⟩,⟨⟨Z917,Z7428,Z917,Z917⟩,Z2151,Z3799,(R (R (R Z5466 u91 91) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z5789 u107 107) u109 109) u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R u57 Z1239 57),(R u117 Z2744 117),(R (R Z4609 u107 107) u124 124)⟩,⟨⟨(R u4 Z345 4),(R Z6310 u30 30),(R u4 Z345 4),(R u4 Z345 4)⟩,(R u96 Z1537 96),(R u52 Z3066 52),(R (R (R Z4869 u78 78) u107 107) u112 112)⟩,⟨⟨Z606,Z6940,Z606,Z606⟩,(R u68 Z1862 68),Z3591,(R (R Z5278 u107 107) u112 112)⟩,⟨⟨(R u52 (R u4 Z990 4) 52),(R Z7578 u30 30),(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,Z2249,Z3859,(R (R Z5500 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5838 u112 112),(R u68 Z161 68),(R u68 Z161 68)⟩,(R Z1313 u30 30),(R u126 (R u117 Z2788 117) 126),(R (R Z4728 u124 124) u127 127)⟩,⟨⟨(R u1 Z398 1),Z6426,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u128 (R u96 Z1641 96) 128),Z3351,(R Z5066 u112 112)⟩,⟨⟨(R u79 Z739 79),(R Z7132 u30 30),(R u79 Z739 79),(R u79 Z739 79)⟩,Z1963,Z3671,(R Z5354 u107 107)⟩,⟨⟨(R u117 Z1064 117),(R Z7736 u30 30),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R Z2320 u46 46),(R Z3996 u78 78),(R Z5554 u107 107)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z6006,(R u1 Z180 1),(R u1 Z180 1)⟩,Z1351,(R u57 Z2920 57),(R (R Z4789 u78 78) u106 106)⟩,⟨⟨(R Z490 u106 106),(R Z6546 u30 30),(R Z490 u106 106),(R Z490 u106 106)⟩,Z1734,Z3413,(R (R Z5157 u107 107) u109 109)⟩,⟨⟨(R u65 Z840 65),Z7337,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u103 Z2022 103),Z3733,(R (R Z5400 u112 112) u124 124)⟩,⟨Z1121,(R Z2608 u116 116),(R Z4164 u112 112),(R Z5666 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5679 u107 107) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1128,Z2639,(R Z4228 u112 112)⟩,⟨⟨(R u65 Z208 65),Z6082,(R u65 Z208 65),(R u65 Z208 65)⟩,Z1398,(R u57 Z2929 57),(R (R Z4799 u78 78) u91 91)⟩,⟨⟨(R Z515 u15 15),Z6610,(R Z515 u15 15),(R Z515 u15 15)⟩,Z1750,Z3424,(R Z5172 u112 112)⟩,⟨⟨Z885,(R Z7353 u30 30),Z885,Z885⟩,(R u56 Z2047 56),Z3741,(R (R Z5416 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5763 u106 106) u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1180,(R u53 Z2728 53),(R Z4418 u127 127)⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z6210,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,(R Z1495 u125 125),(R u126 (R u121 Z2979 121) 126),(R (R Z4825 u78 78) u127 127)⟩,⟨⟨(R u68 Z577 68),(R Z6840 u30 30),(R u68 Z577 68),(R u68 Z577 68)⟩,(R u4 Z1831 4),Z3531,(R Z5232 u124 124)⟩,⟨⟨(R Z964 u91 91),(R Z7447 u30 30),(R Z964 u91 91),(R Z964 u91 91)⟩,Z2160,Z3826,(R (R Z5476 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z5801 u107 107) u112 112) u127 127),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u121 Z1268 121),(R (R u117 Z2752 117) u125 125),(R (R Z4638 u109 109) u124 124)⟩,⟨⟨(R u68 Z361 68),(R Z6334 u46 46),(R u68 Z361 68),(R u68 Z361 68)⟩,Z1564,(R u57 (R u53 Z3123 53) 57),(R (R Z4877 u78 78) u109 109)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z6995 u30 30),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,(R u117 Z1903 117),Z3613,(R Z5292 u112 112)⟩,⟨⟨(R u68 Z1010 68),(R Z7633 u30 30),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2266,Z3868,(R Z5529 u124 124)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5856 u127 127),(R u68 Z166 68),(R u68 Z166 68)⟩,Z1336,(R u56 (R u53 Z2810 53) 56),(R (R Z4769 u78 78) u91 91)⟩,⟨⟨(R u65 Z424 65),(R Z6455 u30 30),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u128 (R u96 Z1648 96) 128),Z3359,(R (R Z5092 u91 91) u106 106)⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z7197,(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,Z1970,Z3707,(R (R Z5379 u106 106) u124 124)⟩,⟨Z1076,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z4016 u78 78) u107 107),(R (R Z5565 u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5690 u112 112) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1137,(R Z2662 u116 116),Z4290⟩,⟨⟨(R u65 Z219 65),Z6126,(R u65 Z219 65),(R u65 Z219 65)⟩,(R Z1415 u32 32),(R u121 Z2937 121),(R (R (R Z4805 u78 78) u91 91) u109 109)⟩,⟨⟨Z546,Z6654,Z546,Z546⟩,(R Z1763 u106 106),Z3430,(R (R Z5191 u124 124) u127 127)⟩,⟨⟨Z899,(R (R Z7358 u30 30) u46 46),Z899,Z899⟩,(R u103 Z2060 103),Z3760,(R (R Z5424 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z5771 u106 106) u112 112) u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R u56 Z1189 56),(R u53 Z2735 53),(R (R Z4558 u106 106) u109 109)⟩,⟨⟨(R u103 (R u79 Z322 79) 103),(R Z6254 u30 30),(R u103 (R u79 Z322 79) 103),(R u103 (R u79 Z322 79) 103)⟩,(R Z1499 u125 125),(R u57 Z3002 57),(R (R (R Z4859 u78 78) u106 106) u107 107)⟩,⟨⟨(R u68 Z586 68),(R Z6870 u46 46),(R u68 Z586 68),(R u68 Z586 68)⟩,(R u52 (R u4 Z1837 4) 52),Z3566,(R Z5250 u109 109)⟩,⟨⟨Z970,(R Z7475 u46 46),Z970,Z970⟩,(R Z2210 u47 47),Z3833,(R (R Z5482 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z5815 u107 107) u124 124) u127 127),(R u4 Z152 4),(R u4 Z152 4)⟩,(R u121 Z1280 121),(R u53 Z2759 53),(R (R Z4670 u112 112) u127 127)⟩,⟨⟨(R u68 Z371 68),Z6378,(R u68 Z371 68),(R u68 Z371 68)⟩,(R u96 Z1581 96),(R (R Z3232 u47 47) u64 64),(R (R (R Z4886 u78 78) u112 112) u124 124)⟩,⟨⟨Z663,Z7083,Z663,Z663⟩,(R Z1945 u46 46),Z3637,(R (R Z5326 u91 91) u127 127)⟩,⟨⟨(R u53 Z1027 53),(R Z7646 u30 30),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R (R (R Z2292 u106 106) u107 107) u124 124),Z3882,(R (R Z5544 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5962,(R u68 Z170 68),(R u68 Z170 68)⟩,Z1342,(R u117 (R u103 Z2848 103) 117),(R (R Z4776 u78 78) u109 109)⟩,⟨⟨Z436,(R Z6494 u30 30),Z436,Z436⟩,(R u128 (R u96 Z1652 96) 128),Z3380,(R Z5114 u127 127)⟩,⟨⟨Z771,Z7243,Z771,Z771⟩,(R u111 (R u103 Z2008 103) 111),Z3713,(R (R Z5387 u107 107) u124 124)⟩,⟨(R Z1100 u30 30),(R u121 (R u117 Z2544 117) 121),(R Z4028 u78 78),(R (R Z5571 u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5753 u106 106) u107 107) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1155,(R u56 (R u52 Z2677 52) 56),(R Z4311 u127 127)⟩,⟨⟨Z250,Z6138,Z250,Z250⟩,(R u96 Z1431 96),(R (R u121 Z2945 121) u125 125),(R (R (R Z4812 u78 78) u91 91) u127 127)⟩,⟨⟨(R u4 Z555 4),(R Z6738 u30 30),(R u4 Z555 4),(R u4 Z555 4)⟩,Z1789,Z3471,(R (R Z5214 u91 91) u109 109)⟩,⟨⟨Z913,Z7399,Z913,Z913⟩,(R u57 Z2095 57),Z3782,(R (R Z5451 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5778 u106 106) u127 127),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R u96 Z1222 96),(R u117 Z2740 117),(R (R Z4580 u106 106) u124 124)⟩,⟨⟨(R u4 Z339 4),Z6298,(R u4 Z339 4),(R u4 Z339 4)⟩,Z1531,(R u57 Z3012 57),(R (R (R Z4865 u78 78) u106 106) u124 124)⟩,⟨⟨(R u68 Z592 68),Z6926,(R u68 Z592 68),(R u68 Z592 68)⟩,(R u68 Z1853 68),Z3585,(R (R Z5274 u106 106) u124 124)⟩,⟨⟨(R u52 (R u4 Z986 4) 52),Z7533,(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,Z2245,Z3841,(R (R (R Z5493 u91 91) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5825 u109 109) u124 124),(R u4 Z157 4),(R u4 Z157 4)⟩,(R Z1310 u30 30),(R u117 Z2785 117),(R Z4698 u124 124)⟩,⟨⟨Z387,(R Z6410 u30 30),Z387,Z387⟩,(R u128 (R u96 Z1636 96) 128),Z3319,(R (R Z4893 u78 78) u127 127)⟩,⟨⟨(R u79 Z736 79),(R Z7124 u46 46),(R u79 Z736 79),(R u79 Z736 79)⟩,Z1957,Z3645,(R Z5333 u112 112)⟩,⟨⟨(R u117 Z1058 117),(R Z7691 u30 30),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R (R Z2316 u46 46) u47 47),Z3886,(R (R Z5550 u106 106) u127 127)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5986,(R u68 Z174 68),(R u68 Z174 68)⟩,Z1347,(R u57 Z2916 57),(R (R Z4783 u78 78) u127 127)⟩,⟨⟨Z462,Z6513,Z462,Z462⟩,Z1706,Z3386,(R Z5151 u106 106)⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z7252 u30 30),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,(R u103 Z2016 103),Z3719,(R (R Z5394 u109 109) u124 124)⟩,⟨Z1113,(R u52 Z2576 52),(R (R Z4040 u78 78) u124 124),(R Z5578 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5758 u106 106) u107 107) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1176,(R u52 Z2690 52),(R (R Z4366 u91 91) u127 127)⟩,⟨⟨Z277,Z6174,Z277,Z277⟩,(R Z1470 u30 30),(R u57 Z2954 57),(R (R Z4818 u78 78) u109 109)⟩,⟨⟨(R u4 Z563 4),(R Z6796 u30 30),(R u4 Z563 4),(R u4 Z563 4)⟩,Z1818,Z3495,(R Z5226 u107 107)⟩,⟨⟨Z922,(R Z7434 u30 30),Z922,Z922⟩,Z2152,Z3803,(R (R (R Z5472 u91 91) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5790 u107 107) u109 109),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R u57 Z1242 57),(R u117 Z2745 117),(R (R Z4612 u107 107) u124 124)⟩,⟨⟨(R u4 Z347 4),Z6314,(R u4 Z347 4),(R u4 Z347 4)⟩,(R u126 (R u96 Z1539 96) 126),(R u52 Z3072 52),(R (R Z4870 u78 78) u107 107)⟩,⟨⟨Z609,(R Z6961 u30 30),Z609,Z609⟩,(R Z1865 u116 116),Z3593,(R (R Z5282 u107 107) u124 124)⟩,⟨⟨(R u68 Z999 68),(R Z7588 u30 30),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2254,Z3860,(R (R Z5502 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5840 u112 112) u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,Z1328,(R u117 Z2789 117),(R (R Z4753 u78 78) u91 91)⟩,⟨⟨(R u65 Z415 65),Z6430,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u128 (R u96 Z1642 96) 128),Z3352,(R Z5078 u106 106)⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R (R Z7133 u30 30) u46 46),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,Z1965,Z3675,(R Z5355 u109 109)⟩,⟨⟨(R u117 Z1065 117),(R (R Z7759 u30 30) u46 46),(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R (R (R (R Z2396 u78 78) u106 106) u109 109) u112 112),(R (R Z4009 u78 78) u106 106),(R (R Z5556 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z6010,(R u1 Z186 1),(R u1 Z186 1)⟩,Z1358,(R u57 Z2921 57),(R (R Z4791 u78 78) u109 109)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z6549 u30 30),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,Z1735,Z3415,(R (R Z5162 u107 107) u124 124)⟩,⟨⟨(R u65 Z843 65),Z7338,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u111 (R u103 Z2023 103) 111),Z3735,(R (R Z5402 u112 112) u127 127)⟩,⟨Z1123,(R Z2610 u116 116),Z4166,(R Z5667 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5684 u109 109) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1129,Z2659,Z4230⟩,⟨⟨(R u65 Z212 65),Z6110,(R u65 Z212 65),(R u65 Z212 65)⟩,Z1403,(R u121 Z2930 121),(R (R Z4801 u78 78) u91 91)⟩,⟨⟨Z517,(R Z6614 u46 46),Z517,Z517⟩,(R Z1760 u106 106),Z3425,(R (R Z5175 u112 112) u124 124)⟩,⟨⟨Z887,(R Z7354 u30 30),Z887,Z887⟩,(R u56 Z2050 56),Z3756,(R Z5419 u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5765 u106 106) u109 109) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1181,(R u53 Z2729 53),(R Z4501 u124 124)⟩,⟨⟨(R Z304 u39 39),Z6214,(R Z304 u39 39),(R Z304 u39 39)⟩,(R Z1496 u125 125),(R u121 Z2981 121),(R (R Z4839 u78 78) u106 106)⟩,⟨⟨(R u68 Z580 68),(R Z6842 u30 30),(R u68 Z580 68),(R u68 Z580 68)⟩,(R u4 Z1833 4),Z3540,(R Z5234 u127 127)⟩,⟨⟨Z966,(R Z7448 u30 30),Z966,Z966⟩,(R Z2161 u46 46),Z3827,(R (R (R Z5478 u91 91) u107 107) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5804 u107 107) u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u121 Z1270 121),(R u56 (R u53 Z2754 53) 56),(R (R Z4640 u109 109) u124 124)⟩,⟨⟨(R u68 Z365 68),Z6350,(R u68 Z365 68),(R u68 Z365 68)⟩,Z1566,(R u128 (R u126 Z3196 126) 128),(R (R (R Z4880 u78 78) u109 109) u124 124)⟩,⟨⟨Z653,(R Z6996 u30 30),Z653,Z653⟩,(R u117 Z1907 117),Z3620,(R (R Z5295 u112 112) u124 124)⟩,⟨⟨(R u68 Z1013 68),(R Z7643 u30 30),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2267,Z3875,(R Z5531 u127 127)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5861 u124 124) u127 127),(R u68 Z167 68),(R u68 Z167 68)⟩,Z1337,(R u53 Z2821 53),(R Z4770 u78 78)⟩,⟨⟨(R u65 Z427 65),Z6474,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u96 Z1649 96),Z3373,(R (R Z5099 u91 91) u124 124)⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R Z7217 u30 30),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,Z1973,Z3708,(R (R Z5381 u106 106) u127 127)⟩,⟨Z1079,(R u57 (R u53 Z2512 53) 57),(R (R Z4020 u78 78) u109 109),(R Z5566 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5695 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1146,(R u56 (R u52 Z2667 52) 56),(R Z4302 u124 124)⟩,⟨⟨Z228,(R Z6129 u30 30),Z228,Z228⟩,Z1418,(R u121 Z2938 121),(R (R (R Z4806 u78 78) u91 91) u112 112)⟩,⟨⟨(R u4 Z548 4),(R Z6658 u46 46),(R u4 Z548 4),(R u4 Z548 4)⟩,Z1765,Z3452,(R Z5199 u107 107)⟩,⟨⟨Z901,Z7371,Z901,Z901⟩,(R (R Z2082 u112 112) u120 120),Z3762,(R Z5425 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z5773 u106 106) u112 112) u127 127),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R u56 Z1192 56),(R u53 Z2736 53),(R (R Z4560 u106 106) u109 109)⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z6270,(R u103 (R u79 Z327 79) 103),(R u103 (R u79 Z327 79) 103)⟩,(R u96 Z1527 96),(R u57 Z3003 57),(R (R (R Z4860 u78 78) u106 106) u109 109)⟩,⟨⟨(R u68 Z587 68),(R Z6874 u46 46),(R u68 Z587 68),(R u68 Z587 68)⟩,(R u52 (R u4 Z1838 4) 52),Z3570,(R (R Z5268 u106 106) u107 107)⟩,⟨⟨(R u4 Z973 4),(R Z7502 u30 30),(R u4 Z973 4),(R u4 Z973 4)⟩,(R Z2212 u47 47),Z3835,(R (R (R Z5485 u91 91) u109 109) u124 124)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5817 u109 109) u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,Z1288,(R u53 Z2760 53),(R (R Z4672 u112 112) u127 127)⟩,⟨⟨(R u68 Z372 68),Z6382,(R u68 Z372 68),(R u68 Z372 68)⟩,(R u96 (R u79 Z1582 79) 96),(R Z3233 u64 64),(R (R (R Z4888 u78 78) u112 112) u127 127)⟩,⟨⟨(R Z674 u46 46),(R Z7085 u30 30),(R Z674 u46 46),(R Z674 u46 46)⟩,(R Z1948 u46 46),Z3641,Z5328⟩,⟨⟨(R u53 Z1032 53),(R Z7647 u30 30),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R (R (R Z2293 u107 107) u112 112) u124 124),Z3883,(R Z5545 u106 106)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5970,(R u68 Z171 68),(R u68 Z171 68)⟩,Z1343,(R u56 Z2869 56),(R (R Z4777 u78 78) u112 112)⟩,⟨⟨Z440,Z6498,Z440,Z440⟩,(R u96 Z1653 96),Z3382,(R Z5135 u124 124)⟩,⟨⟨Z773,(R Z7248 u30 30),Z773,Z773⟩,(R u103 Z2010 103),Z3715,(R (R Z5389 u107 107) u127 127)⟩,⟨(R Z1101 u30 30),(R u121 (R u117 Z2550 117) 121),(R (R Z4037 u78 78) u124 124),Z5572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5754 u106 106) u107 107) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1161,(R u56 (R u52 Z2679 52) 56),(R Z4312 u127 127)⟩,⟨⟨Z254,Z6142,Z254,Z254⟩,(R u96 Z1432 96),(R u57 Z2948 57),(R Z4814 u78 78)⟩,⟨⟨(R u4 Z557 4),(R Z6769 u30 30),(R u4 Z557 4),(R u4 Z557 4)⟩,(R Z1790 u39 39),Z3472,(R (R Z5219 u91 91) u124 124)⟩,⟨⟨Z914,(R Z7413 u30 30),Z914,Z914⟩,(R (R (R Z2131 u106 106) u107 107) u109 109),Z3786,(R (R Z5453 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5780 u106 106) u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R Z1231 u120 120),(R u117 Z2741 117),(R (R Z4586 u106 106) u127 127)⟩,⟨⟨(R u4 Z340 4),Z6302,(R u4 Z340 4),(R u4 Z340 4)⟩,(R u126 Z1533 126),(R u57 Z3015 57),(R (R (R Z4867 u78 78) u106 106) u127 127)⟩,⟨⟨Z595,Z6934,Z595,Z595⟩,(R u68 Z1857 68),Z3586,(R (R Z5276 u106 106) u127 127)⟩,⟨⟨(R u4 Z987 4),(R Z7553 u46 46),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2247,Z3854,(R (R Z5496 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5827 u109 109) u127 127),(R u4 Z158 4),(R u4 Z158 4)⟩,(R Z1311 u30 30),(R u117 Z2786 117),(R Z4708 u127 127)⟩,⟨⟨(R u1 Z389 1),Z6414,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u96 Z1638 96),Z3331,(R (R Z4895 u78 78) u124 124)⟩,⟨⟨(R u79 Z737 79),(R Z7128 u30 30),(R u79 Z737 79),(R u79 Z737 79)⟩,Z1959,Z3647,(R Z5337 u124 124)⟩,⟨⟨(R u117 Z1059 117),(R Z7692 u30 30),(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R (R Z2318 u46 46) u47 47),(R (R Z3992 u78 78) u91 91),(R (R Z5551 u107 107) u109 109)⟩⟩,⟨⟨⟨Z175,(R Z5990 u30 30),Z175,Z175⟩,Z1348,(R u57 Z2917 57),(R (R Z4784 u78 78) u91 91)⟩,⟨⟨Z464,Z6514,Z464,Z464⟩,Z1712,Z3390,(R (R Z5154 u106 106) u124 124)⟩,⟨⟨(R Z784 u32 32),(R Z7297 u30 30),(R Z784 u32 32),(R Z784 u32 32)⟩,(R u111 (R u103 Z2018 103) 111),Z3726,(R (R Z5396 u109 109) u127 127)⟩,⟨Z1114,Z2585,(R (R Z4046 u78 78) u127 127),(R Z5580 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5760 u106 106) u107 107) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1177,(R u53 Z2724 53),(R (R Z4368 u91 91) u127 127)⟩,⟨⟨(R Z279 u78 78),Z6190,(R Z279 u78 78),(R Z279 u78 78)⟩,(R Z1471 u30 30),(R u57 Z2955 57),(R (R Z4819 u78 78) u112 112)⟩,⟨⟨(R u4 Z564 4),(R Z6819 u30 30),(R u4 Z564 4),(R u4 Z564 4)⟩,(R u4 Z1825 4),Z3501,(R Z5227 u109 109)⟩,⟨⟨Z935,Z7439,Z935,Z935⟩,(R Z2157 u46 46),Z3806,(R (R (R Z5473 u91 91) u107 107) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5791 u107 107) u109 109),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R u57 Z1245 57),(R u117 Z2747 117),(R (R Z4624 u109 109) u112 112)⟩,⟨⟨(R u4 Z351 4),Z6322,(R u4 Z351 4),(R u4 Z351 4)⟩,(R u126 (R u96 Z1541 96) 126),(R Z3075 u64 64),(R (R (R Z4873 u78 78) u107 107) u124 124)⟩,⟨⟨Z618,(R Z6972 u30 30),Z618,Z618⟩,(R u53 Z1879 53),Z3594,(R (R Z5284 u107 107) u127 127)⟩,⟨⟨(R u68 Z1002 68),(R Z7591 u30 30),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2255,Z3861,(R (R (R Z5507 u91 91) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5842 u112 112) u127 127),(R u68 Z163 68),(R u68 Z163 68)⟩,Z1330,Z2806,(R (R Z4758 u78 78) u106 106)⟩,⟨⟨(R u65 Z418 65),Z6450,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u96 Z1644 96),Z3353,(R Z5079 u107 107)⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R Z7159 u46 46),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,Z1966,Z3677,(R Z5362 u127 127)⟩,⟨(R u117 Z1067 117),Z2472,(R (R Z4010 u78 78) u106 106),(R (R Z5558 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6042,(R u65 Z202 65),(R u65 Z202 65)⟩,Z1363,(R u57 Z2926 57),(R Z4793 u78 78)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z6550 u30 30),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,Z1736,Z3417,(R (R Z5164 u107 107) u127 127)⟩,⟨⟨(R u65 Z854 65),(R Z7343 u30 30),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u103 Z2026 103),Z3737,(R Z5405 u124 124)⟩,⟨Z1124,Z2611,(R Z4178 u124 124),(R (R Z5669 u106 106) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5686 u109 109) u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1134,(R Z2660 u116 116),(R Z4242 u124 124)⟩,⟨⟨(R u65 Z214 65),Z6118,(R u65 Z214 65),(R u65 Z214 65)⟩,Z1404,(R u121 Z2932 121),(R (R (R Z4803 u78 78) u91 91) u106 106)⟩,⟨⟨(R Z519 u15 15),Z6630,(R Z519 u15 15),(R Z519 u15 15)⟩,Z1761,Z3427,(R Z5180 u124 124)⟩,⟨⟨Z888,(R Z7356 u30 30),Z888,Z888⟩,(R Z2052 u39 39),Z3758,(R (R Z5421 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5767 u106 106) u109 109) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1182,(R u53 Z2731 53),(R Z4503 u124 124)⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z6234,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,(R Z1497 u125 125),Z2999,(R Z4843 u78 78)⟩,⟨⟨(R u68 Z581 68),(R Z6843 u30 30),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u52 (R u4 Z1834 4) 52),Z3563,(R Z5248 u106 106)⟩,⟨⟨(R Z967 u91 91),(R (R Z7449 u30 30) u46 46),(R Z967 u91 91),(R Z967 u91 91)⟩,(R Z2162 u46 46),Z3829,(R (R (R Z5480 u91 91) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5806 u107 107) u127 127),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R u121 Z1271 121),(R u56 (R u53 Z2756 53) 56),(R (R Z4662 u112 112) u124 124)⟩,⟨⟨(R u68 Z366 68),Z6358,(R u68 Z366 68),(R u68 Z366 68)⟩,Z1568,(R u128 (R u126 Z3200 126) 128),(R (R (R Z4882 u78 78) u109 109) u127 127)⟩,⟨⟨Z654,(R Z7058 u30 30),Z654,Z654⟩,Z1924,Z3632,(R (R Z5311 u124 124) u127 127)⟩,⟨⟨(R Z1018 u116 116),(R Z7644 u30 30),(R Z1018 u116 116),(R Z1018 u116 116)⟩,(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124),Z3880,(R (R Z5542 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5867 u124 124) u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,Z1339,(R u117 (R u103 Z2844 103) 117),(R Z4772 u78 78)⟩,⟨⟨(R u65 Z430 65),(R Z6478 u46 46),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u128 (R u96 Z1650 96) 128),Z3375,(R (R Z5101 u91 91) u127 127)⟩,⟨⟨(R u79 Z752 79),(R Z7228 u30 30),(R u79 Z752 79),(R u79 Z752 79)⟩,Z1974,Z3710,(R (R Z5382 u107 107) u109 109)⟩,⟨Z1088,(R u57 (R u53 Z2518 53) 57),(R Z4025 u78 78),(R Z5567 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5697 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1151,(R u52 Z2668 52),(R Z4309 u127 127)⟩,⟨⟨Z248,(R Z6130 u30 30),Z248,Z248⟩,(R Z1419 u32 32),(R u121 Z2943 121),(R (R Z4807 u78 78) u91 91)⟩,⟨⟨(R u4 Z551 4),(R Z6673 u46 46),(R u4 Z551 4),(R u4 Z551 4)⟩,(R Z1787 u39 39),Z3469,(R Z5201 u112 112)⟩,⟨⟨Z908,Z7372,Z908,Z908⟩,(R u57 Z2086 57),Z3763,(R (R Z5428 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5774 u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R u96 Z1210 96),(R u117 Z2737 117),(R Z4566 u106 106)⟩,⟨⟨Z334,Z6274,Z334,Z334⟩,(R u96 Z1528 96),(R u57 Z3010 57),(R (R (R Z4861 u78 78) u106 106) u112 112)⟩,⟨⟨(R u68 Z589 68),Z6904,(R u68 Z589 68),(R u68 Z589 68)⟩,(R u68 Z1848 68),Z3575,(R (R Z5269 u106 106) u109 109)⟩,⟨⟨(R u4 Z976 4),(R Z7522 u30 30),(R u4 Z976 4),(R u4 Z976 4)⟩,(R Z2214 u47 47),Z3837,(R (R (R Z5487 u91 91) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z5820 u109 109) u112 112) u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,Z1291,(R u53 Z2763 53),(R Z4682 u124 124)⟩,⟨⟨(R u68 Z373 68),Z6402,(R u68 Z373 68),(R u68 Z373 68)⟩,(R u96 (R u79 Z1587 79) 96),(R (R Z3234 u47 47) u64 64),(R Z4889 u78 78)⟩,⟨⟨(R u79 Z733 79),(R Z7108 u30 30),(R u79 Z733 79),(R u79 Z733 79)⟩,(R Z1949 u46 46),Z3642,(R Z5330 u106 106)⟩,⟨⟨(R u53 Z1038 53),(R (R Z7648 u30 30) u46 46),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R (R (R Z2294 u106 106) u112 112) u124 124),Z3884,(R Z5546 u106 106)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5974,(R u68 Z172 68),(R u68 Z172 68)⟩,Z1344,(R u56 (R u52 Z2878 52) 56),(R Z4778 u78 78)⟩,⟨⟨Z459,Z6506,Z459,Z459⟩,(R u1 Z1663 1),Z3384,(R (R Z5148 u106 106) u107 107)⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z7249 u30 30),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,(R u111 (R u103 Z2011 103) 111),Z3716,(R (R Z5390 u109 109) u112 112)⟩,⟨Z1105,(R u121 (R u117 Z2551 117) 121),(R (R Z4038 u78 78) u124 124),(R Z5574 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5755 u106 106) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1172,(R u56 (R u52 Z2683 52) 56),(R Z4346 u91 91)⟩,⟨⟨(R Z275 u78 78),Z6146,(R Z275 u78 78),(R Z275 u78 78)⟩,(R (R Z1444 u91 91) u124 124),(R u57 Z2949 57),(R (R Z4816 u78 78) u106 106)⟩,⟨⟨(R u4 Z560 4),(R Z6783 u30 30),(R u4 Z560 4),(R u4 Z560 4)⟩,(R u103 Z1803 103),Z3489,(R (R Z5221 u91 91) u127 127)⟩,⟨⟨Z915,(R Z7424 u30 30),Z915,Z915⟩,Z2140,Z3797,(R (R (R Z5465 u91 91) u106 106) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z5787 u106 106) u124 124) u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,Z1235,(R u117 Z2742 117),(R (R Z4588 u106 106) u127 127)⟩,⟨⟨(R u4 Z341 4),Z6306,(R u4 Z341 4),(R u4 Z341 4)⟩,(R u126 Z1535 126),(R (R (R (R Z3050 u91 91) u107 107) u124 124) u127 127),(R (R (R Z4868 u78 78) u107 107) u109 109)⟩,⟨⟨Z599,(R Z6936 u30 30),Z599,Z599⟩,(R u68 Z1859 68),Z3589,(R (R Z5277 u107 107) u109 109)⟩,⟨⟨(R u52 (R u4 Z989 4) 52),(R Z7568 u30 30),(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,Z2248,Z3858,(R (R Z5498 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z5836 u109 109) u124 124) u127 127),(R u68 Z160 68),(R u68 Z160 68)⟩,Z1312,(R u126 (R u117 Z2787 117) 126),(R (R Z4726 u124 124) u127 127)⟩,⟨⟨(R u1 Z392 1),Z6422,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u128 (R u96 Z1639 96) 128),Z3337,(R (R (R Z4902 u78 78) u124 124) u127 127)⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R Z7131 u30 30),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,Z1961,Z3651,(R Z5339 u127 127)⟩,⟨⟨(R u117 Z1062 117),(R Z7735 u30 30),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R (R Z2319 u46 46) u47 47),(R Z3994 u78 78),(R (R Z5552 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z6002,(R u1 Z176 1),(R u1 Z176 1)⟩,Z1349,(R u57 Z2918 57),(R Z4785 u78 78)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z6538 u30 30),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,Z1729,Z3412,(R (R Z5156 u106 106) u127 127)⟩,⟨⟨(R u1 Z814 1),(R Z7333 u30 30),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u111 (R u103 Z2021 103) 111),Z3729,(R Z5397 u112 112)⟩,⟨Z1118,(R Z2607 u116 116),(R (R Z4048 u78 78) u127 127),(R (R Z5585 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5761 u106 106) u109 109) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1178,(R u53 Z2726 53),Z4398⟩,⟨⟨(R Z280 u78 78),(R Z6194 u30 30),(R Z280 u78 78),(R Z280 u78 78)⟩,(R Z1472 u30 30),(R u57 Z2956 57),(R Z4820 u78 78)⟩,⟨⟨(R u4 Z566 4),(R Z6829 u30 30),(R u4 Z566 4),(R u4 Z566 4)⟩,(R u4 Z1827 4),Z3505,(R Z5228 u112 112)⟩,⟨⟨Z938,(R Z7440 u46 46),Z938,Z938⟩,(R Z2158 u46 46),Z3809,(R (R (R Z5474 u91 91) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z5793 u107 107) u109 109) u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R u57 Z1248 57),(R u117 Z2748 117),(R Z4626 u109 109)⟩,⟨⟨(R u4 Z352 4),Z6326,(R u4 Z352 4),(R u4 Z352 4)⟩,(R u126 Z1544 126),(R u57 (R u53 Z3116 53) 57),(R (R (R Z4875 u78 78) u107 107) u127 127)⟩,⟨⟨(R u79 Z637 79),Z6976,(R u79 Z637 79),(R u79 Z637 79)⟩,(R u53 Z1888 53),Z3595,(R (R Z5285 u109 109) u112 112)⟩,⟨⟨(R u68 Z1004 68),(R Z7592 u30 30),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2258,Z3863,(R Z5522 u106 106)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5844 u112 112) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,Z1331,(R u56 (R u53 Z2807 53) 56),(R Z4762 u78 78)⟩,⟨⟨(R u65 Z421 65),(R Z6453 u30 30),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u128 (R u96 Z1645 96) 128),Z3355,(R Z5080 u109 109)⟩,⟨⟨(R u79 Z745 79),Z7191,(R u79 Z745 79),(R u79 Z745 79)⟩,Z1968,Z3691,(R (R Z5373 u106 106) u107 107)⟩,⟨(R u117 Z1069 117),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z4011 u78 78) u106 106),(R Z5560 u109 109)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z6062 u30 30),(R u65 Z206 65),(R u65 Z206 65)⟩,Z1364,(R u57 Z2927 57),(R Z4794 u78 78)⟩,⟨⟨Z493,(R (R Z6554 u30 30) u46 46),Z493,Z493⟩,Z1738,Z3418,(R Z5166 u109 109)⟩,⟨⟨Z864,Z7347,Z864,Z864⟩,Z2030,Z3738,(R Z5407 u127 127)⟩,⟨Z1126,Z2613,(R Z4179 u124 124),(R (R Z5671 u106 106) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16533 ok16533)
