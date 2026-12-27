import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s27163 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391859) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 14362001484) (lf 1400875) (lf 1400875)) (node (lf 1646789) (lf 1022418280012775438) (lf 1646789) (lf 1646789)) (node (lf 7584211023) (lf 7231952429390097743908) (lf 7584211023) (lf 7584211023))) (node (node (lf 1646761) (lf 837764097751072812) (lf 1646761) (lf 1646761)) (node (lf 11216124826914660876304) (lf 981879282807177260) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 52232641372183) (lf 1022435873675477028) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023655) (lf 972885278631592004) (lf 2023655) (lf 2023655))) (node (node (lf 10182836929063844724740) (lf 1135009369605242938) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135802505339063) (lf 9371972910223507357750) (lf 135802505339063) (lf 135802505339063)) (node (lf 1826911) (lf 140752723837016) (lf 1826911) (lf 1826911)) (lf 17248952545)) (node (node (lf 103364831690892) (lf 1144039658134208517) (lf 103364831690892) (lf 103364831690892)) (node (lf 12819325111) (lf 1008926169741606996) (lf 12819325111) (lf 12819325111)) (node (lf 9003074083391570215076) (lf 882786897804951572) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424567))) (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 90671650296583557193433100) (lf 14630469716) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12322920488879339946054) (lf 1022421578950361108) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13577312605488510992432) (lf 828759095439196208) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13624369291) (lf 1144008871808172037) (lf 13624369291) (lf 13624369291)) (node (lf 12550840499) (lf 9371972904725949218860) (lf 12550840499) (lf 12550840499)) (node (lf 135804653068439) (lf 140754334040102) (lf 135804653068439) (lf 135804653068439)) (lf 140753999134936)) (node (node (lf 963853893275631750) (lf 139646903238732) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416639157) (lf 8265123232001670463546) (lf 12416639157) (lf 12416639157)) (node (lf 123710025162959) (lf 1153018271025725452) (lf 123710025162959) (lf 123710025162959)) (lf 3244301)) (node (node (lf 8338730055520019054755) (lf 102266124582956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1441185969646010400) (lf 9371927891819419615318) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 13282160193960348811304) (lf 7969840199041750106134) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3260741))) (node (node (node (lf 1351813) (lf 12483338298) (lf 1351813) (lf 1351813)) (node (lf 103915460010125) (lf 126458467762266) (lf 103915460010125) (lf 103915460010125)) (node (lf 16175079625) (lf 1022439171270885398) (lf 16175079625) (lf 16175079625)) (node (lf 2056437) (lf 1153043562209460272) (lf 2056437) (lf 2056437))) (node (node (lf 1140973581) (lf 1135006071070359604) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593337380) (lf 1080962874132299828) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709622509769) (lf 1022421581366280248) (lf 123709622509769) (lf 123709622509769)) (lf 14020088513050675347516)) (node (node (lf 12416393367) (lf 139646433132549) (lf 12416393367) (lf 12416393367)) (node (lf 9224227824150620029098) (lf 138546787287116) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690018337) (lf 7010609502809062080526) (lf 53332690018337) (lf 53332690018337)) (lf 3227927)) (node (node (lf 8412526037914533249156) (lf 117659824472116) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115943860034904068) (lf 9371981940512506298464) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1941675) (lf 6936768493214165762080) (lf 1941675) (lf 1941675)) (lf 3293529))) (node (node (node (lf 598041) (lf 15301910628) (lf 598041) (lf 598041)) (node (lf 12819194023) (lf 138554572243056) (lf 12819194023) (lf 12819194023)) (node (lf 14698569875) (lf 1022421579755667488) (lf 14698569875) (lf 14698569875)) (node (lf 8389566517) (lf 7969885255928744820796) (lf 8389566517) (lf 8389566517))) (node (node (lf 1204243) (lf 1080963975053443126) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 9372080995515052818484) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1126021967331868826) (lf 1022435875420307518) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 141304358887647)) (node (node (lf 14698373275) (lf 1035947769988956250) (lf 14698373275) (lf 14698373275)) (node (lf 103916399665325) (lf 1144039658134208588) (lf 103916399665325) (lf 103916399665325)) (node (lf 843875) (lf 6789140490831622602772) (lf 843875) (lf 843875)) (lf 3326245)) (node (node (lf 2751782949) (lf 131953610063926) (lf 2751782949) (lf 2751782949)) (node (lf 127008023109831) (lf 1022418279878557708) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389501029) (lf 7231979448788838760480) (lf 8389501029) (lf 8389501029)) (lf 3539301)))) (node (node (node (node (lf 548871) (lf 3252619) (lf 548871) (lf 548871)) (node (lf 12550774955) (lf 15435874380) (lf 12550774955) (lf 12550774955)) (node (lf 6107537483) (lf 1022435872199081998) (lf 6107537483) (lf 6107537483)) (node (lf 16175194343) (lf 1153024869706203172) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812045835) (lf 963864884028997637) (lf 1812045835) (lf 1812045835)) (node (lf 16174686377) (lf 981879282807242796) (lf 16174686377) (lf 16174686377)) (node (lf 119311441748167) (lf 140754334023716) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783959) (lf 1153043564893814872) (lf 17114783959) (lf 17114783959))) (node (node (lf 12147925139) (lf 117653516156933) (lf 12147925139) (lf 12147925139)) (node (lf 100617327796375) (lf 9372080996614564446262) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690001999) (lf 5903597691702104670220) (lf 53332690001999) (lf 53332690001999)) (lf 3416479)) (node (node (lf 6509830169) (lf 1080990363332509798) (lf 6509830169) (lf 6509830169)) (node (lf 139650796044470) (lf 1144034160575987796) (lf 139650796044470) (lf 139650796044470)) (node (lf 131407143297191) (lf 1153040261795479572) (lf 131407143297191) (lf 131407143297191)) (lf 3391803))) (node (node (node (lf 1335435) (lf 3539327) (lf 1335435) (lf 1335435)) (node (lf 90673421238059478307602444) (lf 16107044948) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893165199) (lf 1022439171136667668) (lf 13893165199) (lf 13893165199)) (node (lf 17248952557) (lf 7969840213335401267248) (lf 17248952557) (lf 17248952557))) (node (node (lf 9887797105876965343236) (lf 837768490630152197) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12282388643) (lf 8486322028001467220020) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061571222) (lf 1022421580829409328) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140753998905528)) (node (node (lf 1677910037) (lf 1026933973664432206) (lf 1677910037) (lf 1677910037)) (node (lf 12416622745) (lf 9298167921729048674362) (lf 12416622745) (lf 12416622745)) (node (lf 140202699612375) (lf 1153029266142167052) (lf 140202699612375) (lf 140202699612375)) (lf 3211535)) (node (node (lf 88255274378863047984037892) (lf 119858310889516) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13356277955) (lf 8486529212276024311894) (lf 13356277955) (lf 13356277955)) (node (lf 1007725) (lf 882787997316579350) (lf 1007725) (lf 1007725)) (lf 3260743))) (node (node (node (lf 319495) (lf 13825515598) (lf 319495) (lf 319495)) (node (lf 6936768500368374268044) (lf 125359358771296) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131955221397648) (lf 1022408385213284378) (lf 131955221397648) (lf 131955221397648)) (node (lf 2056439) (lf 1153024871048380472) (lf 2056439) (lf 2056439))) (node (node (lf 3288473613) (lf 1144013270459334708) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447603) (lf 8265105214304626065460) (lf 103916265447603) (lf 103916265447603)) (node (lf 14564384921) (lf 140752723574840) (lf 14564384921) (lf 14564384921)) (lf 9445872513900345131196)) (node (node (lf 14563877013) (lf 981902372551442437) (lf 14563877013) (lf 14563877013)) (node (lf 9224227823600260169882) (lf 1008926169741606988) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345490649) (lf 1153040261392826382) (lf 141302345490649) (lf 141302345490649)) (lf 3162395)) (node (node (lf 56628540153895) (lf 126455917625396) (lf 56628540153895) (lf 56628540153895)) (node (lf 1026930679425286276) (lf 9372026978707803340900) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958059) (lf 1153018272367902752) (lf 1958059) (lf 1958059)) (lf 3490139))) (node (node (node (lf 1253511) (lf 16107217008) (lf 1253511) (lf 1253511)) (node (lf 16040583311) (lf 810742496027377708) (lf 16040583311) (lf 16040583311)) (node (lf 46734814781461) (lf 1022435873407041568) (lf 46734814781461) (lf 46734814781461)) (node (lf 2072821) (lf 1153040264479834172) (lf 2072821) (lf 2072821))) (node (node (lf 1812127763) (lf 102259682131973) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 981884780365316150) (lf 1499191) (lf 1499191)) (node (lf 6510305365) (lf 1022435875822960708) (lf 6510305365) (lf 6510305365)) (lf 9445881521099734106302)) (node (node (lf 10805797005) (lf 1135026961925505114) (lf 10805797005) (lf 10805797005)) (node (lf 139100906021037) (lf 8265105228598277226574) (lf 139100906021037) (lf 139100906021037)) (node (lf 1859747) (lf 7969786154746709934100) (lf 1859747) (lf 1859747)) (lf 3309863)) (node (node (lf 3288670245) (lf 113262180548666) (lf 3288670245) (lf 3288670245)) (node (lf 8486466157489772093574) (lf 1022425976460066828) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8389500973) (lf 855771897110446112) (lf 8389500973) (lf 8389500973)) (lf 3211625)))) (node (node (node (node (lf 286739) (lf 3375485) (lf 286739) (lf 286739)) (node (lf 1400971) (lf 13825114190) (lf 1400971) (lf 1400971)) (node (lf 13893197963) (lf 140754333843470) (lf 13893197963) (lf 13893197963)) (node (lf 17114718439) (lf 6936768496512700645414) (lf 17114718439) (lf 17114718439))) (node (node (lf 5033385995) (lf 1026915279751708677) (lf 5033385995) (lf 5033385995)) (node (lf 1080961228892078224) (lf 1144008871808499756) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 122610110881943) (lf 1130506871703568422) (lf 122610110881943) (lf 122610110881943)) (lf 16577650871)) (node (node (lf 10256632912558071889926) (lf 125351037075461) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9076653869361651925142) (lf 1144016568389828666) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825364451415) (lf 7010483400919983849484) (lf 69825364451415) (lf 69825364451415)) (lf 3178761)) (node (node (lf 15100813457) (lf 1144040758250029158) (lf 15100813457) (lf 15100813457)) (node (lf 4228325425) (lf 1144037459110920276) (lf 4228325425) (lf 4228325425)) (node (lf 1108012517094375590) (lf 7010483406417541988374) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3522875))) (node (node (node (lf 1597603) (lf 9060384773) (lf 1597603) (lf 1597603)) (node (lf 103915460059301) (lf 123159664394326) (lf 103915460059301) (lf 103915460059301)) (node (lf 122609439662223) (lf 1022407285433204758) (lf 122609439662223) (lf 122609439662223)) (node (lf 974965) (lf 7969849220534656024624) (lf 974965) (lf 974965))) (node (node (lf 11611021453) (lf 98964972601396) (lf 11611021453) (lf 11611021453)) (node (lf 6863008549520194945170) (lf 8412553066105004310580) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1777753) (lf 1022435874480783408) (lf 1777753) (lf 1777753)) (lf 1040507)) (node (node (lf 2214797333) (lf 119855827861588) (lf 2214797333) (lf 2214797333)) (node (lf 34638576115739) (lf 9372080998813587701818) (lf 34638576115739) (lf 34638576115739)) (node (lf 1008928926708973774) (lf 6493974567954688507918) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3178773)) (node (node (lf 125905424130211) (lf 131952938975276) (lf 125905424130211) (lf 125905424130211)) (node (lf 14161600707) (lf 9298167939321234718810) (lf 14161600707) (lf 14161600707)) (node (lf 909355) (lf 7010609509406131847194) (lf 909355) (lf 909355)) (lf 3457359))) (node (node (node (lf 1368199) (lf 14362386518) (lf 1368199) (lf 1368199)) (node (lf 8707709974640019669132) (lf 139653010145376) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 1022425977399590938) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 7231979464182001549372) (lf 2056419) (lf 2056419))) (node (node (lf 11879456911) (lf 927841587722567734) (lf 11879456911) (lf 11879456911)) (node (lf 103915996995733) (lf 9298140896832749518900) (lf 103915996995733) (lf 103915996995733)) (node (lf 1794139) (lf 1130512370738184252) (lf 1794139) (lf 1794139)) (lf 2089087)) (node (node (lf 1269787) (lf 1035945570965700694) (lf 1269787) (lf 1269787)) (node (lf 8389107771) (lf 1135026961187029068) (lf 8389107771) (lf 8389107771)) (node (lf 141302345490593) (lf 6789077440436839301140) (lf 141302345490593) (lf 141302345490593)) (lf 3178785)) (node (node (lf 10847144912192706764806) (lf 102266795671606) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 56630687948871) (lf 1022395190134030348) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056363) (lf 1153022670414479392) (lf 2056363) (lf 2056363)) (lf 3342687))) (node (node (node (lf 1253509) (lf 16912539772) (lf 1253509) (lf 1253509)) (node (lf 1071961176731369614) (lf 9371756731943835041836) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 5704818709) (lf 140754333990944) (lf 5704818709) (lf 5704818709)) (node (lf 16980549813) (lf 1153029269497610302) (lf 16980549813) (lf 16980549813))) (node (node (lf 14161191059) (lf 981886982274367546) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 963870381587464246) (lf 34638307581975) (lf 34638307581975)) (node (lf 8389353557) (lf 140754334285892) (lf 8389353557) (lf 8389353557)) (lf 141304359002353)) (node (node (lf 12684845197) (lf 1135030260460388448) (lf 12684845197) (lf 12684845197)) (node (lf 16980091061) (lf 9371954909019137376334) (lf 16980091061) (lf 16980091061)) (node (lf 107598678076773038304280644) (lf 7010609506107596963860) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457325)) (node (node (lf 7046832169) (lf 123157785346106) (lf 7046832169) (lf 7046832169)) (node (lf 5973286983) (lf 140752723214348) (lf 5973286983) (lf 5973286983)) (node (lf 16175177901) (lf 1153029267484344352) (lf 16175177901) (lf 16175177901)) (lf 3457387)))) (node (node (node (node (lf 1204357) (lf 3473789) (lf 1204357) (lf 1204357)) (node (lf 33538393350181) (lf 131955220676686) (lf 33538393350181) (lf 33538393350181)) (node (lf 5167947789) (lf 1022408384810631188) (lf 5167947789) (lf 5167947789)) (node (lf 2089199) (lf 7010609516003201613862) (lf 2089199) (lf 2089199))) (node (node (lf 13624254603) (lf 1080958477495304236) (lf 13624254603) (lf 13624254603)) (node (lf 3959873587) (lf 9371927868729675431980) (lf 3959873587) (lf 3959873587)) (node (lf 122609976631447) (lf 1022435873809694758) (lf 122609976631447) (lf 122609976631447)) (lf 17248985305)) (node (node (lf 118207768879251) (lf 131950321729612) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825655861) (lf 1080966172667183162) (lf 3825655861) (lf 3825655861)) (node (lf 12913288357932669026390) (lf 1153011673955860492) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 3293449)) (node (node (lf 11476967587) (lf 1144046255808168048) (lf 11476967587) (lf 11476967587)) (node (lf 4094107681) (lf 1144046255204073556) (lf 4094107681) (lf 4094107681)) (node (lf 62129454243913) (lf 6936768487716607623190) (lf 62129454243913) (lf 62129454243913)) (lf 3522881))) (node (node (node (lf 303109) (lf 11543830572) (lf 303109) (lf 303109)) (node (lf 130304007577765) (lf 138552827412566) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174932169) (lf 1022421579084578838) (lf 16174932169) (lf 16174932169)) (node (lf 811059) (lf 1153029268558086192) (lf 811059) (lf 811059))) (node (node (lf 1216014781417381894) (lf 1026919680013271092) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 33538930286613) (lf 1008905279020564532) (lf 33538930286613) (lf 33538930286613)) (node (lf 103971162662587912732344344) (lf 140752723509296) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 2089211)) (node (node (lf 5972959257) (lf 125353386082388) (lf 5972959257) (lf 5972959257)) (node (lf 94905178115550791936065562) (lf 123151745450060) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1144036915530088654) (lf 1153011674090078222) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3293461)) (node (node (lf 99517413531813) (lf 102266661453876) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042086981) (lf 9371972930014716657754) (lf 55531042086981) (lf 55531042086981)) (node (lf 1958125) (lf 6936714450018637217824) (lf 1958125) (lf 1958125)) (lf 3178841))) (node (node (node (lf 598023) (lf 14630469639) (lf 598023) (lf 598023)) (node (lf 12819243175) (lf 139653278580836) (lf 12819243175) (lf 12819243175)) (node (lf 14698602707) (lf 1022408385615937568) (lf 14698602707) (lf 14698602707)) (node (lf 9224480056518695862450) (lf 855787290273235004) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187981) (lf 1008906381015384118) (lf 1187981) (lf 1187981)) (node (lf 134702591025301) (lf 9298185932829023305780) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610245066907) (lf 140752723607612) (lf 122610245066907) (lf 122610245066907)) (lf 14093884496544902529086)) (node (node (lf 12550627475) (lf 1008926172224684122) (lf 12550627475) (lf 12550627475)) (node (lf 4094074925) (lf 1135030259721961548) (lf 4094074925) (lf 4094074925)) (node (lf 17248821409) (lf 7010483405318030360596) (lf 17248821409) (lf 17248821409)) (lf 3178789)) (node (node (lf 127005875298467) (lf 117659958689846) (lf 127005875298467) (lf 127005875298467)) (node (lf 118210990497987) (lf 1022405085738827788) (lf 118210990497987) (lf 118210990497987)) (node (lf 7584194661) (lf 7969840204539308245024) (lf 7584194661) (lf 7584194661)) (lf 3391845))) (node (node (node (lf 1384593) (lf 810742499986800684) (lf 1384593) (lf 1384593)) (node (lf 3288702993) (lf 8264979109117012951084) (lf 3288702993) (lf 3288702993)) (node (lf 52232775721031) (lf 1022420480512458788) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800631) (lf 1153040264614051902) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013756563) (lf 1035930177802911802) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 9298140897932261146678) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389402701) (lf 140752723689542) (lf 8389402701) (lf 8389402701)) (lf 141304358904033)) (node (node (lf 12684796045) (lf 1080989262411497477) (lf 12684796045) (lf 12684796045)) (node (lf 4228341815) (lf 1026938369496236116) (lf 4228341815) (lf 4228341815)) (node (lf 130307497435301) (lf 7231979442191768993812) (lf 130307497435301) (lf 130307497435301)) (lf 3375413)) (node (node (lf 12416524455) (lf 138550948364346) (lf 12416524455) (lf 12416524455)) (node (lf 7047159881) (lf 1022405085873045518) (lf 7047159881) (lf 7047159881)) (node (lf 1135039063399366828) (lf 7010555471708161441828) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3457393))))) (node (node (node (node (node (lf 90119) (lf 3424627) (lf 90119) (lf 90119)) (node (lf 3959791659) (lf 14630469708) (lf 3959791659) (lf 3959791659)) (node (lf 14564270277) (lf 1022420479036063758) (lf 14564270277) (lf 14564270277)) (node (lf 8523735143) (lf 828752498369429540) (lf 8523735143) (lf 8523735143))) (node (node (lf 7379454317793767374980) (lf 94563100622853) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879686313) (lf 1008900880974053420) (lf 11879686313) (lf 11879686313)) (node (lf 103367511432038939215151174) (lf 1022439172210409508) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023639) (lf 1153040265016705092) (lf 2023639) (lf 2023639))) (node (node (lf 10182981044251920580612) (lf 1135009369739460666) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107859607) (lf 9298194941127789690934) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690034775) (lf 124809468772446) (lf 53332690034775) (lf 53332690034775)) (lf 1157564759124345056)) (node (node (lf 103364428988556) (lf 1144039658604183652) (lf 103364428988556) (lf 103364428988556)) (node (lf 140200551866551) (lf 1026940568519524436) (lf 140200551866551) (lf 140200551866551)) (node (lf 1892455) (lf 1153029266679037972) (lf 1892455) (lf 1892455)) (lf 3178809))) (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (node (lf 90673421238059478307651620) (lf 15033172052) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893198023) (lf 1022424877485293588) (lf 13893198023) (lf 13893198023)) (node (lf 1657386792662171696) (lf 1153022671488221232) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 7453250302387237781643) (lf 1144008872278605868) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170915) (lf 9371981911925203976236) (lf 12148170915) (lf 12148170915)) (node (lf 135804116066455) (lf 1022418282294476848) (lf 135804116066455) (lf 135804116066455)) (lf 140753999134904)) (node (node (lf 7896026202252887867526) (lf 963883575726948357) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639145) (lf 8412697184591615311930) (lf 12416639145) (lf 12416639145)) (node (lf 140202833862871) (lf 7010609501709550452748) (lf 140202833862871) (lf 140202833862871)) (lf 3260685)) (node (node (lf 1351717) (lf 11543347244) (lf 1351717) (lf 1351717)) (node (lf 1441185969645944864) (lf 8412724221582542372950) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 13282160193960214593576) (lf 8191201127926667378710) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3342661))) (node (node (node (lf 1613957) (lf 12483354682) (lf 1613957) (lf 1613957)) (node (lf 130304812884133) (lf 131956025983066) (lf 130304812884133) (lf 130304812884133)) (node (lf 16175079569) (lf 124804636934166) (lf 16175079569) (lf 16175079569)) (node (lf 2007267) (lf 140749300367408) (lf 2007267) (lf 2007267))) (node (node (lf 2214731791) (lf 1135006071204577332) (lf 2214731791) (lf 2214731791)) (node (lf 93091568025198314593337364) (lf 1135006070466052148) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101272279) (lf 1022424879901212728) (lf 15101272279) (lf 15101272279)) (lf 141304224653501)) (node (node (lf 14563877015) (lf 139646903238740) (lf 14563877015) (lf 14563877015)) (node (lf 9224227824150620029082) (lf 139646433132620) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510288929) (lf 1153024868229808142) (lf 6510288929) (lf 6510288929)) (lf 3277079)) (node (node (lf 8412526040113556504708) (lf 119858847760436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907571876035) (lf 9372026976508780085344) (lf 125907571876035) (lf 125907571876035)) (node (lf 1958115) (lf 7010555469509138186272) (lf 1958115) (lf 1958115)) (lf 3342681))) (node (node (node (lf 598057) (lf 15435874309) (lf 598057) (lf 598057)) (node (lf 12819193999) (lf 139654083887216) (lf 12819193999) (lf 12819193999)) (node (lf 981902380672499858) (lf 1130507970812559392) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7852564565) (lf 8191246184813662093372) (lf 7852564565) (lf 7852564565))) (node (node (lf 1543675923) (lf 1135007170581987382) (lf 1543675923) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 837769591886659638) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1126021967331803290) (lf 124807321288766) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 141304358887615)) (node (node (lf 120409073868939) (lf 1080983764853276677) (lf 120409073868939) (lf 120409073868939)) (node (lf 12685107381) (lf 1144046255204073548) (lf 12685107381) (lf 12685107381)) (node (lf 1876195) (lf 738671709728833556) (lf 1876195) (lf 1876195)) (lf 3162407)) (node (node (lf 3288670247) (lf 138550679928886) (lf 3288670247) (lf 3288670247)) (node (lf 7896134315035445444742) (lf 1022420478901846028) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315693645) (lf 7305766425083811184672) (lf 7315693645) (lf 7315693645)) (lf 3359079)))) (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 11611234443) (lf 16107044940) (lf 11611234443) (lf 11611234443)) (node (lf 5302214723) (lf 1022439170734014478) (lf 5302214723) (lf 5302214723)) (node (lf 17114734831) (lf 1153025969217847332) (lf 17114734831) (lf 17114734831))) (node (node (lf 5033271307) (lf 963864887183458348) (lf 5033271307) (lf 5033271307)) (node (lf 16174686353) (lf 1008900880974118956) (lf 16174686353) (lf 16174686353)) (node (lf 119311441748119) (lf 1022413883576811558) (lf 119311441748119) (lf 119311441748119)) (lf 17114783927)) (node (node (lf 12147957909) (lf 119852807847941) (lf 12147957909) (lf 12147957909)) (node (lf 105015642742935) (lf 981886979388571706) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701911) (lf 6493893502061884063756) (lf 69825498701911) (lf 69825498701911)) (lf 3514795)) (node (node (lf 6509830161) (lf 1135033558861054054) (lf 6509830161) (lf 6509830161)) (node (lf 4228358201) (lf 1026943867054456916) (lf 4228358201) (lf 4228358201)) (node (lf 135805189808295) (lf 1153043560330412052) (lf 135805189808295) (lf 135805189808295)) (lf 3440955))) (node (node (node (lf 1597579) (lf 94567060045829) (lf 1597579) (lf 1597579)) (node (lf 97318390292645) (lf 16912449620) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972559) (lf 124804502716436) (lf 14966972559) (lf 14966972559)) (node (lf 16175177905) (lf 8191201142220318539824) (lf 16175177905) (lf 16175177905))) (node (node (lf 9887797121270329483268) (lf 837768495663366196) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12282388627) (lf 9371765743541136310324) (lf 12282388627) (lf 12282388627)) (node (lf 9076770979996205891734) (lf 1130507971886301232) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 140753864687800)) (node (node (lf 2214797335) (lf 1080977169192976462) (lf 2214797335) (lf 2214797335)) (node (lf 833265998702641304) (lf 9298185936127558189114) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 140202699612367) (lf 1153002877996924942) (lf 140202699612367) (lf 140202699612367)) (lf 3244303)) (node (node (lf 88255274414891845003001860) (lf 123156845821996) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13624713411) (lf 9371972927815693402198) (lf 13624713411) (lf 13624713411)) (node (lf 892971) (lf 1153030366324899862) (lf 892971) (lf 892971)) (lf 3293511))) (node (node (node (lf 581639) (lf 13825531982) (lf 581639) (lf 581639)) (node (lf 8707709976289488486564) (lf 126458870415456) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131956429406352) (lf 1022413882771505178) (lf 131956429406352) (lf 131956429406352)) (node (lf 2023651) (lf 1153025970560024632) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 837769595174993974) (lf 3288604689) (lf 3288604689)) (node (lf 101716973740197) (lf 8265123228703135580212) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101272265) (lf 1022421581634715708) (lf 15101272265) (lf 15101272265)) (lf 1153060609606975676)) (node (node (lf 12416458905) (lf 981902375437156438) (lf 12416458905) (lf 12416458905)) (node (lf 1548349) (lf 1026940568519524428) (lf 1548349) (lf 1548349)) (node (lf 123710025179297) (lf 1153043559927758862) (lf 123710025179297) (lf 123710025179297)) (lf 3195163)) (node (node (lf 10846928731713944436742) (lf 131953475846196) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 125357547602052) (lf 9372081021903331885156) (lf 125357547602052) (lf 125357547602052)) (node (lf 1859787) (lf 6936804522011184791584) (lf 1859787) (lf 1859787)) (lf 3195229))) (node (node (node (lf 1384583) (lf 16107233392) (lf 1384583) (lf 1384583)) (node (lf 855780697633505422) (lf 810742496564248620) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 5973385285) (lf 1022439171941974048) (lf 5973385285) (lf 5973385285)) (node (lf 2007269) (lf 1153043563014766652) (lf 2007269) (lf 2007269))) (node (node (lf 10134659219) (lf 102263507484730) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930791) (lf 1035927976699068470) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510305357) (lf 1022439174357893188) (lf 6510305357) (lf 6510305357)) (lf 9445881521099733975230)) (node (node (lf 12684894363) (lf 1026943869269082208) (lf 12684894363) (lf 12684894363)) (node (lf 16980091067) (lf 9371909873022863589454) (lf 16980091067) (lf 16980091067)) (node (lf 1876069) (lf 8191147083631627206676) (lf 1876069) (lf 1876069)) (lf 3375405)) (node (node (lf 3825541157) (lf 12482936890) (lf 3825541157) (lf 3825541157)) (node (lf 8486466157489704943750) (lf 1022435872064864268) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315497005) (lf 1153025968949411872) (lf 7315497005) (lf 7315497005)) (lf 3309929)))) (node (node (node (node (lf 548883) (lf 3391869) (lf 548883) (lf 548883)) (node (lf 12550758563) (lf 117661569302606) (lf 12550758563) (lf 12550758563)) (node (lf 14698504387) (lf 1022399588717477908) (lf 14698504387) (lf 14698504387)) (node (lf 16040911055) (lf 792724800862027814) (lf 16040911055) (lf 16040911055))) (node (node (lf 9597722763) (lf 1026915281966759980) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 8265123224305089069100) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 1022421580158320678) (lf 119311441649815) (lf 119311441649815)) (lf 17249001689)) (node (node (lf 10256777027746147745798) (lf 125353251864652) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9076626847213796245654) (lf 963872580610719802) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825364451407) (lf 8191075021639542636556) (lf 69825364451407) (lf 69825364451407)) (lf 3211529)) (node (node (lf 123156108083344) (lf 1135039055815114757) (lf 123156108083344) (lf 123156108083344)) (node (lf 4228325409) (lf 1135032458745249876) (lf 4228325409) (lf 4228325409)) (node (lf 9076870067985174806694) (lf 7969714098252183502870) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 8926167047) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460059277) (lf 125358687682646) (lf 103915460059277) (lf 103915460059277)) (node (lf 131405532684431) (lf 1022408384944848918) (lf 131405532684431) (lf 131405532684431)) (node (lf 958515) (lf 8191210149419573297200) (lf 958515) (lf 958515))) (node (node (lf 774698310208405636) (lf 98961684070405) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1482805) (lf 9371783757939645825076) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 1022439173015715888) (lf 53332287348821) (lf 53332287348821)) (lf 1007707)) (node (node (lf 3825410069) (lf 123154362794068) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550665770) (lf 981897974504865868) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1144037465621479638) (lf 6936696425724523053070) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3195157)) (node (node (lf 99517413499043) (lf 138550008840236) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161633475) (lf 9371954915616207143002) (lf 14161633475) (lf 14161633475)) (node (lf 811051) (lf 1153024869035114522) (lf 811051) (lf 811051)) (lf 3424597))) (node (node (node (lf 1630343) (lf 14362402902) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488437388) (lf 126459138850916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839167571) (lf 1022435873004388378) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 7305766440476973973564) (lf 1859795) (lf 1859795))) (node (node (lf 1187983) (lf 100061195714565) (lf 1187983) (lf 1187983)) (node (lf 103916265447589) (lf 9371927873127721943092) (lf 103916265447589) (lf 103916265447589)) (node (lf 6376087579) (lf 1022435875286089788) (lf 6376087579) (lf 6376087579)) (lf 69826975096895)) (node (node (lf 1270064574753816586) (lf 1080981565829988357) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 33539064504365) (lf 1144034160575987788) (lf 33539064504365) (lf 33539064504365)) (node (lf 17248821465) (lf 7010438369321756573716) (lf 17248821465) (lf 17248821465)) (lf 3211553)) (node (node (lf 11342766243) (lf 12214435894) (lf 11342766243) (lf 11342766243)) (node (lf 98530627489893313900199942) (lf 1022398488668962828) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1663147) (lf 7010609512704666730528) (lf 1663147) (lf 1663147)) (lf 3490145))) (node (node (node (lf 1384581) (lf 17046741118) (lf 1384581) (lf 1384581)) (node (lf 1071961176731336846) (lf 819749695282135084) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 7852433429) (lf 1022408385884373028) (lf 7852433429) (lf 7852433429)) (node (lf 16443547829) (lf 891817186803892286) (lf 16443547829) (lf 16443547829))) (node (node (lf 10403111059) (lf 1026922976333217797) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123407855654) (lf 1035927976699134006) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389353549) (lf 1022435875957178438) (lf 8389353549) (lf 8389353549)) (lf 141304359002337)) (node (node (lf 10805747853) (lf 1144037459580928096) (lf 10805747853) (lf 10805747853)) (node (lf 16980091053) (lf 8486529207877977800782) (lf 16980091053) (lf 16980091053)) (node (lf 107598678076773038304280612) (lf 7231970434992514236436) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3506477)) (node (node (lf 7046897705) (lf 125356808634426) (lf 7046897705) (lf 7046897705)) (node (lf 7047028807) (lf 1022398488803180558) (lf 7047028807) (lf 7047028807)) (node (lf 16980484325) (lf 8191327234213792120864) (lf 16980484325) (lf 16980484325)) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 138552290541646) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124496039062568972) (lf 1022413882368851988) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958095) (lf 1153024869840420902) (lf 1958095) (lf 1958095))) (node (node (lf 10403045515) (lf 1135001673023848492) (lf 10403045515) (lf 10403045515)) (node (lf 3959840803) (lf 9298167914032467279916) (lf 3959840803) (lf 3959840803)) (node (lf 118211661586583) (lf 1022439172344627238) (lf 118211661586583) (lf 118211661586583)) (lf 17248985273)) (node (node (lf 118209782161559) (lf 138547391594572) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825655833) (lf 1135009369000935482) (lf 3825655833) (lf 3825655833)) (node (lf 123710025195735) (lf 6936768482219049484300) (lf 123710025195735) (lf 123710025195735)) (lf 3326217)) (node (node (lf 12013838499) (lf 1144052852743716988) (lf 12013838499) (lf 12013838499)) (node (lf 4094042145) (lf 1144052852273938516) (lf 4094042145) (lf 4094042145)) (node (lf 62129454227529) (lf 1153018271696814102) (lf 62129454227529) (lf 62129454227529)) (lf 3547567))) (node (node (node (lf 565253) (lf 12080685108) (lf 565253) (lf 565253)) (node (lf 103915728511117) (lf 139652339056726) (lf 103915728511117) (lf 103915728511117)) (node (lf 16175079631) (lf 1022424877619511318) (lf 16175079631) (lf 16175079631)) (node (lf 679987) (lf 1153030368069730352) (lf 679987) (lf 679987))) (node (node (lf 13892706443) (lf 1026919677798285319) (lf 13892706443) (lf 13892706443)) (node (lf 31339638464533) (lf 1080962874132234292) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691760790363645214744) (lf 140749300523056) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 2056411)) (node (node (lf 5973155865) (lf 131948912214021) (lf 5973155865) (lf 5973155865)) (node (lf 105016045559963) (lf 125351037141068) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843297) (lf 1153012773601722382) (lf 1843297) (lf 1843297)) (lf 3326229)) (node (node (lf 125906229502117) (lf 12080218164) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 9371981937213971415130) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941731) (lf 7010501426313609642016) (lf 1941731) (lf 1941731)) (lf 3211609))) (node (node (node (lf 204817) (lf 14630838362) (lf 204817) (lf 204817)) (node (lf 11879637135) (lf 131956831289446) (lf 11879637135) (lf 11879637135)) (node (lf 14430134467) (lf 1022413883174158368) (lf 14430134467) (lf 14430134467)) (node (lf 2007157) (lf 1153025970828460092) (lf 2007157) (lf 2007157))) (node (node (lf 11879587985) (lf 1026920777309929477) (lf 11879587985) (lf 11879587985)) (node (lf 103915996881045) (lf 9371972909123995729972) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610245001371) (lf 140754334220348) (lf 122610245001371) (lf 122610245001371)) (lf 14093884496544902398014)) (node (node (lf 14698111123) (lf 1008926172358901850) (lf 14698111123) (lf 14698111123)) (node (lf 8389107765) (lf 1144037459110920268) (lf 8389107765) (lf 8389107765)) (node (lf 1153045214564909216) (lf 7231844334202947633172) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3195173)) (node (node (lf 15503646887) (lf 119858981978166) (lf 15503646887) (lf 15503646887)) (node (lf 127007083520195) (lf 1022407284762116108) (lf 127007083520195) (lf 127007083520195)) (node (lf 8389533805) (lf 8191201133424225517600) (lf 8389533805) (lf 8389533805)) (lf 3424613))) (node (node (node (lf 1646737) (lf 819749699107340332) (lf 1646737) (lf 1646737)) (node (lf 7583703085) (lf 8412553061706957799468) (lf 7583703085) (lf 7583703085)) (node (lf 52232775720983) (lf 1022421580024102948) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798679) (lf 1153043563148984382) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 1035930177937129530) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 9371927874227233570870) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389304397) (lf 140754334302278) (lf 8389304397) (lf 8389304397)) (lf 17249050865)) (node (node (lf 846764701211852940) (lf 1080989263820882020) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 8523341883) (lf 1035945568885194836) (lf 8523341883) (lf 8523341883)) (node (lf 1099008066820260036) (lf 7969849205141493235732) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3424565)) (node (node (lf 11879653541) (lf 139650460008506) (lf 11879653541) (lf 11879653541)) (node (lf 13490512069) (lf 1022407284896333838) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 7231916400593078714404) (lf 1957999) (lf 1957999)) (lf 3482023))))) (node (node (node (node (node (lf 155655) (lf 3473779) (lf 155655) (lf 155655)) (node (lf 1417387) (lf 15033172044) (lf 1417387) (lf 1417387)) (node (lf 1777865) (lf 1022424877082640398) (lf 1777865) (lf 1777865)) (node (lf 7449927759) (lf 7010609514903689986084) (lf 7449927759) (lf 7449927759))) (node (node (lf 1138699) (lf 94566926090284) (lf 1138699) (lf 1138699)) (node (lf 11879686289) (lf 1035922479140929580) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038939215151126) (lf 124805576458276) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023607) (lf 1153043563551637572) (lf 2023607) (lf 2023607))) (node (node (lf 83418980840614172431630340) (lf 1144016568994218042) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802102669463) (lf 9371981917422762115126) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332690034767) (lf 17181728872) (lf 53332690034767) (lf 53332690034767)) (lf 3162371)) (node (node (lf 103364831641740) (lf 1144039658134208519) (lf 103364831641740) (lf 103364831641740)) (node (lf 17114325179) (lf 1080983764853276756) (lf 17114325179) (lf 17114325179)) (node (lf 57731273252903) (lf 1153030366190682132) (lf 57731273252903) (lf 57731273252903)) (lf 3309881))) (node (node (node (lf 1597575) (lf 3441023) (lf 1597575) (lf 1597575)) (node (lf 90673421238059478307651596) (lf 15301640276) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893197967) (lf 1022425976996937748) (lf 13893197967) (lf 13893197967)) (node (lf 17248952559) (lf 7010609521500759752752) (lf 17248952559) (lf 17248952559))) (node (node (lf 1155085) (lf 1144008872412823596) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 9372026947921477763116) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571270) (lf 1022420481317765168) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1153056760913395896)) (node (node (lf 963870386017198214) (lf 981897977390645326) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12416639129) (lf 8855419042361449857082) (lf 12416639129) (lf 12416639129)) (node (lf 140202833862863) (lf 1153024868095590412) (lf 140202833862863) (lf 140202833862863)) (lf 3293453)) (node (node (lf 55528894341157) (lf 11543412780) (lf 55528894341157) (lf 55528894341157)) (node (lf 1597507) (lf 8855446079352376918102) (lf 1597507) (lf 1597507)) (node (lf 909421) (lf 1153024868766679062) (lf 909421) (lf 909421)) (lf 3162439))) (node (node (node (lf 122887) (lf 1089612) (lf 122887) (lf 122887)) (node (lf 130303739076749) (lf 138553095848026) (lf 130303739076749) (lf 130303739076749)) (node (lf 131956429406408) (lf 1022405086678351898) (lf 131956429406408) (lf 131956429406408)) (node (lf 2007251) (lf 7010609525898806263864) (lf 2007251) (lf 2007251))) (node (node (lf 3288473615) (lf 1144013270325116980) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025196665124454420) (lf 1144013269855010868) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709622509721) (lf 1022425979412856888) (lf 123709622509721) (lf 123709622509721)) (lf 139104664527037)) (node (node (lf 10805780629) (lf 139646433132551) (lf 10805780629) (lf 10805780629)) (node (lf 9224227824150619963546) (lf 1008923970718318668) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1585320401457315872) (lf 1153029266276384782) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3293463)) (node (node (lf 8412526040113757855876) (lf 123157382692916) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 109964384813188) (lf 9298194966416557129828) (lf 109964384813188) (lf 109964384813188)) (node (lf 2056431) (lf 7969786161343779700768) (lf 2056431) (lf 2056431)) (lf 3359067))) (node (node (node (lf 79791760605869320014184452) (lf 15436128358) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12819161231) (lf 139654889193596) (lf 12819161231) (lf 12819161231)) (node (lf 5704933445) (lf 1022424878290599968) (lf 5704933445) (lf 5704933445)) (node (lf 7852564533) (lf 1153030368875036732) (lf 7852564533) (lf 7852564533))) (node (node (lf 1812111379) (lf 1144014369836744758) (lf 1812111379) (lf 1812111379)) (node (lf 9002857884217955877012) (lf 9297996782744185028662) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1126020317460381850) (lf 140752723623998) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 141304358756543)) (node (node (lf 981886983751221386) (lf 1080983766262743130) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 139100906021045) (lf 1080977167783460942) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892579) (lf 1153011674492731412) (lf 1892579) (lf 1892579)) (lf 3211559)) (node (node (lf 3825541159) (lf 139650191573046) (lf 3825541159) (lf 3825541159)) (node (lf 8486430125394151096454) (lf 1022421578413490188) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693613) (lf 7969849211738563002400) (lf 7315693613) (lf 7315693613)) (lf 3457383)))) (node (node (node (node (lf 286731) (lf 3187075) (lf 286731) (lf 286731)) (node (lf 1400995) (lf 16912449612) (lf 1400995) (lf 1400995)) (node (lf 5302214667) (lf 124804100063246) (lf 5302214667) (lf 5302214667)) (node (lf 16175194319) (lf 1153029267752779812) (lf 16175194319) (lf 16175194319))) (node (node (lf 1812062219) (lf 981879282806915077) (lf 1812062219) (lf 1812062219)) (node (lf 132503030833321) (lf 1080958476085788716) (lf 132503030833321) (lf 132503030833321)) (node (lf 122610110881991) (lf 1022418281623388198) (lf 122610110881991) (lf 122610110881991)) (lf 16577781975)) (node (node (lf 810731505810817156) (lf 119852807847943) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135801968320663) (lf 1008908577555447866) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825498701903) (lf 6493974566855176880140) (lf 69825498701903) (lf 69825498701903)) (lf 3547567)) (node (node (lf 1297089471455625232) (lf 1135033558995271782) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 4228358193) (lf 1080987063388209236) (lf 4228358193) (lf 4228358193)) (node (lf 1108016365720846534) (lf 6789122477532624715798) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3473723))) (node (node (node (lf 1335443) (lf 98965106622469) (lf 1335443) (lf 1335443)) (node (lf 103915728511147) (lf 17046683732) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040714383) (lf 140752723279892) (lf 16040714383) (lf 16040714383)) (node (lf 17248952497) (lf 846773493948710960) (lf 17248952497) (lf 17248952497))) (node (node (lf 9731940491) (lf 837768495797583924) (lf 9731940491) (lf 9731940491)) (node (lf 12550824099) (lf 837768492375031860) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061472918) (lf 1022424879364341808) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2056315)) (node (node (lf 3825410071) (lf 1135020364721520718) (lf 3825410071) (lf 3825410071)) (node (lf 1531963) (lf 9371972912422530613306) (lf 1531963) (lf 1531963)) (node (lf 140202699579599) (lf 7305586271203111387150) (lf 140202699579599) (lf 140202699579599)) (lf 3260687)) (node (node (lf 88255274414894044227608580) (lf 125355869110316) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14161584323) (lf 8412724223781565628506) (lf 14161584323) (lf 14161584323)) (node (lf 909411) (lf 7010483408616565243930) (lf 909411) (lf 909411)) (lf 3342663))) (node (node (node (lf 1171591) (lf 1089620) (lf 1171591) (lf 1171591)) (node (lf 8707655931444491223180) (lf 131956428636256) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1080987069697294480) (lf 1022418280818081818) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 2023635) (lf 882806689014251576) (lf 2023635) (lf 2023635))) (node (node (lf 9731956877) (lf 100060658843653) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740181) (lf 8412697181293080428596) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101272217) (lf 1130507972691607612) (lf 15101272217) (lf 15101272217)) (lf 1153060609606910140)) (node (node (lf 14563942553) (lf 1008923973201428566) (lf 14563942553) (lf 14563942553)) (node (lf 4094124085) (lf 1035947767908483148) (lf 4094124085) (lf 4094124085)) (node (lf 17248821471) (lf 140747018665998) (lf 17248821471) (lf 17248821471)) (lf 3244315)) (node (node (lf 10847144904496058220550) (lf 138550545711156) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 125357748953220) (lf 9372081023002843512934) (lf 125357748953220) (lf 125357748953220)) (node (lf 1859755) (lf 7010591498306157215776) (lf 1859755) (lf 1859755)) (lf 3342685))) (node (node (node (lf 1646727) (lf 16912449541) (lf 1646727) (lf 1646727)) (node (lf 1071961176731369638) (lf 8043591158634331406380) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 5973385237) (lf 124805308022816) (lf 5973385237) (lf 5973385237)) (node (lf 2007221) (lf 140750105673788) (lf 2007221) (lf 2007221))) (node (node (lf 10403094675) (lf 102260219002885) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930775) (lf 1080963973643862070) (lf 34638441930775) (lf 34638441930775)) (node (lf 8389402715) (lf 124807723941956) (lf 8389402715) (lf 8389402715)) (lf 9408965512754617893054)) (node (node (lf 10403094669) (lf 1026943869403299936) (lf 10403094669) (lf 10403094669)) (node (lf 12685058221) (lf 8265123242996786741326) (lf 12685058221) (lf 12685058221)) (node (lf 57731139018789) (lf 1153018271562596372) (lf 57731139018789) (lf 57731139018789)) (lf 3391789)) (node (node (lf 7046766629) (lf 117660227125306) (lf 7046766629) (lf 7046766629)) (node (lf 1646665) (lf 1022439170599796748) (lf 1646665) (lf 1646665)) (node (lf 16175177957) (lf 7969876233336327274528) (lf 16175177957) (lf 16175177957)) (lf 3342697)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550758539) (lf 119860592590926) (lf 12550758539) (lf 12550758539)) (node (lf 14698504331) (lf 1022405086275698708) (lf 14698504331) (lf 14698504331)) (node (lf 1958119) (lf 1153018272770555942) (lf 1958119) (lf 1958119))) (node (node (lf 10403029131) (lf 1035922481221517356) (lf 10403029131) (lf 10403029131)) (node (lf 3691421747) (lf 8855419034664868462636) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415255) (lf 1022424878693253158) (lf 135804250415255) (lf 135804250415255)) (lf 17249001657)) (node (node (lf 84023517546404981246148614) (lf 126452763508812) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653868811560468630) (lf 1008908577555513402) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364418639) (lf 1153009474932572172) (lf 69825364418639) (lf 69825364418639)) (lf 3227913)) (node (node (lf 2617548835) (lf 1135039056419192944) (lf 2617548835) (lf 2617548835)) (node (lf 4228259873) (lf 1144039658134208596) (lf 4228259873) (lf 4228259873)) (node (lf 62129454243941) (lf 6494001593950499291158) (lf 62129454243941) (lf 62129454243941)) (lf 3375425))) (node (node (node (lf 106501) (lf 131950455947269) (lf 106501) (lf 106501)) (node (lf 103915728511141) (lf 126458199326806) (lf 103915728511141) (lf 103915728511141)) (node (lf 8781650092016033906830) (lf 1022413882503069718) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 974947) (lf 855780693203468336) (lf 974947) (lf 974947))) (node (node (lf 1215980696489771014) (lf 98961684070407) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 31339638579237) (lf 98961684267060) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332287348809) (lf 124806381764656) (lf 53332287348809) (lf 53332287348809)) (lf 1007675)) (node (node (lf 5972893717) (lf 125351037140997) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124558541550665754) (lf 117653516222540) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1144037465621479630) (lf 7010483402019495477262) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3227925)) (node (node (lf 125905692565667) (lf 139649520484396) (lf 125905692565667) (lf 125905692565667)) (node (lf 8338874188302428700867) (lf 8486529214475047567450) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 614443) (lf 1153025968546758682) (lf 614443) (lf 614443)) (lf 3490133))) (node (node (node (lf 139271) (lf 14630469637) (lf 139271) (lf 139271)) (node (lf 11879669927) (lf 131956697071716) (lf 11879669927) (lf 11879669927)) (node (lf 6107603027) (lf 124804905369626) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 7969849227131725791292) (lf 1859763) (lf 1859763))) (node (node (lf 10805715085) (lf 963870384741597238) (lf 10805715085) (lf 10805715085)) (node (lf 103916265447573) (lf 9371954894725486215220) (lf 103916265447573) (lf 103916265447573)) (node (lf 104576584825607806998102042) (lf 124807187071036) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 69826438225983)) (node (node (lf 1270064576834265106) (lf 1080981567239487574) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 68723570860085) (lf 1026943867054456908) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101272225) (lf 7969669061156398088212) (lf 15101272225) (lf 15101272225)) (lf 3244321)) (node (node (lf 12282290339) (lf 113261912113206) (lf 12282290339) (lf 12282290339)) (node (lf 98531217785703672605851654) (lf 1022399588180606988) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9224444023323630321834) (lf 7231970441589584003104) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3514795))) (node (node (node (lf 1646725) (lf 17046757502) (lf 1646725) (lf 1646725)) (node (lf 1071961176328683662) (lf 9371765739143089799212) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 102762974708232082422267924) (lf 1022413883442593828) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523800679) (lf 8191327250706466537534) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013723795) (lf 1026922978548154426) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 1144014369366638646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510256205) (lf 1022439174492110918) (lf 6510256205) (lf 6510256205)) (lf 17249067249)) (node (node (lf 12684894357) (lf 1035953267547095140) (lf 12684894357) (lf 12684894357)) (node (lf 1135011022429913260) (lf 9371972923417646891086) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 107598382910851810972958756) (lf 7969840197942238478356) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3522861)) (node (node (lf 11342766245) (lf 126456320278586) (lf 11342766245) (lf 11342766245)) (node (lf 5973286981) (lf 1022399588314824718) (lf 5973286981) (lf 5973286981)) (node (lf 15906676909) (lf 6789194542823244169252) (lf 15906676909) (lf 15906676909)) (lf 3375473)))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 1597573) (lf 1597573)) (node (lf 33538393350157) (lf 139651802185806) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695823) (lf 1022418280415428628) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 6936804530807277813808) (lf 1974385) (lf 1974385))) (node (node (lf 13624270987) (lf 1135001672419213319) (lf 13624270987) (lf 13624270987)) (node (lf 3959840787) (lf 9371954890327439704108) (lf 3959840787) (lf 3959840787)) (node (lf 135804653068487) (lf 124805710676006) (lf 135804653068487) (lf 135804653068487)) (lf 16443449529)) (node (node (lf 118209782145171) (lf 138547525812300) (lf 118209782145171) (lf 118209782145171)) (node (lf 11511025036863824265240) (lf 1144016568389894202) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123710025195727) (lf 7010555458514021908492) (lf 123710025195727) (lf 123710025195727)) (lf 3178765)) (node (node (lf 12013854883) (lf 1144052852877934716) (lf 12013854883) (lf 12013854883)) (node (lf 3825606689) (lf 8265123247394833252438) (lf 3825606689) (lf 3825606689)) (node (lf 62129454227497) (lf 7010609507207108591638) (lf 62129454227497) (lf 62129454227497)) (lf 3195205))) (node (node (node (lf 1155205) (lf 12080701492) (lf 1155205) (lf 1155205)) (node (lf 130304812916909) (lf 123159932829786) (lf 130304812916909) (lf 130304812916909)) (node (lf 15101190289) (lf 1022425977131155478) (lf 15101190289) (lf 15101190289)) (node (lf 111830139851395718072385586) (lf 8191327243009885143088) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 927820697673220230) (lf 1035926879268028468) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 33538661720085) (lf 963869282075836468) (lf 33538661720085) (lf 33538661720085)) (node (lf 12691792317210438467608) (lf 140754334122032) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 2056379)) (node (node (lf 10268893333) (lf 138546787287047) (lf 10268893333) (lf 10268893333)) (node (lf 103916399648923) (lf 126450682986572) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510338137) (lf 1153018271159943182) (lf 6510338137) (lf 6510338137)) (lf 3162391)) (node (node (lf 6641602578041397330052) (lf 113261777895476) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681079912863791333380) (lf 9372026973210245202010) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2056429) (lf 7010510433512864399392) (lf 2056429) (lf 2056429)) (lf 3227993))) (node (node (node (lf 335889) (lf 15033475168) (lf 335889) (lf 335889)) (node (lf 12819243151) (lf 138553901154406) (lf 12819243151) (lf 12819243151)) (node (lf 14430134419) (lf 1022418281220735008) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 7969876248729490063420) (lf 8389566565) (lf 8389566565))) (node (node (lf 1319057) (lf 1026920779524898870) (lf 1319057) (lf 1319057)) (node (lf 6936804533563976614036) (lf 9371981916323250487348) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 120410684874907) (lf 1022424880303865918) (lf 120410684874907) (lf 120410684874907)) (lf 14093884496544365527102)) (node (node (lf 12550627467) (lf 1026940568519524357) (lf 12550627467) (lf 12550627467)) (node (lf 8389107757) (lf 1080989262411497548) (lf 8389107757) (lf 8389107757)) (node (lf 1859683) (lf 7969714097152671875092) (lf 1859683) (lf 1859683)) (lf 3260709)) (node (node (lf 8486322021408760414342) (lf 125356540198966) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127007486173379) (lf 1022408384273760268) (lf 127007486173379) (lf 127007486173379)) (node (lf 7584194637) (lf 846764697855688736) (lf 7584194637) (lf 7584194637)) (lf 3457381))) (node (node (node (lf 1384601) (lf 837764092583575557) (lf 1384601) (lf 1384601)) (node (lf 7583703081) (lf 9371783753541599313964) (lf 7583703081) (lf 7583703081)) (node (lf 48934106488855) (lf 1022424878559035428) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 140750239891518) (lf 7986667575) (lf 7986667575))) (node (node (lf 7748434236364146507923) (lf 1080966172666970117) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 9371954895824997842998) (lf 105015777091751) (lf 105015777091751)) (node (lf 1567305452923551820) (lf 1022439175700070488) (lf 1567305452923551820) (lf 1567305452923551820)) (lf 17249050849)) (node (node (lf 87971266199692) (lf 1135032459349426276) (lf 87971266199692) (lf 87971266199692)) (node (lf 8523341879) (lf 1135024762163740756) (lf 8523341879) (lf 8523341879)) (node (lf 1099008066820260004) (lf 855765300040679444) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3473717)) (node (node (lf 12416524453) (lf 13825065036) (lf 12416524453) (lf 12416524453)) (node (lf 1646791) (lf 1022408384407977998) (lf 1646791) (lf 1646791)) (node (lf 7584211047) (lf 792723701350400036) (lf 7584211047) (lf 7584211047)) (lf 3539313))))) (node (node (node (node (node (lf 286727) (lf 3539315) (lf 286727) (lf 286727)) (node (lf 11611234467) (lf 15301640268) (lf 11611234467) (lf 11611234467)) (node (lf 5302231115) (lf 1022425976594284558) (lf 5302231115) (lf 5302231115)) (node (lf 8523735119) (lf 8191201135623248773156) (lf 8523735119) (lf 8523735119))) (node (node (lf 1006739467) (lf 94563637493765) (lf 1006739467) (lf 1006739467)) (node (lf 16174686381) (lf 1080958476085723180) (lf 16174686381) (lf 16174686381)) (node (lf 122610110882003) (lf 140752723410980) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114783975) (lf 1153040265150922822) (lf 17114783975) (lf 17114783975))) (node (node (lf 10182981059645284720644) (lf 5637767173) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 105015642841255) (lf 9372026953419035902006) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825498701915) (lf 17181925480) (lf 69825498701915) (lf 69825498701915)) (lf 3227907)) (node (node (lf 1318945) (lf 1144039658738401380) (lf 1318945) (lf 1318945)) (node (lf 17114325175) (lf 1135026961187029076) (lf 17114325175) (lf 17114325175)) (node (lf 108203214782563847118798918) (lf 972858890352525332) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359035))) (node (node (node (lf 1204363) (lf 3473791) (lf 1204363) (lf 1204363)) (node (lf 90673421238057828838834188) (lf 15435874388) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14966972615) (lf 1022435872601735188) (lf 14966972615) (lf 14966972615)) (node (lf 16175194289) (lf 7231970450385677025328) (lf 16175194289) (lf 16175194289))) (node (node (lf 9887652990688889487364) (lf 819754097153851444) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550856883) (lf 9372080991117006307372) (lf 12550856883) (lf 12550856883)) (node (lf 8191327264458147414166) (lf 1130506872374657072) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 135256306548920)) (node (node (lf 1253401) (lf 1026933971449659397) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 9371927876426256826426) (lf 12416622761) (lf 12416622761)) (node (lf 122610245099727) (lf 1153025967607234572) (lf 122610245099727) (lf 122610245099727)) (lf 3162383)) (node (node (lf 88253503491431971867082756) (lf 117659287601196) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4765294659) (lf 9371954913417183887446) (lf 4765294659) (lf 4765294659)) (node (lf 893027) (lf 855766399552307222) (lf 893027) (lf 893027)) (lf 3211591))) (node (node (node (lf 188423) (lf 1105996) (lf 188423) (lf 188423)) (node (lf 130304812884109) (lf 139652607492186) (lf 130304812884109) (lf 130304812884109)) (node (lf 123159128375440) (lf 1022407285701640218) (lf 123159128375440) (lf 123159128375440)) (node (lf 2007219) (lf 7969840217733447778360) (lf 2007219) (lf 2007219))) (node (node (lf 2214731789) (lf 1144013269854748679) (lf 2214731789) (lf 2214731789)) (node (lf 93091568025198314593222676) (lf 8043744285419708792884) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14564384969) (lf 124806918635576) (lf 14564384969) (lf 14564384969)) (lf 1153060609606975724)) (node (node (lf 12416393365) (lf 139647037456468) (lf 12416393365) (lf 12416393365)) (node (lf 9224218816401005428890) (lf 1035945568885194828) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101321433) (lf 1153030365788028942) (lf 15101321433) (lf 15101321433)) (lf 3326231)) (node (node (lf 1368103) (lf 125356405981236) (lf 1368103) (lf 1368103)) (node (lf 1026930679425286276) (lf 9371981942711529554020) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958091) (lf 792721502327144480) (lf 1958091) (lf 1958091)) (lf 3391835))) (node (node (node (lf 1187975) (lf 15436144742) (lf 1187975) (lf 1187975)) (node (lf 16040583335) (lf 6862999537914772619308) (lf 16040583335) (lf 16040583335)) (node (lf 5704933397) (lf 1022425977802244128) (lf 5704933397) (lf 5704933397)) (node (lf 7852433461) (lf 8191327249606954909756) (lf 7852433461) (lf 7852433461))) (node (node (lf 5570207763) (lf 1144014369970962486) (lf 5570207763) (lf 5570207763)) (node (lf 9002857885867424645268) (lf 9371783759039157452854) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224371956382669815962) (lf 1022425980218163268) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 9445881521099734106334)) (node (node (lf 10805797013) (lf 1135026961791287386) (lf 10805797013) (lf 10805797013)) (node (lf 12685107373) (lf 8043744299713359953998) (lf 12685107373) (lf 12685107373)) (node (lf 1859779) (lf 6936768486617095995412) (lf 1859779) (lf 1859779)) (lf 3227943)) (node (node (lf 7046766631) (lf 12482871354) (lf 7046766631) (lf 7046766631)) (node (lf 8486466154191170060422) (lf 1022424876948422668) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389501005) (lf 8191210140623480274976) (lf 8389501005) (lf 8389501005)) (lf 3178857)))) (node (node (node (node (lf 548875) (lf 3219847) (lf 548875) (lf 548875)) (node (lf 1532075) (lf 17046683724) (lf 1532075) (lf 1532075)) (node (lf 14698537163) (lf 140752723230734) (lf 14698537163) (lf 14698537163)) (node (lf 1974511) (lf 6789194543922755797030) (lf 1974511) (lf 1974511))) (node (node (lf 2885902347) (lf 981879285692973100) (lf 2885902347) (lf 2885902347)) (node (lf 132503030833297) (lf 1135001672419541036) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804653084887) (lf 1022420480646676518) (lf 135804653084887) (lf 135804653084887)) (lf 16577781943)) (node (node (lf 1237015) (lf 123154362794060) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 1080966172667117626) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909938767) (lf 6936696424625011425292) (lf 52232909938767) (lf 52232909938767)) (lf 3383707)) (node (node (lf 15100813465) (lf 1144040757645852679) (lf 15100813465) (lf 15100813465)) (node (lf 4228358177) (lf 1135030259721961556) (lf 4228358177) (lf 4228358177)) (node (lf 1108016365720846502) (lf 6936696430122569564182) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3506491))) (node (node (node (lf 1597587) (lf 9060319237) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 119861129461846) (lf 97318390292621) (lf 97318390292621)) (node (lf 113813078204559) (lf 1022405086409916438) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011731837104) (lf 1153024870511509552) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 11610988683) (lf 98961147199493) (lf 11610988683) (lf 11610988683)) (node (lf 12550824083) (lf 8043618184630142189620) (lf 12550824083) (lf 12550824083)) (node (lf 9076798001593970114710) (lf 1022425978875985968) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1024123)) (node (node (lf 5972893719) (lf 119852807913477) (lf 5972893719) (lf 5972893719)) (node (lf 34638710399003) (lf 9372026955618059157562) (lf 34638710399003) (lf 34638710399003)) (node (lf 9371954918371161194702) (lf 1153003977508569102) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3326223)) (node (node (lf 99517145063587) (lf 126455380754476) (lf 99517145063587) (lf 99517145063587)) (node (lf 13624729795) (lf 8855446081551400173658) (lf 13624729795) (lf 13624729795)) (node (lf 909387) (lf 1153018271965249562) (lf 909387) (lf 909387)) (lf 3490125))) (node (node (node (lf 1237127) (lf 1106004) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486540) (lf 138553498501216) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131956429357200) (lf 1022424877887946778) (lf 131956429357200) (lf 131956429357200)) (node (lf 2023603) (lf 8191327247407931654200) (lf 2023603) (lf 2023603))) (node (node (lf 10805715087) (lf 100064484229174) (lf 10805715087) (lf 10805715087)) (node (lf 103915996995749) (lf 8855419039062914973748) (lf 103915996995749) (lf 103915996995749)) (node (lf 1008925627905540248) (lf 1022424880169648188) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1139548161054703804)) (node (node (lf 14564139161) (lf 1026938371845161046) (lf 14564139161) (lf 14564139161)) (node (lf 4094124077) (lf 1080983764853276748) (lf 4094124077) (lf 4094124077)) (node (lf 15101321377) (lf 5903633724897170210836) (lf 15101321377) (lf 15101321377)) (lf 3277083)) (node (node (lf 88859811120682653817520134) (lf 139650057355316) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 15234719848) (lf 1630279) (lf 1630279)) (node (lf 2056395) (lf 828750299346173984) (lf 2056395) (lf 2056395)) (lf 3318163))) (node (node (node (lf 1187973) (lf 16912523388) (lf 1187973) (lf 1187973)) (node (lf 1071953479747289230) (lf 9297969755648862617644) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 48933972254741) (lf 140752723378208) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549861) (lf 7969876249829001691198) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013707411) (lf 963872583764852794) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 1144014369366573110) (lf 31339772698647) (lf 31339772698647)) (node (lf 6107603021) (lf 140752723673156) (lf 6107603021) (lf 6107603021)) (lf 17249067261)) (node (node (lf 12684845205) (lf 1135030260326170720) (lf 12684845205) (lf 12684845205)) (node (lf 139100905971885) (lf 9371927887421373104206) (lf 139100905971885) (lf 139100905971885)) (node (lf 64328208785445) (lf 828743702276407316) (lf 64328208785445) (lf 64328208785445)) (lf 3440941)) (node (node (lf 3825606697) (lf 119859250413626) (lf 3825606697) (lf 3825606697)) (node (lf 4899528773) (lf 124803965845516) (lf 4899528773) (lf 4899528773)) (node (lf 16980517101) (lf 8191237162221244547104) (lf 16980517101) (lf 16980517101)) (lf 3391851)))) (node (node (node (node (lf 1138821) (lf 3441021) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 123159127523406) (lf 1417261) (lf 1417261)) (node (lf 981897982089117834) (lf 1022407285298987028) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17114718415) (lf 828753597881057318) (lf 17114718415) (lf 17114718415))) (node (node (lf 11476770955) (lf 1080958476085460997) (lf 11476770955) (lf 11476770955)) (node (lf 3959857203) (lf 9298140892434703007788) (lf 3959857203) (lf 3959857203)) (node (lf 122609976631495) (lf 1022425978204897318) (lf 122609976631495) (lf 122609976631495)) (lf 16577667257)) (node (node (lf 10256777044238889312262) (lf 131948912148485) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1515577) (lf 1026922976333430842) (lf 1515577) (lf 1515577)) (node (lf 12913153249393756520526) (lf 7010501415318493364236) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3260681)) (node (node (lf 11208532131) (lf 1144046255673950320) (lf 11208532131) (lf 11208532131)) (node (lf 4094107697) (lf 1144040757645852756) (lf 4094107697) (lf 4094107697)) (node (lf 57731273498697) (lf 7305658333195195957270) (lf 57731273498697) (lf 57731273498697)) (lf 3408193))) (node (node (node (lf 172037) (lf 11543814188) (lf 172037) (lf 172037)) (node (lf 97318390243469) (lf 131955757547606) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101190345) (lf 1022420479572934678) (lf 15101190345) (lf 15101190345)) (node (lf 974899) (lf 1153025970023153712) (lf 974899) (lf 974899))) (node (node (lf 9961593089371192508422) (lf 1026919677798285317) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 33538930286629) (lf 981883680853688372) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332287332425) (lf 140749300326448) (lf 53332287332425) (lf 53332287332425)) (lf 2072827)) (node (node (lf 3825475609) (lf 125351037140999) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558541550600218) (lf 119852807913548) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1144037465621446862) (lf 1153009475066789902) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3277077)) (node (node (lf 125906229436579) (lf 100067638165556) (lf 125906229436579) (lf 125906229436579)) (node (lf 1613893) (lf 8855464095949909688410) (lf 1613893) (lf 1613893)) (node (lf 109412288176133264657432618) (lf 6493992592248802672672) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3424599))) (node (node (node (lf 204807) (lf 14630821978) (lf 204807) (lf 204807)) (node (lf 12819243179) (lf 138553766936676) (lf 12819243179) (lf 12819243179)) (node (lf 6107619411) (lf 1022407286104293408) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 8191210156016643063868) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 981884783251111990) (lf 11879456909) (lf 11879456909)) (node (lf 101716973625493) (lf 8486529193584326639668) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610245066955) (lf 138001326604348) (lf 122610245066955) (lf 122610245066955)) (lf 14093884496544902529118)) (node (node (lf 1270064576834265098) (lf 1135024762768031830) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 68723570860077) (lf 1080987063388209228) (lf 68723570860077) (lf 68723570860077)) (node (lf 141302345441441) (lf 6789122476433113088020) (lf 141302345441441) (lf 141302345441441)) (lf 3277089)) (node (node (lf 15503515811) (lf 12214501430) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821732469624815622) (lf 1022401787203895308) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941613) (lf 7305757417884556427296) (lf 1941613) (lf 1941613)) (lf 3375461))) (node (node (node (lf 1253521) (lf 810742499852582956) (lf 1253521) (lf 1253521)) (node (lf 1450033) (lf 837764094328520748) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 1022418281489170468) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 972881980096708670) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161207443) (lf 1026922978682372154) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091763) (lf 8486466144289054965814) (lf 105015777091763) (lf 105015777091763)) (node (lf 8389402709) (lf 124807858159686) (lf 8389402709) (lf 8389402709)) (lf 17249067233)) (node (node (lf 12684894349) (lf 1035953267681312868) (lf 12684894349) (lf 12684894349)) (node (lf 1564735) (lf 981902372551442516) (lf 1564735) (lf 1564735)) (node (lf 107598678076771388835266596) (lf 1153024868632461332) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309873)) (node (node (lf 11879653543) (lf 131953878499386) (lf 11879653543) (lf 11879653543)) (node (lf 7047028805) (lf 1022401787338113038) (lf 7047028805) (lf 7047028805)) (node (lf 16980484269) (lf 6936768495413189017636) (lf 16980484269) (lf 16980484269)) (lf 3408241)))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 1138823) (lf 1138823)) (node (lf 33538124849165) (lf 14362001492) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232104501263) (lf 1022420479438716948) (lf 52232104501263) (lf 52232104501263)) (node (lf 1657386792662171752) (lf 7010591507102250238000) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11476885643) (lf 1135001673158066220) (lf 11476885643) (lf 11476885643)) (node (lf 12282405043) (lf 9298185928430976794668) (lf 12282405043) (lf 12282405043)) (node (lf 122609976533143) (lf 140752723427366) (lf 122609976533143) (lf 122609976533143)) (lf 17248755897)) (node (node (lf 819738705199775878) (lf 139646433067013) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101717107974297) (lf 8043744288718243676218) (lf 101717107974297) (lf 101717107974297)) (node (lf 140202833862875) (lf 7231916387398939181068) (lf 140202833862875) (lf 140202833862875)) (lf 3195149)) (node (node (lf 12013887651) (lf 98967589650476) (lf 12013887651) (lf 12013887651)) (node (lf 1441185969646010416) (lf 9298140915524447191126) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 13282128667113555558440) (lf 7305757412386998288406) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3227973))) (node (node (node (lf 1220741) (lf 12214902838) (lf 1220741) (lf 1220741)) (node (lf 130304007577741) (lf 125358956118106) (lf 130304007577741) (lf 130304007577741)) (node (lf 16174932113) (lf 1022435872735952918) (lf 16174932113) (lf 16174932113)) (node (lf 2023669) (lf 1153040263674527792) (lf 2023669) (lf 2023669))) (node (node (lf 1187857) (lf 1080962875541815348) (lf 1187857) (lf 1187857)) (node (lf 93089501971846011145191444) (lf 1026919677798547508) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12691792317210304249880) (lf 1022420481854636088) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 2072701)) (node (node (lf 10805780631) (lf 138547525812308) (lf 10805780631) (lf 10805780631)) (node (lf 102816351084699) (lf 131948912214092) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510338081) (lf 1153022669206519822) (lf 6510338081) (lf 6510338081)) (lf 3211543)) (node (node (lf 8412490009117514285188) (lf 12080283700) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115941660810297348) (lf 9371972933313251541088) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941707) (lf 6789194540624220913696) (lf 1941707) (lf 1941707)) (lf 3277145))) (node (node (node (lf 598033) (lf 15033491552) (lf 598033) (lf 598033)) (node (lf 16040583345) (lf 139653412798566) (lf 16040583345) (lf 16040583345)) (node (lf 14698569923) (lf 1022420480244023328) (lf 14698569923) (lf 14698569923)) (node (lf 8389566549) (lf 1153029269363392572) (lf 8389566549) (lf 8389566549))) (node (node (lf 1450129) (lf 1035927978779656246) (lf 1450129) (lf 1450129)) (node (lf 9002857885867424759972) (lf 9372026952319524274228) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1126021967331868874) (lf 1022425979815510078) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 115457101795695841518534718)) (node (node (lf 14698111115) (lf 1026940570734198874) (lf 14698111115) (lf 14698111115)) (node (lf 68723570810925) (lf 1135032458745249868) (lf 68723570810925) (lf 68723570810925)) (node (lf 827491) (lf 6493992585651732906004) (lf 827491) (lf 827491)) (lf 3309861)) (node (node (lf 1384489) (lf 126456051843126) (lf 1384489) (lf 1384489)) (node (lf 127008023044291) (lf 1022413881831981068) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584194605) (lf 1153024869437767712) (lf 7584194605) (lf 7584194605)) (lf 3506533))) (node (node (node (lf 1646745) (lf 837764097616855084) (lf 1646745) (lf 1646745)) (node (lf 7583703057) (lf 94563637755948) (lf 7583703057) (lf 7583703057)) (node (lf 52232641470535) (lf 1022425978070679588) (lf 52232641470535) (lf 52232641470535)) (node (lf 2089207) (lf 891820485338775620) (lf 2089207) (lf 2089207))) (node (node (lf 1220629) (lf 1080966174076698682) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 8486529194683838267446) (lf 105015777091735) (lf 105015777091735)) (node (lf 1567320846489043028) (lf 124809066119256) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 141304224686305)) (node (node (lf 103364831690900) (lf 1135032459483644004) (lf 103364831690900) (lf 103364831690900)) (node (lf 69823216705591) (lf 1144031961552699476) (lf 69823216705591) (lf 69823216705591)) (node (lf 1099004218327990436) (lf 1153025968144105492) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3522869)) (node (node (lf 12416589993) (lf 688204) (lf 12416589993) (lf 12416589993)) (node (lf 14564270279) (lf 1022413881966198798) (lf 14564270279) (lf 14564270279)) (node (lf 8523751535) (lf 1153018272636338212) (lf 8523751535) (lf 8523751535)) (lf 3359091))))))
set_option maxRecDepth 524288 in
private def p27163 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d9c28185050a0e2daa5b3cb6716e2143c5d34b678a22144c5b44b5996da14545ce4b51974214245b74b418a1614345b34b2b96562d045ac84ef171d2d0627484eb16812cae5d88b5109ea2e1a572c143023d1c7e774871e953f0f9c21a4a7b899a2636221808292ff0134028826e9207034c138478190161e02401c80b100618f23dec8090f7923ee3a88727901a1c9a461c7bd115b20243aa489f871209b2440c37b06fa2b923e9c80f0e3d1ab60a6864981b6020a2e8c4e9127d17162e8897f0ca219242e286410c5e1a8c7b881ff01be1ab43e980831da6014c2c7888113191ab635687d38082010c6838c890ada33c2356c0df0c82192435181ff04ee3dc40418ed30b8a1944324858f00a619742f086410d460c5c35c86ad0d7a220447d899106a20dec1cf87d30d8122066838ca10b0a33ea2e8c97f0ca219242e286411ec63dc42e8862f0af61a8c2be81ff01be010c0418ed3113e1af466d835d06b60d4444081bb1159227e2e286510c92163c02986bd131a240c53d834f069a227c0dd88c294f7335c648858519a117464bf85c51ee617440ff862e92ff192432088f7880a1a822e8cf711ec6174435e8a7b11ee2cac4be897f010603641278a9e91ef1af466d8cbd06a20e6c47b88f518e23dae06e808294f73dc47b186bd1eea336c1ae835114f623dc47a8f6a9eeb3dc47b186bd165625f44bf8083051e2a7e54f834f19b53dce32486410d452ac61ad835115613dc632486410d42053c3514f6f8eb61c4a7b6c28706e93d8e7b18a570d763db427884fb16950f3602183cc8e2f1c5c08187f30e6d3bc625f80651de21efa7b6c6bb170613cc59d4f6b851e020a7b4c983130e020a7b1c6510b8a1af43208f630c5e15f411a83749ecf034c0414e9b9d360e7a7b2c14f01053d8e32886490cda1a8c169857c9ec3080c1ab83369ebf0a1c7aec60f04e13d6e22c83b107c53d6618a830f01e605040904f458d76138c27085c71e893d5e79d84e50baa118422f820b040e00ca74fc3671d3d3c6635c86191e313d5606d81928f6f202c3db4f53829e07fc7a8c0df01053d3e3cd87908fcb1fec3f24ef78d6a0dfc77b4f4d87c216327a5c81f0f0e3d2635886d90c6e0cca7a3c44b10213d1632686ec9e871ad41bc8ef69e83037c227808105213c4e35e83850c32175426d841508263c4c1a44f3f8cea180c36b4f3d83b609ba068c0d101793c4e1568f129e77172c32984e49e730f442c34f158d7a3a541a38e97055a0abc78a4f378ea21d2640687489e6b3bc40324e958d7a174c10982151d291e163e787848e1f1c3c3b547f18bfe1b5a2dbc7f10b6d3cce30586e69e3f17c42078f1e9e63183c1364f2f8d96191426f4f2d8d121b9a795c6af0cee1b6a409c6bd02c2138c27085d30cae0d22384c70910253ca638788110d813c9e10785d49e4b1af410783850c321bb432783488f8b20843e246dd8d621b72791c3e11d213c8630386dc868b1af41a247d3902620543cb470b8cf21b6a256c70b0fa512162598484894f12b432684a69e3f18342ea4f1d9df23c6e35886750c061b6278cc3850dd13c5e1c386e88f931c2c3e44f078d7a3c1a3e3c8150f8d3c5620a841300653c4e15780329e2309ec3104f0f8ace15a40194f0d8cee145436b4f0b902620543fb4f099d321fd2783c36b0d9d3c162ff8f038d621b62780c27b0c453bfe2b1866f0be615f277ec20f04e13bee2b185f51da93be677a881e8fdf1fbc2db4ef785320cca36bc6b10dad3bd641088109de703ac0864ef18fe61c5a777c2ab0cb203dc1884eed808207d40cb81c085cf0bfc19542dd85ba191c1734eeb8e663ba6407875282af1164270415582ae002c0aa4ee781e203bc32c4ee585420d02771c11f0d220482770c29f06213a463478e909b9f193c32b84a4891f121c24786589b8f373c6df81f31b8d373e0f781f11b9d3b7e01f814701053b762b285890ba93b6e0cb81be9db319b417043c78ac6159c1e34de39bc60fcc6f44ed783ee07d41254ed58d7a08242ea4245807a09140594db783e207b46db4001801a000410c81a69da701440fc80829da318641c4449d89b6175224bc49d092e1962767c3fd084e1132766c23b05213b2e2b286b90d0e1962764c66d05c93b1e0b9817705c91d6e407875a9d8307d47604ec5801a00040d385e503553b0e0a581929d8301440cb81dc8f4b20343d24ebf8d6e17cc33786c88fff204438787870ffe0ccc2d9863c8b4f169c2d5863d06663af6401880b0f153ab635d851d1d593aee03b84ce8907114c25984829d73186c21a444b90421e1a222c44500f6112a749ce9309cd3a8e2af86650bca3a8a75bc2a105c93ad635b85f706e619a43644eb38ac615ea1a2c343068a191c2e086ce9d631d04404872a8f331a4432c470d8e1a1e62757c4030d41149e35d84590a4e3ab620784de9d571aec22c8527081e139a752c6610bd20d7c3604ea18d623aaa3c4c6b11d4a1c3c4088ea10f121c244118eab8db61b7431885a50d813a8619a86331d413aa64118ea7902a1e22752c6b10f0e207c19a86370db53a8e0d285769d430cdc2d586c09d3f08241a247ef902a1fba74ec3a907f619ac1e44e9b8f2a3a66410881e9d2f139432b83469d2b1394749c45f08c200ca748c5650c2a076c2c94e8f875e0faa746c68b0dd93a2e03b807d0521) (q (ReplayFast.packedGroup 6 0x44a08bc047022d04460238110820b00dc08240b5808a02d205bc045016d073602481cc839f01240e741cb8092072a083c037020d0f0601d83c0835b00e40d641d180920742081c03702050f5602583d487af012c1eb43d380960f4a36dc6b10db51db640a876c8fab20543ec47a990421f8a3d0c7f30f411d763f9875c8e471fcc391472d8fe61cb23cfc7f30f51005640480148f3720243cf476790121d9a3a0c8090e811cd640487348eff1e6c3bf47758f361dd23dac7d50f691ebe3ea87ae8b6f1fec2db47db8ff61fe23bdc80b0ef51ece40587b28fa3202c3ed47938f261f423e6c7930f991e8e3c987a28f9f1e4c3f647c38f261f0a3d6c7930f591f2e3e787ea8eef1f3c3bb47698f9e1da23afc7cf0ebd1e7640787ca8ec7203c3ce474b901e1d2a382c80d0e091c6e40687628c7b201c31e4719900a18f2032c71b00c91c4e38c80648e231c4c03247078e22019200ac70700293eae41486de9e431ac479043338d6a0cca19ac6b506690ce635a83388dbf1ac436f44d58d6613522b9c55f0ae515d62af85748aef157c2bb4f9780a63e5a211c05308450276026809c95cb013c572481f8d72207a683c6b91a0d034602680d08b8b1adc2e24f5b80a63d6a74fc6bd1d3d3d7e1028f5e9e671ae47994f2d8d723cb2771c04f1dc53bce01f8ef29e1b181c78641578d76055a772c6bd1dc93b6e0fa8eda848b036412241dd80a207721f3c05307cd0fae02983ea87cb014c1f243e380a60f8a1f4c05307d13a3e0298e8e8dd71ae437546e98d721ba2373c6b90dcd1bb635c86ec9d1b1ae474641bf808206fa271c6bb09c5138635d84e086931af41a444e78d76139a26fc6bb09bd139635d84e48d971adc36541a18ad206821dac5670769164e2b285928243013c0904123809e048a092c04f024902f602680bc816700f4059410d807e043208fc04f023d15f62b1857c8aff158c2bf45918aca16422c7c5650b1d16362b2858c837b01040de41c5808207120e0c0410381070e02081c2878b010c1e243cb80860f2a1e4c04307910d0635e834086871af41a143478d7a0d1a752c6af1d4916062b185808d9f1adc36746cd8d6e1b32364c6b70d911b1e35b86c69f3301347cc48f9808223e27d4c5ed19a13dce2f88f729e771aec79d43c780860f1a74ec0431d39346610e82191a311c1638280149f4f019408087330e253e961f38567076219627d1c65901fa3e7a10ac5cd042a084c32c8fa188b611740194f9f8b9a172c0518f0e9f3b377c724839d1c5d3e6e0c2817f012a02ca7ccc0d3084a0272211c4231f2f0ebc1f24f958c86192c350409d813a02f267dc56503b633ea7c7ca1b0a2a28e27c1c66b0d413de62f281a504453d36527850714893ca6341860d1acb15947a64a9f8ad217340e0824c8d570c946b2457b8cd63abc2bd44118056104454f46a98d5218fc3554b9d89962e7277ac14302821a9276ec64f0c8e39c635086a3029e0caa6b2c323010523e60358023038122ae027805106291e463c8879b1ef11e1e3578ef48e1f1c3c3c348a78ef20b0418b86a2907719742f086c18d5e1b0241bc56519f5207e33f8d068db335947b9860f10de1abc0218cd10b8a20ec7ca8837103e23d445c889304060dec7b188dd0cf23bdc3c8879b10523c6c36c89750c0e1594340858f1e9624a42c6825508463b7240fc86f106e3dcc41d8f950d5e178432e86c11022208440f8f63114e22ac45ec37d06f6232a455c041008639c470548a79ee63e5435786c1102220843c3804319a20ddc78e88a70aca1a047c748a79f2a3e0c44a8f7511f1207e40f878710de20dc7b9883b1f2a3594455887706ea080c77b837b1cb6229c34288bc906f010c668886110de3dcc41d85c5008633446b28f291ec63e5435785e10cba1b0440888210f0e20fc41b8f7510813e561ae835110fd3ca630786af117222ac43b88c50bc219741a8867f1e2e229c7948f7490773e246b2883a917b0ddc78d88bd0aca3e3a7c9c67f1e313e463be87718ff61dc27c7c60f0b1e09647a54f8d9c1235dc15d8e489acb3dcc0218cd110c200fc0208043106e06947068d6508e221327c5c03f0082307c63c82bb197d3e261b18f87807e01047c2c66d1d6d3e0e46e865d11ba237c2f08f1c99f71a0467d422d845a17527a5c6090c5d3bd63608ef51e9539f67c18e589ce339f42b68e708f631fec3d84f838ada39427c0c5110dad3dfe01f803d03093ca679487869efb2074386839e9e3b1abc78e86c09ef70ac432c4f638cda3d8a7bcc8291e353dde16087dd8fba1fec3be4f7584060d3c7a14f73807a0104143820504993dc63ed880b0edd3dbe14a831905e53af675e863c9ec700fc020829f06420b8a774c1e119392db65b68064815701945b680aa9a0f182c3744cfb8c12163a678c44b0f29335e34184c30d4133462b1866b0af532863fd87dc8173011405c45878c06161a38ac8090e2a0192648c0651ede069a644c65d0bc2157c17182e103460d2c2b986c118e31f6c4058816976305040414ba7918612f25d0c7b90e7b203439e4b9d899a020a324c14b0c91200640a88010c791c5e38b8064971f0634456c8ad0e812e1e3dd8733901e1cca5c0c4f316b52dc61fa84be96df01940538b6d8fa61c4a59cc4ed16712dae5c084fb16912ce627984f116712da6071811296cf) (ReplayFast.packedGroup 6 0x351c6088c0f06160c3418483031dde441c09050ff8096351c6088c0f220a441c87f804b1a8e012487d8d3aa20f126c2518658a20b012469d91050096351c184819d21f60772882c1f703f234f41ce8d3ea2031d4c3998100a1ff012469d910121fe440e0a086a8a2030c3418186a4a1ff048c01686a921fb07e40ee50fb8b161a82779c13d1de543e60cb81bc8b2307dc2c842ad9dda163a109c2ad04260d0287bc6950d36196287ac62b0c4e175239cc5a10f961ce2879c6791e0507160fe81c4a1e31cb43a746d79fb21b5a877c1a50efd1fee2b087faa1db04fc09050eb9fbe3c2c78850e99c660e3c71550e782820492814c45909493e061f0868d09493c5633b8f809d13136478a4e858d0a40a26c5ce851b163a22814c6bd205143967a788291e05438e28d8156a1c30df478150df8b2a17f478850dd9e0616c419950db84f6088a86cc68d0b193c462ef8f108eff417414a877ea1af3f841e283a909493abe75783cca1ab147c37350698bfe0dec83450d387a23c3428a88270f621082868c52b088933c6678839e8d171ae434590cf853e1962866c20306651f563ea87f6a1970534864c0dd0325431e152810905c143162ca8570a187193435350c18d0a0c8477050bf8cc20d5436050139e121b5a54dc149099d06ee2fa81ba952f1af48094a8995362a5c54484ed151d2a5e27484f7152d2a6e5458a9309e22a6a85ec445089e034c21a50bb82821a7434b858f060642e609187ad81ee03d432c472f87a61eb439750b78c2a09b285ac14309260482859c2a305520caa858c585039942be16b810ca15b1eb43a350ab81fe0aec23782e3157d1dde30886ec85031c4c3bb82809f9b1014040807f1f9942a606f844ea14f036422650a5810201f426750a38222428600881caa13f020403c844ca13b0fcc38a509b8bb619841ad86c0a0b70a7c82d50998d1e18540ed858ea12f16fc2e9824aa12b17dc849c6710d9d424601280828fcb1f9438c5057819a415a847c0f90cb142360718102a117040400580a6a11319ac2be5087860a0bec32c50858e42029a841c0e502054206213849f07c541fe39f907d8e66040a83dc4d30e9941e6071907782061cc439e87eaa0e71c6c3ac4de385de06540e74de187da37a46f183f720e6378283ac7d30e5140f6080903d022541ce1d483c48e9b03a40a981130e821d32838c7d3015141be04980cd01793d2674c844b1e9141b63cb87951d4e3a647a4506b8caa192c18950698d6a419c2db878d104e3d22833c6350c72419678190639d520cca830c1fb0381417e0fe81bea0bb0a5418c82c0a0b71a14187505982564144074872b0e82044a82bc0930165415622c84a8a0a718dc1995051811a02da827ccf31932161467f504d88da040a825c7130f96168a824c5e90cbe1b02823c7930e8d411607e803290430fec4105043832a069a820c237037d40fe61582bd1909299e1ae835106b6299a81ac2a7206940f6399873ea07707b479a5039870a083c78c864f0691178e2f19016a06f0a5c1a68334a06b0e04819c20f069140c633486a0a0431a14810502f81e60482816c319052a0bd2815c321204508261048367068140a61538658a04319b48104d658c261a346b25027834a19942b950258c6e1b7a811c29f1db11fb634586190fd9408619086a4a03f0a7c19082dea03b0814127501b834a0b0280cc619070a1bb280bc3b90aed3f9e1b182a11fcd40561b18ee4a00f0d8c803501385420854772433d867a19627d9c6731f65404610a8346a01f1a3432c500d8ce63aca805c0930065402609e811e837706ec2be500785420d0a242c453090940162e9824ea007050c092477f8efe18f2800c16107113ffe03b844e9ffb0a841704fc386ce3f0a7fdc2430ba93fe609f811e9fef1ccc3884ff583763fce2fa85809fe3058478a4fef8bee3fb61b986ce866f0d3c10183369fd70cec1c44fe9854219627f3c20f068d3f961048ee49fc71a047eb4fe1875a0f127efc5e906ba1b027eec66710053f6e75486da9fb33be43604fd78c2a16327eac19b03793f4e1d483e29fa31b047a383349f9f03cc7714d8b88de362a7e6c6a11f9719b419547a387761e8c0324fc98be619bc3634fc786d60e227d7c5f31f5d3f160a0811e9f8708241a34fc186c60d1a7dfce8b1f7b07fc1954fbb8e261da40e54fb984e209cc10681dc9f6f079c38a4fb5841e0d0253dc5e314f53ece0dd82de9f63045439e87069f5f19bc7594fad86d61b2a7b0c09b01793d6626f8f578b7e1b1a79cc6190cfe1b9a797c6191e593c5e30b8f2c9e27185c29286e69d9b07ec0e24e978cd21a8a749c02f023d3226079811e88bb129c252845d023d2da628d8a9f88b2137a53dc3b90ae1229e30b86e690430ea41f348158cca229a055c0350155203e3578c88901b1aec7ab480b841e3c4a404c563153d104600f8410900f110453d480591563d622d4c6bb1d25169e2d485a68af7158c2bd47fb8cf63ce23fcc6bb1e5d1fce35e8e968fdb1ae478b47eb808e2da22c3c5610b0d19260ff86488fc71ad47b042e782820b9a385c6b10e1500060f480008fb3035c76643378d6a0cda2b8c55f0ae1040601b8100835300e40d441ab807206aa0d3c039034d0ef601d83bc877700ec1dd43bf80760efa053c035014d02a601a80a8822b011c08a4113808e))) (q (q (ReplayFast.packedGroup 6 0xc3618683baa3ab1bd47994fe98d7a3fa28e9cfc31daa47460ae81591e1d3c2e13d8fdf1e16188a8e7c6450c9a1a928e6c5670aca194c32584a523330ff41f2450f947628742878a4684e74144074919884d709cc2e4826aa39719a436548b58be622d28e4cee50ce2471e2e086cea38b138c27284590a6d470e0da81a09f6b0a9c7da50c58bb243128e0c0cf1ec146fe22c852909bd46f62ed90bea277038c89d508d825242328ddcee322b219628dcc14105fe047a8dbc73b0f8612fa8dac7d3232545b61f1916d07cd423e07d908ea367021c06080a8a36306540e55059811a030c09590590e9a14148c751af804200640a48405010546b61ff8082a3571a5c34e8ee68e3f1c7c05451a987fa10a41f151a79e6a1efc25e51a59e6a1d5c0c6425381a6094a8d1c42520dd468634c86930f59467e20183c4a33b10148ce4253885202f2124c2490b82094a8cec14d01ba45ea08ac115233742b41eb51999d62044283ec4bb20fa1eea186c30d09714406880818c816b021c05a519787520fec1e251958806133a8c9c089015145fe098917e96d71a242968b6aa323134c51e518f82562e3c089518d829a033c0c9513b825241fc89d518b860646260fc832aa30f021c06080b6a30b17b431751838f5a048240fc6f5103d46061ff83e2a2ff038c775517d81d60482180c30105ee196243ac7d30ec645f2439c87510e6020a8bec4190776003c054509d809642728bdc0190042020a8bcc19b056145de00b801f0105422e3e9908aa2eb10640545173880a45c606e8446a2df0b2c0e042d9821a0b3416c8658a2db184c2c750838262420a04bc097013217528b5c491085943e620281430922133a84ac1f521f11c5e01b871687ab0e9c2c283d4885b050c8174425884a10b42ea4f17880a154c227474f8e9a054c02d874f0e4602a25b5c6170dd92ce61bd82031e912cde2968f16965719e41be83191d363c0a1b7c36f212910ce2198b2b16d613dc27c8b3688672ce4595442f885e10cc2ea516988fa044a8b3c0d9013202ca114c0e505760402110c2210b5608a28b2c54308da230e0c688c30971458e0a184910241073e3b481cea2c300c40e0515f807204bc02383f92075457609580e9171e04428adc0e5026a11b45c3c103170e12e28acc49901ee04828abc0f315c9455621883e29d7701ec75d41ab83c206540d55079825241e2775c18d1dd6040a8a9c03b07ea3cd28a8c4010789453e04680b4971715b45c54ed79dae096418881dca29b4534652839d197d45361cc839b1945452e04d8f0ea293030c82c51418b9a45028a3c32118814516027805120d5450e8a189fb06f227928a1c37b06fa2742895c9b906f6273a60ed12b18ee32fc15e8c1c9fdb17dc3218feca2830944830824ea27f305409a8c68a27b04a489dc0e3022144e612e8c04a25315b463c4ee9a2523ba46425137857a410a89ac1390262309a899c041007a0942898c0c7225f022405350618ac615a4830512d857a2afa895d12b183e0adc60b512b85720aec63c512983da079c6395127807600e463e4c91832a3242891d1230e21449638a87110e42422e399908aa2471ccc0835121806e00ec611511f85ae310288ec049008a2ff2881c3ff22053086610846f19b9446e097847b2233044c5d084b8a22f029c38fc71f031931062b185691881445621483e4a22715b463251118256044a887c7a10e85443602580471879442e32586530aca159c25584a9084e0f92884cc6508de31a2882c42b20dd2026037807901b2037c40450ffa1fe3162881c5650ace12341f350ff8b0a319a777c5951a090a36146862e9a9b0bbc61748bb807e22ea6a5cc8518560aec6634d49880234e26a3c5630aca2e545cc8595172d35164118ea7066934fe663839d196934ee63b856d198534e606c844e9a6f3bb41364d2f81b2111a47bc64b0c8623da695c515142d31060fe81c0982319942b682c096b31b445b38b58981f33d467e847d188124f6143862e917703b404a8f0e8de31bc479948b58cde1b3a419c15f02b600ca0ddc6730375016602380591a5d16262dc85c104e10c2e77690f9061317d475942ad8286124c0914059861219b40248d3b00b20c0c69f83090096351c7798d2b1d3a19ac6a28eed0616353202cc3090096351c02c8e9d1a8901666078d2b1176012c6a382ad0926352424f8d4b08ee0c240248d3b08de20cc02c88b5127a16242b58eed1a7215b46a6493d809e150469b813f01ba020c76981f51a7e0aec69c405988de11dc004800500ae01641598671020a24f439b873b0f421f0c1dd84f90971303e184866d1de524de1d483c89177012c1fe8d468b13002402b805909720efc186c7a10f7d0ab618480491a7635341868d490b1201fc0408123005a03ac15681dc8b130c346a48d4d0b12440c09145898612012c6a3802f01d60f9c156cd2b0096351c0248d3b0b1218fc3368e9d0cd60ab46a28d3908de15b449b430d8096351c0248d3b1a9a0c240a1812301d619b474e869d0cd634ac6a28d3f1dda0c2e69c82bb0ada22ea184c0491a76012c6a38c11181e0c240a1849307fe0c2c091802f0f5a162c1f3430b861a0c0c3514309a1fe34dc0248d3b0096351c18490fb009234ec0258d471822303c7fc802f005a03d40ee910701020f9a184d0ff1a6e04fc0248d3b0096) (ReplayFast.packedGroup 6 0x2f2964c6430ac63b6c16f52c7818a453a933c2a924cd4b16061818c8f130dec3c45249a37e171c7965047a08e145a3f7cb390ed51f8e7a387e2859f0b3c32c46399d4e18e43f7434582c20d1492486e50d9619143238161068e174c2724e479c520e7472352c3808200fc17252c18896433286ec6b121b94afe2d29206a57b177c78052719e7649c42724d2b9a5628c295dc5ff0bb63f622d9c78b0b6543762d6863d10063d3c2d9c82521b916b62d985aca5731c9c05c52b794a228f42898a169e4f183c79352b59cd2397c2378d76a56717a41ae8fd8a40b183c90252b18952129c22d83e4914f14ac4534e9582c23a52796c5291e594abe22985a6a4e3117c23092710ba94ab620083cca43f0d9490f52ab86d63ed2308c14d03250c7e14f810b063e0b822c6c6110b194aa620183cca54f010c0208580a54b158c952521f870a487a952cfe9054240442be815d036e3e82951c0b103094a860338032a53f051c0864fe782c23f9a3ffc16106c606022d3c3510d5e0de414c867d0b4e1ffc360529d8b96196294dc6830cda0a8410a8fc09f670db47d95299854a196292fc45324bd18e62d9863906651c9620784e281530c7439280a8a52f13bc50752958e0a1c72949ca4709e6283a948d05d073e068c13b824ca51f130c3419054a51b1a1433683210d4d0ef62b683bca51700f401f817c8f0b1bdc3c28a0ea51313c452350c38c8a430a7e0c2a11f81488e32284e48f0b13ec91147258f0a1c92610cc2119c14a1e153838104112a8e550859515454a16323864f0d4d4a0e7a38fde8b2701440298592a503032c140521182c2484293fc3671fe149f60cb8312a4f70d8c7f8527982c2438a47dc8fb03191c7e04480c70e3d49de0728100a20303940989100a4bf158492f521b8552486a93ac40f0a3a138a939c02f00623dea938c211041a00ca922c6630bba491453d526f8d6a0a647ba867d1d79407e336901ea4db1a5416c526b88b21962934c51b2051499e1558032a4cb054419c52638c36103c2ea52618d1e076c1894cf1869e33c4866525f8cf6200a909c2a32425497630886870b1d496e076810ca427081c9095259841a075c0d052578b9e423c2ea821102c9489e9138164a4ab010401e82489d1b18641c38e8c96bf17742ec8b5ea4a700bc0b2525193f20d3c4d9524f81ae02ca926c16d05ae0922925c0f323710eae1d584169fcb0d847f2524989c2138c32b85d3068d35ee2388d7aa06719342734e45870a40ca70fc7db0c4537367228e1f07363732923c4711add49163ea8620a38f471c1a352438d02163a7dac3811f69490613d89b4a4533acc91483c4a47f0eac1e2523d8cd63f8c8cb857ea4471bf4911523b829204321efc05307be00ca5e6c595179948e62ec859521be1f5481352378286048291ac1db216d48ce1488270a463037c148522f8766118a916c26d01a209d2915c1d504dd48a604081bd0af93716714838f1b8908962ef8224a44f00ac23152258d6611544004163854e40d422c816308be20140ea8032a4471bdc53250f386fa43ca910c14102412b8e571837b06f22bd2571cb1d06fa2b8a90fc20f1dc93cbe2918f2ea43b19e474c844b1e0616c47a1521b841a07540d045738bc219742b95219a42a20cc27084e308c2485e20a8032a42b117c20984dea42706cc0d0521185423f0a907c34d0bb2482438790cca41b17fc1ac827b1655482e37b867f0dd148260d2820321b5481e1a886c11022112c1bd86791e8616c47ec5065902216c48325205840a17c42ea47f98d9a16fc3fc52038eea20728edc5550d513f667ec8f02931b11044c650cd852e0d4c86650118d7a40422e7c5cf23b547f62ed91fca123010c84851e38262478a186c3f50619459609c9164a0fb04d483e42d9828e0b62775c1311dd542ee2b290ba842b1af410a4fa580a63e92872c67921c93c2e2ed8f0a96730d3c59c505981d241628c7c0e9231d21d60638874a40314fc8bf50d382560632833c60721a516b62d69066a3ff0a648ff50f38bfe43ca8f3c3f923cd478620091e09ed7013c7b54229826608a21eac3f707a945a60979168a26f078489b428d8be20a328fcc131020542c60f390b0a3ef035c8fc51c9828647da8bec365239145be0fe916ea2e704f48be50f98a8e43e28a0c55522e5410e0f09042901316ec40450af8b76450282dc147215d1fee190905a8c0b18143fd508187fa4202820c1fb20811fae09487ea8b0f19d42c347d983fe1f6202cc04500b124de1fd8936878f100c1e347778d0e1dda7fac6731fe93f4e1fd8fd288470ff421145c58b7a171276dc0411db543961bf90e51ded47fe101837f0665476e84780a102c90a9615291daa3fb3f648794b87826a2e1a8fdc2872039475633f91d4a0cb112c19945a58b4a16ac8324f6583fe3d921e4c3c9005602ca8fcc1fb046e0a428fbc495024547d61fe842707d147ce30d906ea3e3011c0978714a01b06f480681be8353079c2b68195035147be340858ca3db0f4c00780b683b3014401981d9023d47ae069842b1ec147a626184a6a123110c84883c4a09b039409a904ca3cf04ec25f479b80761e6c38a8009077547962e485d30869478e2388eeaa3c3010c06c8083004a0f228efc683095d477606c80b2a3b70a8c01951d981b206128ebc42b01a6111a7b5c13f1ed5)) (q (ReplayFast.packedGroup 6 0x15949ca8bbf1dde2f029cac1f514c634141918f95272a2a8c13d923119714e562b193931fda2f2c27b8d46a727451c643856d078e33ba5f8cc871972086c5f841f58c96190c3518a631992192c32186a70dfa4e2c0fa538d90663cea9c5c5630aca29642ca8a5ea713158c52c4aa38ac6159455152458ada29620fac1f5219631b20faccc703ea32140f582e90c96195409b8d3f0726338c12c8313193a06540e5871b0f060c741598ef31a953b5e2ca924483eb158c2b481f503863fb4664c64b0c864e2c35144c18d461a9c261870283eb01048a286550ac615a4321938d05c207d40fd9041037e3fb476b813d01d633247cf82850106192c321816722e64e2438184c10d4d3b5e32585cd0caa16ec2b285691dad3326325865504ba096c18741f58caa190c9c682e10b9a158c2dd856903ea06fc1278173229907d632a8643271a0b84863831f0082192c040806b00f207d41898cc9229b453462f8c5d072e316a664cf0f0aca159c0b381731f3e064c09080bb07ca332432586530aa2155c2524cc999b233241cb8cb8a71b298c2b18565271a4e441b68d05197209ec55153918ac615a411a938f83f606fa9c6c3710c96190c9c5c6a70aa61c0a9c4ccd919920e646374aa5834a2a9276bced720d54c461018297073a0e4c9888f78a70f192c32186a2a70b1e145cc4f91852e199410181a51ef23e4416053838ac6159c1e54b6d98ca2f9c62780c702622db28a5c0f322954e06381937f8f0a351a654ccc119520e74630537d8f0a1c0a9bdc40508994de62619030a6ef17042e4862e952f19b49618a969ecf10147b35375958a2e5c5488b9924722e529b9c2d506551e669338798a1ab19fc37b90d4a3bf014c027845923bd4dc603684cea6df01b403484cea6db0ffc1568493005e0f8a9b5c67906fa3dba9b4ca370a1629329b3d17320554d96097874ca6c70e6c1ca8e5aa01303ac80451ad80a646b274fc1611d3d4d860a0902ea6bf208c753935d86f643329adc7bd097d1b7e33b86dea6b3147c90c535787fa0f9a94ec6330d814a6633686bb0b96105494c44e78d764a74273535588a619dc86e50638c9a13643734fdd88aa3f723c3c65d240d18c6101835706f61e1c318863320c518c678186310f0d4d4e2ed86c08f8b17bc96c45af9d321f1422b85110b5e3c52935c21b17b1419604a80329e671aec9354eb786f616962d292ef20ca1b0272ec66d008200fc1714d758cda431c084905f1d6d2d465b38b508df31be479940579aea11c472e40158e6a005402b8100a6a301243b351fb8be247ea9a7c35116392bae27d8aeaa69b0d441bd8f1ca6970d441bd8fd8a693089c06482229df33be436e50538dba1b6c2d89052a68711bc6b850258df24d0a054c0c7031202a273ece7d1c093bde3588607080e16dc3c68827204a0cca75ec6b105323af477b53478bfe1b729a2c0df08914c2e2ca930aa59b19e495f47e38fc64b329a1c60b21a94d0614c8800a67f19ac305867f266d4cf61ff83e6a677103c29584dea6731a0c35353378bda46147c1857b1ea73d4c351533581e64cce04d8164a6631bf47e4532f8bde4cb637d9324a65719dc3f85329880242f2870c20d24c5428e33c90e0992319fc376476783c232423a0c7410ece428a993c125023e1a0c3d653258cd21b1a991ce3f1ada11bc71c50ef872a392a082c13501ca041206bc0d705213a561ac90ee88cf3a543f940e781ce119c775532183463bfa5b6cb6d22614c7e0718716a5074a0c7ba531d842e0a0298dc4570b4d4c6677f90950b1d4b2632a92c89e4f1af479350178cc6405a1dec3f70779498e35d9262a01f1aec80745e38cc6178a947c51b251d29ee3318a7a96bf176c5af50278bca409a987c6f3263145be0cd916e8fe70dac0b083470c8e4c3c3f950ab862e42aa7bbc5e5204e06947bb53198a3e4c5c36392e90c7e171c86a53178a3e16e42df90d50c9a137a7acc63f0c9a3d62343c405088d1636343858c8dd71b9c76886eaa61b01fc986467186e219c28dfc6f31f913e5e8df85271f2d4c562f992a69b0711ac6c153138a02137a988c70f06654c3e2df86cea61b01dc224530b8bfa187a984c08d0e99373e35c86890cb212bc6e781430f5a047a81ec0e320794c1e143826e970b2e142838b8ca60b1e042d95303869a0b0249ec5f10c1e24f2980c5dd0c454bfe2ff861ea23304bc88c52fd8eb61fa297dc40f0a3a139a338c6710d953ac62868f208f933ac48a7478f840a183c143826c8dbf3d3c414878f0f92115c28886df0b5f16bc26a4ff78c1e09ba082cff702093d5e27084e30c8a3d5a95fc29906fe4afa97cc20504dd1a362df85c70c5d08e634686150b1d08ae11582390ba94bde16b8184a5eb17fc979c60714314bc609e8122a5df16947ec500f8aca403a86cc61521b13ace3468eb2a5d34ba436350338a56103c81988a6a5db1914975c5bf09c947f62ff91fc9faf07fc76f4eb39d66465c7eb500f88b2403a974c64509bd4b9e10190e4a5cb050409143e187c23aaa7c0c40f24090d161b5834487c31a341f08f8122ae12ba971c5ff1e294b8676d8312a5bf3dc47bc52dd852e0b12849c37121254b6e22587d6a5b319c41b886c8a5af17241275217a42a485c26f52d582be105427352d383aa48b2968c5f1049d4b3e2888a30a59b0d5c82452cb819e) (ReplayFast.packedGroup 6 0x2b141948083051606225b1cd0516871bec4cb4aa38c96190c73849978ad2158c4cb81fd037e3fb462082b305ae2a8c6768c2b1a0a1c0c34f853b19fe0fd409a846f236e041a551c5690ac6265c0fe81bf1fda310416980410aca2a8c9c08b4319b20d449cc8595132241ac4fa4b438ac615945e64aa3932e15a42b181fd037e3fb45518d4717920ee45b14aa3a70233ba4cbc5bb0c8649144cb8aa326fe1b3c3814aa3932e16ec32186cf248a1a7c5514997a48a265c381869f26fe2a8e6768cff08d6251c4a18b9b16ea2e242798b42932f49142b185651fda0dc49ba869f132e33b42358cfe932f49141b8869f0ac63fb42b29375132e2a8c13d8aa5196211ac6564aa583fe48c24ccd1091829265e9228563270a1c0c7f68997190a47845524997a70a2f0c4cc89971a8e13a45ba8bbca70b4e14922538b9a0a33bc2b68c86a48b158c6828cef248a321a533d11318d9206e1a58a67103545161a585cd0b760d741a89145120a2f049c98250a28b173432a85bb068e05b48a24c1f99a6333c2378c1ea6274e6c6584aa597922a9456f506b8b9a195483552db828245ec8dc41f5a04e4b6c866406580ca07d432186fb0b761b1a8f0c5bb21252a86550834f165940fe2b18569271d06260c48cb49157316c10c8c5e8313158c2b4807901b206fc9c54065a71a06241908ae1064a0c8c8a388ab00ca07d42e185630b764e54615903f19aa411431791e10d3e33b49898cfea72b4e340c4832115c226744558065117605e42e6865519aa0d1c1a68b30a71b22ac0c481f5271a4e54036803d08822e029cac3210646051c06c917b02194e4e01e85cd0caa22ec1a38bc1015e0424787538da71a22ac0c4856306460c948f0538d9156062403281f50b8616ec6158ced271a0c84822862f0d3e1c0467f846f178e2e42822c23b02e241129c6c8ab007a06240328cd506b60d441ae832123a7170c2e586550b762acc46491d314e14c4e2378b9a97830d441ae8a7c92432fbc6428cd5043e2a9c1a88a7c915722ac0c48065228e0c8449081f5031222ac8a385cd0b764e4c0c4832100ca0dd45e08aa69243085c1ba881b06ba3352455c64b0caa0e044558920a5432f6462d821b18ad49ae2b4856700de4a828a2c25121ff229445191d0a19706fc169824ea08b40d41ba4d3b873a49ac62b4cc58ca6173432a85bb0ad2159c1268179015e05c48224921a06a47444cd892109f6250a645c6550c860dd40ba82e29783299c66a481b8ac62a9c40d8ae09757172c32984e50865263e059818291ef328c63b821b17c1206e5989241271920262e185bb0ab218ba0c4c4ad031215162aa90ca895b192c32186a6831307d40328c6d0c96190c351862d1a7d01960fa864b0b96194c2b2864314ca23dc35386a309621c049c4862d1a7601940c48bc12196317462d83971076206c256854526262eaa0c4c1f50c86192c35386a30e0201940208405228a0624404836d2729062632586550ac615a40df8edb00f20622404c4050c9619542b1856903823bb4404818980fa0c4c9d0819321fd019632586430d4e10140fa86a30c5a19542b180651dda0c4c9d085651916297a032c1a30c96190c353840503ea1a8c316865d0bc21c0432a93a505c20d2c41d8819194215dc01d83f706da07d430e864b0caa158c2b28569037e3b6c0ef83132742322c4c785a117821f3c0c5818900c9322e662839d195e16146454cc5991a161466253a5830e0b6c8a641b9808217342dd824f037203640414d3b83ea192c32188f70d461c0435390cb03ea192c32188f70d4618b49c486a7078e34ec889839d274731d42b68caca74315942b3849307cd31ce639856d19294e7e5ba8432978f13dc27c8b429307158c4c18bc6a73b3a9485f8a7c91ef16ec0fa85c311ee18bc34f8321228e29949c4865d0bc20c5c2e6939f1032205c650877b273a00f4462824d06b6228c4a181a5190215dc23782c6a73f19742e685bb1fbe20ec1a5835b049629c29cec5bb03ea170c47b862f0e0229945c085c30b9a25fa5c0cb7517014e662b189871306170c2e586550b760d448e98b2c91ef09dc18b8a6503ea16ec190939911ee1b64380897309ee250a9ccc64b0caa158c464898711560d6c1bb8f7d9efa20ea47bc1f50c5a23da835d1d1068d23de47b80df0d550c463258655062209648355113a226315a9cad28d0642190c32a85630ad20b7c9ca81fb050e06fa9cac6550c860b848a6918d218e05cc0b38f9ea7270a1c1264bcd979a2f2a9c6c35318f14e2e642821b17dd49065e581a5154d2a762b1856515392f1e2768b7517712e065e384ed17012f1e5d984f916a52eae5e084ed17752dd62b4856727192a7656d859515b9187e2dd86430d8d07d60fa8321153a298c325864316ea2eac35086fd0f0a17642b28d4717362b145cb909b0bfa20643ed861e97571a7c9c98d0496eb0c8c32586550ca2158c2b286431306261c5e38b950f0a3e5426584c3173a3e945d58cf907a210f45ba4eef852e0d541604a9d83ea3bbc19087031fda298c2b1856524822efc5e08ad524722a72920c1f51dde1a7c531924101ba1c0c7f680df272a4e644da524194c607d477787031fda0c8c1489241271632d29cdcc1b08de32b29ccc27b0a86316a9caccff272a32c29cbc5bb0c8605dc367539584f62a8a777ca630ac6)))) (q (q (ReplayFast.packedGroup 6 0x316c62b8c65130a0fdc13f81ad04f609e4825427f8ec21d6c3e7871104fe168a463c997153a2b7c3808bc715a9231672e88c48f370e7406581f101561e6c5508cc307ee2a9c4638375153a4c72553c0ab00ca1954321889f05c52a86325864312ff0f1c353479b8c9602ac32186a7078e17342e1897f0156330c1fb817902de2dd45f08c4d251202248ba84190f361c8244fc5cd0b86159444f499b9192251c57085cd0b861f9c032856506c6266c44fcec1113d266e3f388c9128e2b841b1836d0156019464583891951251e46487e70156158c2b482b3128e266c5e58b3106ce070c40d8aa69337266c0558319198d266e32580ab0c861a9c14a87e706960c649c4883b102e1dec60883c71985265e0559386932300fc2b48567013603b40194947865a0c64055806512430e2466048c98fce0dc405588c9198224843f349438df618ba490c0651f8d23263f3856511920c6456e48c98b76190c3638fed0ac60c641b589208fcf23243f38cca92432acc5388adb1eea1bec3c68adf0fb6437a3f3c0ab197e1f9c49089431f1641aa4a1c0650156250c65f87e7118a41aa4a1c655197e15943218942924301941c447e7809e01443f348c98156158c4a38921004201a447c88c9021a3072490c947114724847f688a3118a29c41a7906b1565228e1ac834d114641ac53e49219242266c570834d20d62cc2490c35b1241260e6198c430b0a30f24a3c0650aca190c055865505be3b042e185cd0ac615a44a3806b009a06fc1378fed050e33224a3c0ab0caa190c1708e5d0b9a16ec4a3834713061afc1a88bc1272647ec12790c71f3e2c7412e937d19c9260e32a85cd128e0d1c03285650c8602ac16f8ec10b86260c5988fed207e227a4c1c9470c8616ec1a786cf0156195472e8643218e3c3c032856505be3b0417085cd0b762a9c0578f9f049e09748048cc119260bbc61c49739a9a31624a3c0ab0caa397432182e101da3c3c032856505be3b0404d80650b8617348e8838904e9250e16f82e11d8240243f3481b8632069463b47e7986e0bbc6474767a07e32d236cc07f01020caa2d0cc67020b31642c28c6c815b02b468240aba7060414055818985a63102055c105132e01942e185630b7602ac4c381890ece07fc31786fb0e022f2c4c18bbe8313062434f856301562e5436c846b08e2309a140c3f707f233a20e4cc7d03563252055c189015601944048c73020a07243b38281037216141f989970c3a16823b3c14726e516862b28065101231cc7748b970d3e16843b387e718fa1c6c0ca81cc839315940558065101231cc14081b90b0a16ec4cb85c303fe18bc5cb878500d61bec0e448098aca15a487e46d9984611b46744281932e062438081891686014c0e4c43316ea25cc5e3899a8373339c2b68c7e831304142dd89970b8618bc9c880df03fe01943258fcd0ac63e540a7938b1ed10416325864303121a8405589970df60a0488f81c90db20a0488f81c9132e1bec055861d00ca15942b482b3064e07747748809173617342dd835d020a09440dc93929013333c63c8c8f07ee15b40d592fd0b4507260c481c9101211ac669480983920a044cb86fb031202ac2e685bb101218b412581051286206c10e821f18e9250e2e686550ac605b41a38aa10ada11ac640481b8b9a158c2dd825117b604142b6835d1795072614089970df607242e685bb18fa333c404881b04a22f9c10f8104903705b45d54809828e00fc03285cd0b760434195802103fe41ac125881a8503265c37d8189015619542b1864305020b9436c8c1f10121d9c63e8c23057a2b84490c8c506ba0d448e947678ada1d9a404cbcb06b62b6a3b3cc8108de305a36cc56317362e54562835b2252333a140c9970ac615a40fe81bf050e0a02147cbe717d611bc5e94281932e1bec02081c9051e15a42b181fd037e17342dd824f01b206240e48280851f2e6c4a38b808503307c989839b1d8626620e4c9970e023e540c4c69f029e02ac4cb80650c96170c2dd85650ad2159c321862f0d923f340ff80df03ba45ec8bb86d9006646b44c880ad993e161467c40ab9a0a1a7c6828997015602b4380807500da2d8c9cf4105a28a2a9a055c99700f207fc65a80ab19aa0e6c63688091d8502ae0fc8c9d009207fc65a81fd190a077c6768cff07ea00ec2b18189015630ac2378b951522069413c821b020a2fbc0b88c54815707e464e804903fe32d40fe8c8503be0fd416a8ef302ea05e46218c6d17de04bc065821b083202aa0c4c99719fe341467685cd0b7607fc0fe824d031205e46154189842e07e464e804903fe32d40ef807907ea00ec30e813505021c040658ec318d902b66768cff07ea00ec4cb861d00ca15942b481dd193a01245b180ad042e06e40c4834b03920cac9b982b305a630ac642813508de1d9c4a180bf0105072602483f500760c5c03285630aca049c0a58147028231b46158c4308de2e545cb8af51736072417892811ef906262b280650ad207740dc85cd0b7633548998189028e30ac2378b9b20d64d3a0c4c189065506e62e185cd009a4c1a0c4c5bb0b9a44cc041828f0372092a056cb6300ca06240a393730656335401f85690ac606fc0568083228a2672056c03f00ce41ac084926b015a24820c4c5690ac606fc6428cff19da265c615846f172a251c4a18a91034a) (q (ReplayFast.packedGroup 6 0xfb402f8ced0ae60fcc2d18ce70e860f94396841d0852414460240b9809202e44048c948f071e0c65687cf101e03940e5873302020acc15e8c4118f91f3e0a580d9007a072c3ad8135025233a461d84051da63dac64a81fd18fa05dc6678219226d1e0e01e80e503961ccc0ff8783020204d40948ce9187610147b547838ad2158c8208c7d057a203a3accc4f01ca072c3998c65026204041598c4118fa0af46678759195a07fc3ec862d1546187c822475998ca04c4627803701961c543958759006e319409880cb0e2a1d548828ceb031a150467787658d3e33a23acd14f18091d062b18569042e086c82f8c7c8e5303943e74229809a07fc0e587d30ac615a40208c41037e4104159821717ce422c8978129189e452c61d41e183da33b20e5c73f03c2072c40441e183c230ec07182290e7e10141fe872919d108a60f08c3b0e7e038c32586550ca21594321822919d2442c7d28729a2d2339a114c1e118761cfc0a787eb08ee08a46758547099d168e61d85650ace0fb467683f319ce0f9c2cbc4770fd50bae1f6864b0caa19442b2864319d20fc488585a283c31d0466e82eb195a07845f38729227107863a08cdd05d632b42cb8c950eca158c2b4904118fa06540f081cd19da16141fe8ce68e531ca405ac0c10169165e06f81ff25b50bae2e185cd04ee09bc06982eb028217342e1827704de049408f80270f0632540f18049006e1d6463281310b2e1c423acc14105d617342e1827704de047c01380bd024a192c3ac47838c9602fc06580bd18ca1d6621584290326155422e474186ee170c2e6826d06ee050464a8049006e192c2e185cd03fe1d0403286e90dda165c676869f03ce1bd49058ce9026a1c4405f8291042e09d48f591051eaa2db23a0ccef03fe0ddc0a082eb192a01243b280370aca165c676832b0d3e079c67481350e2202fc3168aa50e823f94673858503a20dfc4fa474187fa45ec08f42eb992a0bac0f38cec85d70ba43b29147236231f2114c4770aca159c23d848119d24cf467341cb86060ba489e8c3a817301240238c95060630ea030ccef00c2049c09b813b18ca33a42ab8f5480c308a405c806103ca01242b18569039240fc820821717ce00d438887070fa61c6c0e5800d014d07260248c7d224e06547dd40b983920ba41779009187501860f28cef0b2e30ec17785971876018402f83ed19da0a041f980df0c5a154c673844d083a10a460280b90e821caa0e4c1c918ca0c5c18e82eb05de30ec6118c7d032a190c099912103ca012432582290b2e1c1c38d81cd19da1614673875907fe1a9a3acc5650ace0f9c9d08477093e33a46758541234d165e676857387da0a041f993a119cd072618b831d05d6308c63e82bb032a04cc89081e5038e012445280e102021cc439b871b0eba07340e482291e6a165c676431d8caa190c9c882e120c10bae611813303ca31f40ca82bb03961c6c3c1831c856f038c7d3422983ca017c02d87e718fa065440d8cad113e0adc632871b0ae6072c61d82e9114a04fc07580f31eaa308c627853b024a11dc114873b0f8612f42aa8ce8856f1d643f38c7d05d630140608be7056e228a452c2e905de3fe461d48a3913e319405f8cef0ab218b47458192856f085c11d9043056e333a175c89f18ca1e0c3f38c7d00b6079412e8cdd05d60e2c18e8ccf057605d4611489f8726030c89c8cdc8fcf1f9c656881b819603241cb8c6517ce203e0bb8cce8fcf0c5c32a86432722418466782e10732319467781450ab23d523e7c13102011e6e404827919861d9e1ce8cac8b473e94673457383ca0bbc0e5431b8b76190c36741ad8186032c5ff40ab986a03ac60d406580ca265c18d870114ca2f1c52840659fda15cc2d18371139e15a47f68563038615cc3b385cd0caa06b41bb834900ca02ac9c4881b21fd1d9e03280ab0ac62cb440d8a7c8b4701940d683770156173432a85630ad20d045968a7d0b46070c40d8ab28b47170c2e686550c864b2416f903f04d915ce0d6837900cb01944f241ad80ca06b42b986430ac62c04055864b0d4a0f1c6778aef07722bd22b9c065035a15945828563160215cc2ca8b070df62c243808afd00ca239447385a28ae701940d68563160215cc5848fed14ea1d9c3cd8c85034a0dc4555479b9fda158c2b4939103860d9444f47678156331c03281ad11ce19543218cd511460e5c3b382de8ae701940d685631602178432e879b069620ec40c8ca10ae615c40d187cf00ca158c58080ab0caa190c6a5880f15551f3e032817917de1064577479b80ca06b447288e719aa0d448358ae68b4713b45ba8afa835b265c46481ad0e020c6a13cc5650ad207dc0ee41ad8fce168c0d6831904f106b62b187e7119206b42d18703050e4e4413b834b01560e7c63b879704f22964384883b24811d864b98c5c8b47232418d87010fce06b446480ab0caa158c3818f6d050e168c72e939e8b47261c4ce8905114a09fe32e9282835b01940d68ce304fe0e2218dc0ab199106b60d6827f928e1f9c13cc363139d06b63f388c9128e266c03280ab113e09e40d6831b124109e6055864b0c8625fc89341ad8caa02ac46288c7154e019444f89970c96158c32181ad0f36328c0f986a7078e4e8c65683f72702261430e87012096062c5df41ad8156192c32186a7078e05d42b18db714ce) (ReplayFast.packedGroup 6 0x158c2dd856918ea432c6204905a36a1c42481c8c50b46443238bc0e50e2d23e60f881e903de321488f8cc691cf170c2e685650ad207e40ee8ed305fa037c48148e597b6447c5f04723809e1c8a464c0cb018e2f7a463c139025630fa462c04b0092325a452c8fb229d228e0749118913f0bc412e8c6090f3152c3084867883a143495b481b8b9a09c2404c129263d1f9e26984810e99168e181880880c34e0c03045738dca14d2175c5e10cba3c72114cb4116b1078660781e108f211ec61e41e199e6120461f40b9827e40ba03ec04f01e601f2030c0610ae6154c67740618ae614ec674822918ca04e405c8c4f00c230ec17580e90b46044c3a387c3097901860308c23103615cc01f804f01d63c3c0498c050fce08a463280c30172313c2b9853b19d204e40c687510e4e414420e8ceb239a107c0f0481b80c2308c11480b90ca631945f380c7103630ec77985cb0b7613948498766903702e4627822918ca33a42b9853b0b46463a05ccce90452319409c85730a76018461182e102de05b46028ccf17ce030c05c8087222d1f9e2a68cee86370c6c3b3c7670f9e28ac2798a208f9f13bc27d8a448ecf283450184f113fd08a611485728b4711dc23e81e08ae70184611857301d604f43e785a3103600fc5ba889e8ae71f3c2d1881b0b76190c61d87670ae6168c674806118461f3c40d87670fce31942a1847702de05e46278be7018e463a40dc64b0ca61d6602780530955168e2d185652206339c3ac8051192a33b42c28866901f13943f347598ece10cc0308c230f9e168c2488c3b0ece1f9c632881b10f2203c3ac47e78b76190c3f3489f8b760434849843290371f3c2d1849118761d9c2dd8643103615ca43cc5bb0f9e168c2488c3b0c860ba440d86cf0ece10ca40dc7cf08ee0184611817502de05e46328c4f17ce04ac06380e9011204448ae874d0e7e13ac838480f8b76190c34f86c68f9f1f3c0308c230292203a3e7c061184645cc61d803f19d21f3c5ba8f3b00a6059c6738c6508fa150c518480f80c2308c01f880f26e22dd2407c5a30a6616ec32184330dde1b1a3e7c061184616ec32187cf18ca1f9e0ba85728f9f33a42a1879b94461e0e51e84ef14091d9e0308c23007e2dd23b2c04d20151d6666182ef0f3632523a0c62d21511c8e0758f0e8b4733ac2d18c4f09a6172c32984df00c2308c2b185bb0ad2190c3a08fed21261b3c0e1817518fa319429f87228e83172c32984df08651c8e5d68acb034a2a4a2d1c0611846172c32984df0b76190c0b785738d9e10ca1f6c53f21a50b86026899083c3339c0e5c5650ace4d5a05cc217043e087463e903f195901f62b48567007a4192030c0b9198604cc07f86550c86078462780e500c20acc1718101063a1cc4656872700fa4b1c602407d817203fc32a864300c20b8c18e8cad05c2330c2b1856901a60e746328cef0ab2064c1b6807d037d018605c8cc300c231943b3806118ca02e466183ed039630121f6c39304ba33720e5c06118ca078462780e50172330c09981cb02021cc439380a78186453a030c0b9198603740538061192a09e4188813f0452064a053c57318fa078462780e50172330c09981cb02021cdc3918cad07da2f9c10d80a687db32b405c8cc302ee0fb22b9c1e1189e039405c8cc30266072c08087370e4603fc2b18569063a070c6568217014e2f9c12083ed872e333a053c0890192029a0e5c1e1189e02e466181cb026603fc01b864b0ca6195432885630aca15a42b3864305760ae463e8ccf00820c740e088f903863bb41208cad010233b410b8c9517ce0324024912f0e421c5484e857319ce44547d141e18172330c0f08c6507da0ae40b58cce87db02e407f86550ad2159c32183ed17ce1d0463e82e30b46333c857821f10f221dc4198a6d14d613bc534474183c231941f680b901fe17342b185bb0ad20c743a081c302d6093a3a0c0b90caa03fc32182e10b4707842d143ed83c205a463241e18172330c1c9839d19ba32b412c80611929072e0f98cec8393151c26f40b999de072465681e118ca032c09880b9006e33b40f881cb187615cc79a87bf0d3e33a42368543097d0f9620e83d28397072c399908d08da1d920f0c1c9195a07840e587d30b96194c2dd864302d605a46678be70d9e087406480a7010e30148f584df086608a62ac8cee839307840e587330ac615a40e48be7007a0254820817118fa333c15e816918ca04c408080e101c63c3c0278c3a8393072c3e987410392301404383e5014d07263a083ed19da07840e58733009a08a404d8c7d03da1d646328131020203840718f0f187601c42b9811f04b60ba40e48c948eb3192c321814b1eaa15542ac86a08e830fb406f81e103961ccc325865300b6031c060810118ca301407080e3029647ac04d8c3b1eaa02f40908555085212921f6c1e10566310463e82bd199e0fb406385a382d631921f6c1cb0fa60f94053800b07da1a7c67743ed8566310463e8ced03da02e46748281026a11b438b43e5842e0f920f0c1cb0fa6313c0f08be70b460fb465645a381921d0489743ed87da31940a58c4f03961ccc7aa8555209a33a21f6cc4f03c22f9c0e587d32262085c3a08cad07cb07fc06f82910c5a33ba0f0cc4f01ca02e40e587330f06319409881010566310463e83e503c21d621f2c5650ace))) (q (q (ReplayFast.packedGroup 6 0x59c5eb80e902261cfc3a187470ec61e7c3e183d70b0a2f74028827903ee3e7c188919d062e2fac47284bd0ada0ef427a83be815701545ec8061074e0f3c5ea80bf0c96194c32a864305c22f5c0748119083a02ac5f684af09ce01848a084d317d611ac5bb40ab809a00fc32586530a9e111c5ba8405095614c202ac05f00c2031c06180ab00aa2f4412d8bef17ba02445f483a70b0a03445ea81b917ae03a40d581ad07ae42b488841ad81222fa423b848108fa2fb45f58547080a2a6a0d5c055018e03445ea805f01862f44055825b17ba2fbc0488be90b0a06ac03083a7009a02fc32a85650c862f4c0d6847d17d610147b2831d17c20b8c1888bdb05760bbc55441b980c202445f483a705c247ac5e98bed090206b68cd87ea81a3031c02a80ab17de030c5e8825b17ba02445f48585035601348a580d0835701842b18565008206ac4ba40d180aa031c05580c317a2096c5ee8bef01222fa42c285cd0caa15945eb80d117c60d1c4fa832f04ba2f920d5c56d17b5034602a80c70156030c5e8825b17ba2fbc0488be90b0a01849c88bdb0ada158c2b28a5280ab15a405585632082030c030864b0c8601546068bfb0ada03440d581ad0372168c35341b99812301c32586530ac606e45fa41ad818601540d580d1180e01840558c0d0ad2158c8208bfb0ada017c02e864b0c862ff42c284ad0b3e1a843f4862d0eb62a9410b81a88357030c02a80d1180e01840558c0d0ad2158c8208bfb0ada00f405f8565080a06ac5fa818b17fa16144bb8f65062230041778afe835710140d58061018601540688c07074e02ac60685690ac641045fd856d007a017c05f864b0aca013c0a1808303ee2ff42c28b73035a34bc22490f90df21eac60580650a2a0f5a0d6c05f00ba1f2c2cf41ab8186015406880ab0ad2158c8208bfb007a170c2e58435035a43e401e80550ad202ac2b1904101862fec06881ad009e10746038061181a15b402f80bf0caa190c60481d103562ff40fb85a30106300409e90ab17e506ae03083a70ada0f543d3875b0ec606ac1df82b308de3bcc5f941d1807a01542b480ab0ac641040618bfb01a206b403e841d180e0184606856d0b9a19542b28439095a168c3ec8bfd18060d1c1ea85850f4e27d43ad81ab06a606a20d6c41d0186301c0308c0d0ada192c329856317ea06b42028c09037312ac23e8a32835b030c5fa8061074e02ac606856d00be02fc2b18565035a3024885847d07a62ea44a787a70b0a1d8c5fe83bf04f207dc23783110106051c5f941ad81862fd4030856d0156017405f85630aca062c5fe83d50b0a1eac4bb87691eca378c600418b80a209e47b283108233016c02f818a81a3018405580c300aa30342b4856320822fec2b680bf03960ff404784271816014c03085630a4e034403e93a117ee3024269846b1705034601e864b0ca6158c5fa84a91eca0c44600827917fa0bbc4ee405580aa0246214808e80ab16ec055805502e2190c3678061009a22ec32985cb23d6137c03e8151007a024c78780e104b615a42b190410186016c3258565095e024420e80d10232304c6148c17183230942b6858509022ea208cc05b00be01842b1847102061cc439b87a50f4204645c18b9309e60f0208cc061076e06e41ea8c7281a3310c642897f1856335467b8481057a40f2048c0ab0126034202ac09301560154068408f8aca159c8cc4055835a013401e80931e1e0384055825b0ad2158c820805500b6017c02e80610076192c2e1855d083a10ac21482f1023233dc6218c9d18aa32145e783a70e4609740ca8c2b0dda338c03286d30daa341431681d102021cc439b87a50e921c143ae83d30122023c76281ab08fe14442db856f02aa0cc438c41d1985615a42b19041190a0af46a587d919a904662b480ab0ac6410420e84290232096c0308c49188e31441ea81950f561da485841198ad202ac2b19041035a1074215842905e21954321864b0ca6139c12d805d00c20edc2e185cd0aca1d1412e86ed0692019408c8c730ada06e41ea8c7b0b0a1eac4fa876906fe074208cc4290856013401e80931e1e192c3298563147e144451984a502323d9c14190568e8b01842b185651862260c2b684d317690bc6055825b00c2158c2b28c9b190633d4681856d0b0a294a0c5c18b022507361d383d2835b02ac049804d007a3c3c3298655021e03f412e81ad01c202ac12d804d00b602fc888811108ee072c0e682f105de337c660916903fe051c7b38ce0839b03846498c9705da45a46468c9903fe46ba0d6c0ab04ba05e4026825b0ad2158c820805d0e8a1da40d681cd19260e3c64741cd8ad2158c820803d00ba02fc17882ef18f633040ca81ff028e07340418ce307fa161466f41ad8ed206b41c78c7b2362324a0d6cc8f236231e20c5c7430f3e0f4a055c0cb035a2324055804d007a024c78780e100b601840c58471183622ec6258987083a10ac2148cb3195e14fc2698481208e044a4c3c8c920de06b20c5c0cb035a2324055810f0c96194c0c58a2320de3ab421584291442415c4ff8cb3195e12bc2798fed09022df2055c64b0ca619543218c3500fa441462584e7196602ac4c2c4d3144102ae026803d01263c3c055847100c124860ef81f103e607b44908ca292ff315460691eb1a0525ce0728eea928f0fcc79a49218b9a) (ReplayFast.packedGroup 6 0x4aba00dc07100e619a41b8832b0d49005e00c801707ca3e4c0b2807100de006c29d81932515006e1f28f930fda19fc35c8019003a11bc4ac88d711e23cbc231894b0036114c4b3865f0b4d11be1f284f108dd006e00c801b0cd2187c3388f7a88df3e4c3f6867f0d72006400d801d10ba21bc79786690c3e19c42318f7a87cb1bdc42e83d78dde0f5627b886e87830b2436443bf841e1fca1dec66b1fe50da6038806f00e601d4439436186ca3e1a198c68920a90cbe47a81e112010c7646e81e111c504561b48114862301bc00b82f18a5602f215dc3611f0d0976813835325bd03f607e80830a023a348bd825d10e60bc4426852702422144285885d108a0c4443083b921322184428801d00860f9c432843b057621a2188c1e109f621ba178c849109a145442884590a1a217428082f110de137c2df82e485e313ec42242e58dfa4c92170c6910cda0a7c79942bb8b2a39fc2408da8851f0ee4751425d81fa020c42b884d09de21120f0c66f2629073e3c890cc83730dcc08a418b8dfa4de208ac2050bee44ca07ec5011d1a03f4439410580a201342e985c704e903f607e810510a61454425410580a6013c2808691095e1164425851310b503f6029804d009e140475c840f01fa216c28391e910bd03f6429851110b502ae06983fd08521122047c05500c2194c32a85630ad2190c055808f185e05cc0b48177182603f461b847103c22fd40628c35188641046188ec70ada44b2048cab709e22ad2047c055015604540b9810502da31140488bf9011a062c02a805b0396023c213847720f631aa0c5c0ab022a05cc02a817918de05b4622810501222fe404686530b9613942dd86430d9e016c63387e718d6153421940918ad2158c8208061076e05cc533865502da17340bc834718be16ec32186cf0aca096c0f080910b4204244fa8ad706aa2f12082c0ab022a05b402a81730caa17340bc83470ca6172c27285bb0c861b3c030864b0ac6159462d80c517f20784048810918ce062c2358c690372447c77683130ec204145758b02837316ec32186cf0b9a092c62b88ab1512154c637418b98be17342dd818b0496315c4558a6b151e0d5453b418b8c9619542b18565223e3bb418987610b422bca08ac0ab00aa016c02f8061022a05a40b88c1501c611c408187310f4a062c62d80c517f202448f58c6718d641bc1d3848107c9062e02a8c5f182a02ac03083b70caa158c2b486432082315c17281b8822b0454055805500c20edc32986550ac615a407e81e1039e2fe40628c5b080a410453380bf015600f40c58055182a01842b18471127244ec7b28760839f0a3c0554115815604540e7825d051f4e5c13cc6530b9613943b3425d80aa016c0308c69182a11bc07181030e6206b40e5873d22d2319a0e7c5690ac6410403083b70c86015432a816902e231a460a8c5718be0b9423781b9857a299c55f411580aa045462d8c69182a03140718bf90122319c23e81ce822b02ac2e586530caa05a49cb84e501fa078408a825d181211f40dc425d88ee031465881cb08fa32ba08ac05f04ba06e406281ad022906e60dc8c0684bb194c02f864b079e12ac08a80c517e6038c0e78c0883c300f42b485670ec9073e02f806108de41f208ac061076e32c460d931301c62e1c5be84ed16ed02ae05580c9051e06b40e58115195e30d4658847d04b904560f080ab0182015405f82bb022a0ba413c8ec3185e2fe444f8c58822b0aec0f080ab0182015405f811504b63b0c5fc411585760a3c0d681cb03c2015402d805f00ba02fc03082e11d8631a462c85a118ce0e9c23e83d7022a1eac00881ce85c30aec0f08055017e3b0c61742bb851e12b20d6c64b0ca606b4255428f817e0784308840503c202ac06480c100aa02fc5fc8c5b051e10ac226862d18dd0a3e048805504b616846368c67009a30bc20280bf00c20edc32586530ac6159463584af09022ea44a891131eca07ec18e81491ecd078605580c901820154030856503c20a3c2aa81cb0a8e30bc5fc8c5b18ce31ac12d8481083216845a3428f8c96194c2aa854717f2024425741e18c96194c0f084ab0952148404741e181560324060805500c2072c0f082bb051e30ba0f0c0610aca31a46048cb10a9e096c0f0904f08322d1a15dc53b0192030402a805b00be01842b1856505762fe462d8c6704b60e9c23e85a107ae2d1c5d487a507721ee425c42bb80c20a3e2a781e10355097603081ab883211ac59a40ab80aa2f640558be9035615540dc41d188d627fa0dcc1cb035b0ff488541ab80aa2f642e586530356059c40741ab81562fa40e58061076e02ac5f481ab17da440c1478bd317aa11dc071805b20ed06ae0558be917aa01545ec805f017e192c32985010356184425441ab97a6038c03083b70c96195432885650c863e941ff828f17d6034623d907c81572f54030864b0ca60f3c1d380ab17a6038c0688501090212bc0d581ad03722f4420f81188373120403083a7017e3d8420e8118835b12042808061074e192c32986550c86139c08c8a310a0a28ba0d5c48117a6018402a8bd9076e1554147907881a32fb402a8bd9017e153c0c9864b0c86052c0a686a681572f5402a8bd90156120423e8bed17d6152c02a8bd9028a02fc0c940ab80aa2f6401f8061074e2f5402d805f01562f440628bdf17de)) (q (ReplayFast.packedGroup 6 0x64331865f063a007401e832f06c20a842d08e5d062e0da201ec0fd003a005c7b1831d0cda01c403a92e70bfe181c30185a10d1e24a44bd89750df61a04794843b099e1a8200ec34b069e3e1c1974019822a03f47b1801707aa0a4c1508465117a00641a788cb003a43cc234401d909a078407e82a111ea23ac1dc85e50abe005c7b188cb0cf2010401f834b05ba0c5c1498071007a010c4138825104632843c08311244a405c17a88f1043e08640878d1f251e3d540c24019822a0f541f0811507aa0a4c07e82a108ca00647b1806f008601cc1e08291094a09ec1de846f063a0074713856d1c5911be23280fd002e00fc0208369062e11ba252c0fd07823d8c00b846925ce23821f0c29301fa0a842328f63109a005c2ff86070c0611a49aa83e111aa23844688f2911bd11a615083c111fd0f8600b86790c0e17fc14980fd054211944268f7526aa43747a7845510521c2c280846907820f844aa4469802e180c2ff80fd13121bec3e243e18cae3d8c1e0892b07c225921e0c64f0cda1bec2f783c11d2d119600c80fd1ec6213400b88e3120222041a792e726aa17fc303860312ae26544968f2913150f5608a801901fa19b4426801725860d2c00e867906fa3e241b88901040616b497382991d7a180c9aa84551316255c807896686d30df413d8e9b21e5007607e8f6306e2238a00cc01901fa3d8c41f4019a506007400c4311909a005c35882930542200c22988ee803b03f44268fe709f623aa00cc31106ba17a407e8f630cda005c00c801d11ae19e41be928323fa4acc78e88f112ca181c4b086bd054224942b286810cb23ca4231431189e2213208ac84d022a1b4a15ac67906a24afa08ac01701fa3d8c43d8679109a1ac403780750d7e07841b0889310fe157c331829907aa226487988251046200c9128453111e222c293844881fb0c4408a83690bc22134331801700e201bc039807509f622c41ad86c110223a6415a891921e6233c07e909909cd0ad67b98884822b21bc33481150d020da41ea807100de01cc03a9099065639c435386fd099e3594226411586d2045444a81b9131504561b4811510ee06e4460411586d2045415a834d10fe06e448042b5822a005c33a836907aa21341888663056a265448085d90b2a0dec14b90dd0b661f442328570856b005c301836906222134038806f007a01040398075056a03f479f882719421f6c23485d90b2a29ec310827709522212234c1b911310ad600b86030cea0da442683110cc6157c038803d008201cc19582b50b2a226447082050bee157412642b5909a005c358803f0082010c2348d631b0235bc2328319056a200c465837b0b6511a6426804308d20c640dc887a88d311c4726411586d20f54188884d00e200fc0218073065a11a419586d5022a12942db887a8dab00fc021899511c616de2ca8319248e3932234c01706222134038806f00e601d407e8f3f104e328495589950b2a29ec48d43d59ee64cbc44d43698622213400b807100de01cc03a8369034a0f5423480fd19f64cbc2db898b1e7e209c65085e3123516de67d807300e201bc03a80fd109a005c75284fb10223a64273cf3f122911a6188836906b20f540d2884d0cc6157c0388073065611a4467884d0082010c1dc84fb1c1a1bec4714469909a005c358803f0082010c23443d586d20d6418881a5077a2134331855f002e1ac4038806f007e0104021807300ea0f5407e832b11c211a633c83190efe35842348e0087ab06941ac884d0cc6005c1ea88e106fa41743858e990ef10f56426835907aa41244ca80172132262479f935f255623fa1eac1a506b22134331801700e201bc0398075102e20443bd8e9920ba139a1dec217109a01bc01f8041008601cc30e827b052237ec2388d5e86d3085c188806f00e60da446083bd052222fc13d88b1109a01bc0218075077238e437e844e877b0da499788c086d3213427d88b08623010402183110b6e22e2188c369077a224c18883d5037225f21eac01700e201bc03980752136204474c90f307a90ef642681e1077a1b4e44284fb11350da602080430b6e005c36987f71d4e4d741b4897d0cd223d436a896b0dfa3eb236ac36912fa005c36987f71d4e4d7447a86d5077e257a36ac4eb12251b4e347891306d21a3c4be86d50bd64cb436946d58bae17bc369c01712f617fc780468f8082010c2db43698082010c1b486d30cd61a3c2c046d386d23a944088e99002e01c4037807300ea25ec90683d587aa2372347c6bf042e010402185f90b6f19ac2bf43699d4a204474c801700e201bc021807300ea3ea42db88dd01fa33ec1b446118bfe3c421dec04100860ef22dbc35d002e0df42f48ea50cc2205c78e878112ea4dac0e388368b43010c4be8fa91329167e02388088adf3c24879455d84ee2caa273c8e101fa426479f8988895f17fc2ed86d686230c4444944a9840a17dc12644a591fe045444c446f86e20b721f2c0471f610f5e81a82a71e46076c347880487ab03f484c83699e7e25d2188cf7312f5006e2eb85e10bb64a9c4bd401786d2213400b801b06223e4c42043118cfe1bd4188901910810c4630c83110dca21040378073041e3a7c919401b802e006c1eb861921aa217200dc07100de186400b90d5032619fc03a87ed1e5a3dfc267801b07aa25bc46c894d0cbe) (ReplayFast.packedGroup 6 0x886110883109f620ba162c91f08d2245a110c88510de05842ba84fb115e220c32f8161006a00e401d80370bd2412440c88170ee21ecc3bd8221044e0b1416385b10c7618dc18b839108ea4acc2588785239e138428f891e8aeb00e444388b30cc23a9440b877b206a4174469447f86960d741a8835b08fe13ec497883110ca23b223fc90b0aea11fc415886510f915d64168865115111fe90888e888d319fc812441b90c6106c436403f86f600fc113441b883615d401c803b006e0b942df85f70bde17cc23488831122198c27785e30b2a22343eb87df261e2da474c87a90f6a22844448f3f08fe161a2bac41b0dfa3ad4443441b8fc24cbc2bb8907266224ec01a803904f608843b7876b0ee61f443d7857508363a642fe892701fa26048798b3911b64aac4794577a65e15dc2f2891704f61dd43f0c34b00851dd637e8035007200ec110876f0fa222e47e489108bcb13bc021803500720d2c2f287f30bc61f843ba822104f6258c41a846711f91fce37e93250b823f244ae87f311e517961a585eb0dfa00d401c8203044e1dbc3b587730fa2112c3d785e31eea3f2437e895d12f2236c20d9021114915de2bb85e5265e24ea2f2c6fd11763f2449a4577898612c401c803b006e22f433185e50aee1f7c3d787b508ea11442298455121225249978ead12a6106c49148bda6624aa499786fd007625e413d8e39006a00e401d8e0d23ee34a245dc5750faa437a2bac5d90ae922e633190c4883700d401d84070bba106a45bcee7247522c6341926888ff11e423f8474915700e401b835525b9229645b8927052e499493a4575807200ec2ca8574907717dc38245e18bc220ec6388039007619742bb4017802e239a44fc0171ecd226e00b914a9133005c6624897802e2dd244ac01726b1224e00b9298911f005c8d64799802e1e62445c017267d221600b927a88cf005c2334881802e499a43fc017242d21ee00b927090ef005c952486f802e49fa434c01725350f7e00b83de82c7005c0b14867802e4862432c0171fe1218600b898c83b3005c0ec42a5802e0a9242ec0171ec920ce00b883290af005c7444853802e4042428c0171f41085600b8214909b005c7cd46ab802e1aaa424c01717391ab600b86ac8c93005c3244807802e201a406c0171019202e00b880a8b53005c2d4475b802e3b4a019c0170065020e00b80828047059c01141bf9d8209ba011c0dd0cda008c37a91d50cfe1a8c350854b1d85008e0b5902b07123e143cf832902d23b0c8fd801703fa26343ad80231f5206fa422ca41141213bc51348419a4a086c70448018abe199414a880087d7117c22c83ea907f3be49a94815802e10147a84015806e0052359c6b31fb90fb606383ec901f0a8454b4809869e4c423f4c03926a11f2e29d8b508f5700b46ba47878bc21e1a3d3c3531f211e8636888668e8b04a43a241cd87de07320dcc3ff03710f5e1c083d6866314a4198431f8cda0c7a3cfc66d1ff91dfe3368fe88d1719b434542df8cda0b7a320c6410c86191431f82d88efb0a5c98147658bbe436a3b1c36d249919ce339857c8ec30df490e475d8e02476a2e7c5cb0b9d1d6e22090908e8b038c080474186063f12391d25106a20d744d045ab8e123a9c14b90bf0b560cca38cc6771d6d0c3e18a830f01ee488237cc6f902f91c5e3348f068e0b19a436745d18e0a13b42e84705926213dc4b446f980ce007c1b980b28dab4cbc43546d390be211c27a884e8d8313e4423468f8be6424a310c0170c1e3b04340893d212a3b6c336933685c719b417140cf819e3b0a2dbc14122b2421c08f812509421eb2282c41d10ce4adc2828a468b4312048c74571806a24122aec0c31149139e396879f23d912a62018697078a0eb416c44a5829a152c26786972356121c16c446f806a1c1c3d283d3074a0f12234c9930bee225a232c64d0d410f9e28a8a2e87c31a5434d908e87ab10143a043c1818e464a12ecc9104ca3ae2111c09b082107d65ca829703ea0d4c1018b95034a179410b825d07821df43b88223241209dc5cc85ef0c1e250a1e0c297172a199415982c120ba0c5c57a86690d0a426435186fb26e909765ca85e5042e2e6c1968945273a0d4c1018297034a19942f28819102e204465087710ef6112c751822326923bbc162833907ee07bc099871683eb19941a9820304ba3ddc1c881f4877b0ef46f583911ba10ef61ce90ee87770fd41dd436982823f2c9934361807240ea197c12f02250c7633485950d421a044fa42f5802e0bd2188c0171ea50bd67b286a285bb1854921909524790aee2f69088855b04d423d84bd17421faa0f0c017009e2ec20dcc493055a00bc1f341158b72172412840fd8cfe1bdc7894075a19a0694225881480e738bc690821f1bfd01c6332901a80df0c0432c82c91db9010e33486fd0d9501065d3818c807f3d243b5403d86d600762f786690df61b2200dc6770a161b5a00cc60923dd005e00b804301fa3d8c00c8f731fea007400d88e3132a25f487985ff0bb2209c3ed836d24aa09dc311401b81fa006415d8f731ec619b442680170cbe006c01e88ff240e238201ec01901fa005c7b182bb117a010c7fa884d007a204474c90f3119623741a8836d007e010492a82dd04ee0c5c7be403d8cbe4d4c27d835111d500760dc8019822a03f47b1884d002e))))) (q (q (q (ReplayFast.packedGroup 6 0x283c2838a04929b0be4135494b86e6415a470c61f0d6e248a2e8c5d111c1235e3418e96877b16e42e0826e85db38dc6cd82ed1c450c2e1de88d683c7078c185433d8d7a0cf23bcc08d0ef125267f78702928f0dc4381409da4ea0274271494596b62d242888b44850b16e42e0826c85070a141418082928705842994941a026188a49dc5d90bbe26b248dcd15083237c246dc40511b501ce039912e8823415c20880b28b1b47942c648db81a61122062c0c511b5244648d89111e71167e2cf8c2e9273053c26748cb919626b249ac4d9244d24c65118a4f09f62812497d1cb086501be03786a2925b1864374446380f20caa1d6c3ad08c50d5e4e6899f06ae26e2062c0cb018924ae3518ee705b124a64d489ab124f13a44d248e1921e25c4279895a91ab235447049258c32482a168c149233e0f347f0802f0ee60b4408649238cd20dc445b491b8a8e246a48fcd6d08e238e248dc61d1d76245a48ccf3702a523be4778a0d09da280a488c5530c3a1014488844e922f101422749118dee3aea04fc66d1222027c137820d10cd027e137809f0b9a423a48ac0950165244e27b89d692233b040ee82e292130e446e048f581d64bc2466c351155922f644b84329063011c466459ba42a23d211ec143117908b611e822c86170c2c4188df503da38822ccc5990b36294a483c617217909462dd85cd04a12416117823f0ba924062df900491bb16e496b413391ba04ca47fc3ff07d108c61188ffa8eef45ec8bb81648b1b186413743078b1a0c1c246877691fb26841aa89b2847705f411d817e90370be440d8658919b012c46641338266353c0968d56861720c418548f58056494a183d25d1d96067418382b091e7299c95089ac91e301841248bdf194a32d42b68c7491df13ac27c8a4491db159c93948eb84f626aa474c04711d1237609888dc906307c40f481ef03c6380a3d1c03b0e2a1c8420c9175001e1e8a185c1e311d5070e41881c30ad219620f1c1df0616078a475c1eb03e637f22b8c0c7083215c23e5c7cb02c923a602580491b2d239e02881f7010523968178dae813f027c0b248e3806e448a099c133026204a46c648e19b9238bc1cc8e2291b7236c69880c11a191fbe34287ee91bf04ac2f048dd826e04ac6a848db818e030c68548d9831e064404148d79c4637241c98e3691ab09dc7ce839b072e3742461c1311185234e074911a91a3050446848c980a22322468c3030245233e10d89ac919b011469648cb8b2a26ba062c0c501923422464c2a50066065c76448c3826a04a46c948c1825604e46aa48bf8096251a45ec0f3024504868d08120813f027c13748bb8bea334245cc047006e1c1c2cbc73d0b2e133a459c03b0f4508de11b924e83c722cc45c81f103c6385a45cc8b31c1e079c71048b383ca07cc0f78e12915f0bfc97241d188320742455cfc9255122a637485b90d8d210637786690cfe1a8a2cfc4710b3d01ce0398d1910811c3e101834f1eea1c3c3b248a58802113a450c357040617a494e833291171bd444545938d02164a44fc205112b158c2fa85d4859f19b4167489189d646ca446c04d113d06660cc81bc911307cc01b81332139221e01b9124910b0364441c401088d21f609c88c290db038c888486388fa038c83e4845829a133a38cc297069a198438c45e3834a3de47b885e28f9700a43e541dd833a077241ac6790cea19dc57b47dd8a061f7452847cb804e0ac22c0c7cb24520f142c048318336070a417c29700eb0d4c03a47a18a761e8221ec43d086e020a416c5bf0b72013402984348fbb4b3c51e407180e21f74751456d843e15b44d641f5958a2a440fa8b1c8a0720b45238503147520b62858507145d0bce33c82f28b03066c2c0482b8d024c62404cd2b0a1a142c509422996ce08a23e5c02f00620ac23d0c7a10a0e2852114c2290f962eca1b2c66d05420d948e347f38cc20d5496647d18ff63b6c3e847ef8cda0c8435147e1852e0d34199444d8db2427c22687df80ee0caa3e8c29f06420b8a3dace1f104d1ebe2ff827b16721fd431143d78cce0a5c9aa42758c2a083c1c081db206a0f5c916809b04e903c603f8ffe802b0dec7818ea9206d002610391c2800f1394078810c800b07fc0fe82488007002400380050006005484247a9806a032479a47a7825e0fc423e84bc8b570d542d5477d8dde2cda3bcc0e902a51dd6028819710cd1dce2b1866b0cb119ce81a867502c2211231dc5f5211118de14f82de8c6700dc09880cb0e0d179e0a491948bcb0bb408b45e1818223ec05a45b183f60b7a2c9c6691e96164c3508311880a0c422c3c2030bfe09ec3f782248aeb025c059441b8cca069440487a70efa0e549608778844f080c1134221883615d411045778cfe1a922bac4f309e2241a23fc0d908910b1e2008448858b07f41954221883611fc110892f09f6242a110c86304420b1c2ba85e1058a161c32f8661106225042bb88950dee4c5c0db8672858b17842c385e50b6206ec2bb88ab0ef6205c85f91bd0bce0b122f2c035007217a41018fdf2406089a2d8c88709f6220a2c3c93509f624422bbc8b309f622ba2bac6750c060dec2f08f1b104616ac2ba934b259a4acc97785e7119a0a4c44188af12220c847d945759e36208c2d58ea70bc218cc32f8333116624d410181bb110d0b1e47684fb11d1) (q (ReplayFast.packedGroup 6 0x1fc40a8817f09ca001c0a390c28fe31fc443d837b1fb6203243dc9eb13e60ee44f3486d965a2acc53e8b2f034a0d6413d8db91d9a3702418c34d069e29c23f8c8310fe21b6c41fc37b13ed20c6413882319423a9c40689b913e63a8c4d0480d86f60cdc81b899e8fc701ec03f8699821a2132318c01d035706ac49845d18bb617fc31841ab886621940d5870310ee17441a888b88bd327e41a689cc835710cc43281ab13e2203434c81ab086626ac5288a4f0bd20dec3188607142e1c940a887e3144520360d589f10a021a640d58a4f13562944518837b10133cac41186f19d4e1c244504699915a06ac21986f110ce081c436869913e229441bd88091cad1a6610383890c1e0a1c34c91fa8de322b40d584330a0214dc52786f10be2103c306880d02a21e2452846f1962a13ec5864699a0de48aa343c3290d3111963228464835710cc432887b03561c8c31ac6870c6906ae0d5887b0e46174219ec625107d06ae43d84330d7614dc20e860d115a18a421c843f084e10ac378862d0d7621340c0917301da1364418926d118237646c78ddd1bae34cc6878dc7025e0fe423e833d03563752460c5431c8d22b6391887b88661aec43d860f050e08148fd9205212e21b4837877504dd21ee21986bb10f5226e10380329127150c8a18e5490f73e0429b438b90f60e341c58dbe90f737341cb8dc290ef283427a8a2a90db1aec78f486b83da469241fc6290de303642ba46878a7a14fc6ec46359bb6150c73345d19cd2150c6ef4529818623ec82844c98aba350a247c0d30d0d0bd631286290ba90a26307862e813f183421a407580c20fdc1f78cf680df01bc03a8289013e4cbc44d428b926625b41dc890e851301bc050c43300eb1b4c44b406f80de1a0c0508075098e0a2433486fb10be0bd2144c06f1261028603780a0833b09640d0406f80de01d426484c705120a2c369808280df01bc1b5819c859f1bbc7c9419d813e21b2037c075033a01bc16786b90dea182c2f78f2d0d062cdc68384c9098e0a241458257010645dc0128416859f067403786f500ea13243058f2d098e0a2414585d1010501be0ce82cf0dde01d434186191e721ba4243806e859f027c449419d833a4cbc16742f585160bd2167c19d00ea0a1c0ce848f0d060dd421986bb08b20b8416782bb10ee232a247c19d00ea13242638289051621ca12fc2890516020a0cec19d0cd2027c4568a6306963fbc1b885270c69067604f8a290696027c03a8a610992131c41f865f033a27dc96689e110d60b8412f419d813e298a03ac075033a123c30586f51e5a1e6a247c0750143027c526407580ea0dac0504075833a1ae434180a10dde19a4294887b0c16341c3788377091e0a4c4f591850bde19a451292d906e626fc03a89a490f714a404f8a288a53067405086ef24920284997809f10f50286477819d0a52475454f85c701423cb20cec19d265e23045118a2b11af13e44ff48cb93d628ac4eb8787144923060ce932f126221de27b8876917313e44f348b189f227f243bc4f514191e6627989fe8d330c9c041419d813e06741b5886c833b027c1a5819d0d32251c4a488770a4e298c526863593ee0dec50589cb136218d450c419d8d06027c43686b70cd222b422c8f330d8e3f242df92a90da62a7c272848d02b6057c1da80330f3206741c48284915b027c44dca43149a13ac505489394c213e45054877813e21dc526887b89d2290a43bcb99170a2c645468ac106f64d747a788291e363c8452d8d6516c921b65308a2909ee293241fca6109e213dc5d746358a1a181c2f58203219a3bdc7a786351f5502b605689768f9746cc83a80b480df19a435b8e9703fe01ba12fc28306e9027e30e809f080a42a212bc25704be17523d7c0d3122d1eae456886c8f431c9c05a46c3a30e34f2310c7eb09ce1d0a2f2c0e92221141628292b70f422872254c5ff107d0c3e32b830e878f0f1c2544003818e000a2c9c5ef0b25177609585e48b9f17743d7452d80a218821f3c51307cd141e1b187aa891304c4460446f898622c21eac55307a9062e341818a8703013444d433d818211ba183c36310ed058e1c0816285a31aec43d409f8c3a0b442198683013e1a7434f93250b7e16e430f86b7098e1874227807901a60c1c0378588860f121c24490bc813f187404f82d18a4e111204fc683013e0b44470876685a318742228527098e1a0c04f81751a72113c03c84330d6e248c37786c305a215a42b18fed201a23cc183850700c214fc20c88eb17bd0c1e0328fed0ac624a447b83930bfe24ec9a3839d0f69028622c8683242a477c26f889309c202842e586bb098e1a64381908f067a1e641838f971b9d078e7429326813f027c30e84450267149c219409f91ae131c30e8d390c3a11142938433013e1324864861d098e0f1c22784450a4e02fc03c85c30b9615a434c837106e606f40f1852d217a124c1e3856311e6158c2b28d3f0266232a296c4c92192131c24883c70ac623cc494813391ee04cc2b185651a7e34ec2cc8c1b117230d204fc4c9219205f430e86990d06131c4a787030d72423c227844500f2019c06985271aca2dac29686170676173c48384890cb21f2c1ba868b013d1f2e0be833b0c3a1c0c1b68e8d0f95253e26490c902fa187434c86830d6e1b0c1b584450a4e186c92b45079406) (ReplayFast.packedGroup 6 0x1942b2805500de192c32186a3099616ec2e1862f0312151c2e580d908fe10d4208804d009e2262037c4c300dd01f634f80658b9a16ec1268061076e158c494405580aa12b2022c04504b6231202ac9370ac6015488f806502de05b41288f95014206ac078839b11e1019603e818100c20edc03e8f3b00aa447c49b856305aa3bcc0d688c70396240c305806508663fb407888f305020a2c2a1892118a615c45f5428180aa0b5403280611e7624dc88f8ef3035a072c48184331fda03c430588c7011e00ec1408c75196232d40f6894e8503015416a8ef3035a072c481860b11f21efa0d5c0610ac6317c6698c7919aa11ac2a18b8a81e307fc31692308143094403085630ad901f602a89370b763cec0bc88ea80cb24dc2dd8f3b264a10ca02ac061128603c402a8c69182a24fc63683f500ca01f42d1838117b231645fc911d03ce03043d1406580c231a41fa81ad185e072c4318c6680ab06ac0788943126e01540c285bb126e250c07881ab00aa1c1430f894680ab0154030803b076e16ec0b880a11fda4cbc3778aa5126a424c38b889711820a2c14089210a6606b492585a307024474032871117ca308443a45338fba14cc3da461f8d8222f2145c54319fd06ae49b81ab0b764c940308563051622f217eccb907363362078c93702fe05f45d585bb0c3e1bec32190930c961f6432585c30ca61734328864301e2252c17e826e929f11ac77849498dea43424a3c0610ac60a2c44b85bb02e223ae38284329183158c2b28a4d1492292c4608a050bfa23ac76b49379f2a194c37e854d0b96206e26f876684f3187c13c460b8c1601823dfc08f118e1efa17ec2fd1035231e46389368f7f018401d91a51e6a31a43df8944808b012c0228c06928b11ac5b84943a26a44fa032c06500c2158c1bd887a927f01841db89988adb315c62f8bd90ada31b249bcc69025e30ba49ac06d00ce113a499c3f923e124a69c58bf113590a262c48288893b1aec24e41c191ba09244808efb0381249e06e8ece91870ff469746c7a4461b1a184c647061245ba31fc63f0c9a4bac363460b87de0fd467941bd9dfe3ebc0de8031078914d6305860d0a69122691880812689091e24488c2846708cc12385d4919f182422447d98fb21a9a461c8c3119e04bc6a7419da3ee06723efce6708fa368a304c0790fbd164e37d86090b25248e23c84811b4124760268053013d245e14f82e2922b050485c490f90921a82484ce631cc211ec6cf49078cbe197458b48fd8c26490a47dc2bb116a1aa2082c4150826041401948f79cd2369423d8e6a91c30a6498282f28fcb114c3f248038cfa0a6440146dd86f6351436e45d38ba6068221ac5c3039610d2327c64f0d45235e322864d0d4522b64568e24919f12244618d5c91973a2c1ba90351f79230651489a5144e26fc91c8a2488c703ec49a40f18db203c4231844e916b07f40de45e98bd20d441ad89b8913f227c1028d36915b39f470288cf1a4522862008fe09127100491f404f809e0504355812486af1d6c8b6435386a60d5a43bc0dd1d851b06360893f0d8213d448e486d8bde1b3241dc6850a0520c609781351aa520367e492ac8fc7102443b47d184a600ac8d4438b8716374c4848dca8f8f1a5434d814123051de69b18e2f071e38da1afc77921e241421a9c8fd06a60d7c4fc47b58a8633f23d9c47907e212f236fc0e32231015e02b846b08da35ca36dc3cd079602048b046cf9af639ba2e0c4711b1116be21c843f1dbd135645d81c08837135420d45038cda433a26ac53d0a7e379223ac0d91229115e20083fd076906be0d782de881313dc46b4007800e190c2dd86cf0866225c00341ab9a02150c63740078356001c23a86df0a0620ec00e87050db6175c2e0840922fa0ddc3ee8a4d268e17fc13d87b488131b6c45a86b708120d1c0bf864f0cae0abc16c9284881305444a187dd149a17fc13d8a3d08122e8c5648359034a38ac7668e068813115c2d78f150ed6208c3e384d50b6a10245aa8ab906b23de2281c83b003a140c36fcbb3172213bc5ad45038db61b7c1a7850302a21ecc0c080a50b0d1ece5d78b5709de2e3236fcb21161a13bc58a46db95262a2c2778a828c6319dc9af86da8a070dec19b8f4f1052140c2e78945268d140e5d286df175d11d64328007035620ec00e89f1149a29441b2ca050b9e26aa0e8c34f1355001e0d5800708ea18c438285f70b7e16e445a85330c6a1ecc3f1836502ba140c8ee87d10a8607423f1c93726511f466f9839b073238f45528e4e83a314f46f781d11a251ece07887b3030206140ac810c8f67477469c80270fc511d64328007835622d438285f7000e14cc31a85030f6611443e884748f671ecc1a7835913711ece49389a888eb0e2420dcde70a8639d2003c1ab0c62001c51d87050bee27b451b8a010b9e269a003c7050bee22d4003841b08a227ec4da87d1069e224a228d3670fe1106e0fa84b308a227ec52c89cf083626d2228c86d10623762003c50b0cee1c142fb85bf116a001c3e886db114220940a887b302fe139440680ff22e611443f88893069e27ac4f9887b0966198c23a48938712224c6e947d186ee450c3e891732181228628586770db6208c753880d066e27ac27a89e6901b269427a89a28fe30a7c190901f0d0a4b82003c50b0cee1c142fb85bf116a))) (q (q (ReplayFast.packedGroup 6 0x150c063818d0ea61b0c71c83fb1b361e9e80491730d2212643f846c387ea11ac43a43fb82723484063818d0eaa1ef43d38e3b0ea21c9c1fd83a910c611dc7e99155083a1b0a41dce3f0a86390441d8d9b08f61a2c6b6816d10c73484063804110bb0fe4721483b9c7e150c65e80f3107635b40b6900922e604f4690869108ee031c02083f11c76126c428c503021920ee0c3855b1c7e206e2a1881a8bc3178469e45978b2e1d4241ac0c3111a34f240dc46d1445202e06380c31a42441469e47f1997a40243f2c5031de51f7e1fa83f11c7238ec1d490808c8302fc21580bc85f732f409c8137025604c471f8e231b3635b480480eb22e60c1417d8641091609e22bac0c304d234f21e4c401247e32f406c84010a9215d42f683c88f8f3e642a490568eb314fc96242af88da01520acc2af02b23f0a322c6bf0ecd11760c587df09861c0435487c702961a0c66b86450eb2110421d84430d561d6c41b845c8fbf146c3b347d989f628823e3c7c70a36062c3b347c789861c042ad47bf84b223523dbc84f09e2216a3dac46d09711eb602f818c8f47185c819906326751e461d58ae48eff130c488467b9dea161a2bec30720b615f21b9c0e308e2040a1a2ca23068a1bbc33f89f10cf60dc41b989c513561dfc3c1c37712591dfe334882f1f92292233dc6ef23950d161a287828ca7121c48844858d06159a241c27b13450b7616e836b0086281424184e913fd120e16e83bf14050b764f384831402121422982dd06e21adc1b790930d1e17bc5ae8a870abe198c9378aed063e2a1c500845316ba198c2af926f0ca62bb2242c2dd06e2007459f448393ce0b7433d8a010cee3c1441387db090a120c38b836f14fd120e16e867b1402120c1b786771e0a209c3ed877f0f131bf4338477f8e2e2a0a241ca010cee19ec78288250f6e209c3ed82dd0a16120c1e7871706de424c34785b9135a47bc2ca8a84890b280433b867b1e0a208c41287b7104e1f6c4f382dd06e21ac4308836f14fe114c0218a830a161214087868f0fe226b4539855f0cc64d0216ec2dd140219ec9978abb0cd219dc78288270fb61c5c7f78a688e2f17fc95e42dd8cf62804334834d07ae3fbc9978a7f05ba2cfc9078b3a85bb29fc16e935d0f222cf233dc37d06f6279c95589d28c0b0dac02145618ac219ec3f286048e0b054436e46c986f62d4a360ca9512222a62105c20b11351a2e09780e30fd611b483f4659a2e605ea288c5111381195633f86ea8ca71a1433685870fe11736342866d0b0e4302287cfe10ee50f9e28785cd0a1e0f9c2888a128ca30d6c466464d818e21f2325c5491f323d7a321c1312349117622e83fd23323a4c958462f8cc226fa299c68310a214ca30fc37b069a0f5a0d8c2bb11f63e0c35481b10d0a1b640de460b9212248c3ef45d5841e0f522e6c3e71429144e0698f60893b144c50d4017802e1272119c0170465172e00b89148b87005c3e345bb802e20ea2dbc01721c1168e00b890485eb005c17a4503802e140a2cfc01721ed0cf600b833c84af005c12b41e3802e078a2c3c017230508b600b822c8b03005c4954231802e08c2090c017024115d600b85748ae3005c45b4369802e0da22b6c0170b6d0f8600b83e08457005c1154569802e421a252c01709490b8600b82e08acf005c7994565802e4c9a2b1c0171e4d155e00b92628a93005c9024533802e1dfa04bc017012d109600b8424895b005c847442f802e10ba24bc01723450c0600b830085b3005c16c4435802e46aa208c01723750f5600b90f4876f005c88343ab802e1eb21c0c0170d150c6e00b8e84861f005c4054307802e3b9a17ec017092d0a2e00b8ed48503005c2ea4279802e196212eca390a222912128ca4104ea276a0f0c8c9242507661bd89ee839742644fa41ad8b8e10540ec858e83571e145bf41898cbe4aea0bbc6771469058e3c28a2c81e320d478140658c9a019206dc3510f1102b61a7858681431934187409981320eaa047c6470b0101f63368306808304e402040758c2e0972032c46102c501863f1893080ab0fc4431404f81be101442e4045a0de3d7200bc5cb009e019c0368045002e1554227844710f22472027c04f112e0c6a027c04500de005c0a6864b0c86013c35185571d76064a027c045002e192c2dd86430d3e06249928177112e01f406d81ff121e10ca022c0170c96190c3538f9502961564864401780aa013c1ea864b0c861a8c02780550c96190c34f814f03fe011488f840501be005c188888f00c20edc2b18565271602b2022c045009e19542b1856900ca3b24820818480cb013c02a814f1f7a4184022869f1f6a16ec32186c900c20edc2b18cd9185a321c9c58ab1057a2b62027c055009e011434f914c809f011417e8c6e808b011402a804f00ea01bc0328ebb214a023a03ac05500ea01140b78278808b0154037804f008a3aec852936f117a023e7f6932f05210116022805500eb172c32986fd0a92206a022c05500de02842b2856700aa01bc99e804f008a4e44030864b0c8614ec26684cb00ea1a8c06f801703fe0784774808f01e2167c60a40f1811e018401d91a5026204ac609404f81e20154027806f26de06ac37d88bc83570154037804f1d763c5c078c05500de013c050d36f0b764c9445e406582de2eaa027c0550aa6192c32186a30312) (ReplayFast.packedGroup 6 0xf26007806086bf003c82b8eb500c10d5e0aa8e3f001e32f41ab40a782aa38fc0078cbd014e0d5e06380c31a4234f420282b8814f055471f80a70292055471f800f080a133c037828c861b05248b9900901d63bcc771848b0a050ae63e38d38814f35b40728eeb21061cc439381551c7e003c29f84051c82475c0538d3c82ab0554157c00f051b472c030426381d646e20aac155051a098c0618d3d01261902131c2af051a098c6d781791ada150c4b942af851a05e42368d6c851b098c14642ad8e5e4142146c155030e0fec0be4263801e05bc40d8d6c82ab39042a082fb02aa11dc23c8e3b051a06343a9873308f6366c8b98d6d096220ec6d7826321050a3606187d11a7905562588e410a82003c0aa8a3084c7465c99141758e8e1cf43e187510f5a12f20aace41001e20ec0ab91911b5d04ee0a0918a824b012c01d83ef2349046600788851a9218341e4410782720fe42a091a481e704fc04dc00f2191004e12488dd1202227a007c00f1b36004c0798e3f026a35b4075813b1c4604e46e4809b024e043482d817302ea19c41668249237238bc1a1872281e7004c0078d9b197a15546e481370262388c6b680eb01e6004c2aa8dc9026e388c0078d9b026235b407588af1de60b543bc409b820e026c6e4410785f6004a079c495017b122c16c409b8026059c6b681350231004e0078d9b020e38fc0098daf22d639040928dc90a76023469e92c50eae030c0798143205e42d423b8e3b083e139c1f98e42811b03cc7cc809b085a455c5b4816525561d9a009c1071c7e003c6cd81430a7604946e485471c8202342948d3d111a077c06984d302a232f405e809d0852215442c8e3b1c860fcc8d280131d6a1d9a046c1071c7e151c72084d302a204946e4800f1b3614ec65e841d017a34f404692c5083e1d4471d8749216a03840a940bd8286034c83780bd004e48dc5728ee302fa122c3f24125820e04662aa8e3e820f003c6cd81071ada45cc0078d9b020e35b408c84b10c9a11dc092853b04c612e41fa815484c7003c6cd81670c9a36bc72084d30a761eec3ce84fd02e6348420c8155882238e2092c54f0233041c6b684b1001e366c29d8dc90ab6202c3ef811908ee193443e4119801e366c08391731ad9041e258800f1b3614ec2368107028204946e4855b10161f7c775916501ca0462092c10708da003c6cd853b0a9e390472183f9024a11dc8ad87b51b5e1f043dd80f30ed21ccc7e2874105d238540f390a10205049672183f901ba003c6cd853b017236bc8ad84791c760ff40a090ed024a00bc1828356820f11b47118155209a36bc1318107057205ac717426388da12c40078d9b0a7637242ad880b0fbe06349ad875482ab388c236853b0e761f0c8f38e42823311dc4724013818e030c69090571a79003e009800e810b02040ef83e3074a22ca009c53b0a9e15547208e3f025e11ec0428e3908d60fd44698daf2232004c186841902d23482042c54f1c82155471f847b010a1a2c6b64085810a0ea42aa8e3f0a9e390429d811902ce46a46d7864d10ba234a08cc54f1c82155471f847b025e34f40b38daf09a64c22042c54f1c82155471f853b1c760fc41568d6d02ce153c72085551c7e043c253847b1b5e134c44984e3145d003e6e4800f0a8e021471f8e3909421fc42f08e3b055e35b2042c00f1b9204ac29d85471c7e11ac0428d3d018606343aa87bd16e1021600785471c7e37248f5842b1b5e1b0c8378d20801f372409580470a7639042ad800f010a34f408c8e39007605546b6814902da223469081df018e46941fb8e4282ab026c09583730e621cf43f5848104a638ea08cc0851a7a098c29d811902aa1eac6b6426388ee120471d83a923510556449809b025632f40c683ed1a4205c48ee87792552098c2ba88948233021469e812b029205b44468d2103be00d406383ed0eae465c71d88bf1c85021609580c30eb21d443a987270fa604646908087230e45d420f80851c71046609587590ea21cf4061816d1ada48043f5891f090202168cb8e3a801f36bc0748dc90a8e3904269800f1a420fb40448918801f37246d785471c82134c0aa80d9080a04ac29d800f08760464059802b010a46043f38e3a823314ec6e48daf080a151c720800f09a605542f8843b0a8e39046d78dc90a763d2c47f906f1c7634f406185a0801f134c23f841d001e16841af8e3b085234f2007c0e90256030c69e80ab1c7612043f3800f0231055606c85471c8204ac29d8477098a463c2f290590e9a20d439f87471a7a02143a5879302aa145c28c841d06f638dc13480b3051a236a326ce3f08d638e4208864d232e129a36fc4d301124d92326c4a11c7d104665e80eb027a3bcc336864d20120a7c208464d827a03ac2008ee321ad148623686de8943148428d847710ba153c6e4864d1a4241bc2508d3d1ada030c8b2464d8a9e372409c853b018e1b0c326818d1b5e1d4c8f587d31a7a46cc40687ce894314ec65e816d20de36bc69e80c3231e12846cd45e18802150c2f08d2102da36bc3f88e3b07e211f44518a0109f613bc7f0923f255a13947e48b9e8bc3150c09c86c31b5e47ac2f046c38272150c063818d0ea61b0c71c87330ea21cf48268d6d0f4e366c074918f22d211dc71d87f1884e3f4a250d00901d604f48b98499094221421fdcd210272)) (q (ReplayFast.packedGroup 6 0x415c0d485f5255a41bc2158e6b1cbe02ac6ef817302d235dc6d987250d3102ae0d4906f032a003c04982451c1207a482b85f1019a10ac73580ab1cca003c1ce8e49024a043c3d785411cd1049600780cb0a7610dc0928127025604c43ad8da51aee098c14241a9a0ae081466d8496832b415c10b8093019a336c11b822f047e3824212828704b639b416380ab1c36397c7328195035241cc85841eb99b6032c0618e2f1a86415c117823f092d02de6ef8e49026e00dc38887330e0e1cf40a18da501c61d146d28ddf1c9204dc18c811080e739240f98e6c807304b402381eb0072068c2a5816702e636cc69280e90daa02dc3888e1b0fa607dc03946d58182475c6a146d382ce055c49743a987e20fd473283a91cbd05960fd81648d8710142aa88448d5b1a0c26746ab885a05fa34cc471130907de0fb816485ff0bfc18187fb1de51a2e9a18e508d0f1bd449e44ab88b240a42b684aa89831a0c260467d88c200ca326c9cf034a26d2324c37906324a42147c28f1735178e03786a087234a5c4ff839109e62e6a1c8d2970ad61344147c611023207d2038c203052e0ee414785e300e21f5c1c892c08c83486c0ea8ecd04dd18f651085871445184651085870c0a288a288c5111385183622c92d5003d178621f84b88b5318642d490d5021e175627a89ea8b73197c4f545afa1aa043a2d4c9ef09de27aa2d0cf230fb915be4ed856f2601161e27589fe860b0a7c33691730b0e0c1476c45978d22140a2c6c307021915d609f90c88aa717243718ee48a67148c34486f30dce16e49924529870e207a1f2c5ff07c9149630c83872415045e0958b8f022d14660a1847e8a2f48dc216846125f50486037814302410a96183929e803f007c15241af803e06ba105c01f041513f600f8532809f007c02744d5803e3f5a262c01f0b5d12e600f8686800f007c003425f803e097a141c01f0505128600f88d8887b007c21e447f803e2052188c01f062111ce00f888a88cf007c4404429803e21fa168c01f05a101f600f807c8847007c4374411803e21a2032c01f00c90fee00f88668793007c432436f803e21821b2c01f10650d7e00f880e86b7007c42b4357803e214a10ac01f04290c3e00f86aa8393007c4244165803e1ab2041c01f0c9101b600f880680d7007c1874069803e16a2019c01f0065019e00f808280a7014c4f180fd021e19fc37788a713b613ac4e9405381fa244c087405191ae0722012c5ff128100862ec930a803f1b4c010854d0a9e0d7c00f887080430084208836480430084369884f083a019c03684490dfe0d6c438402190961b4c21d8165004a01a4010805300d6043402886d30ab21042029c0530f6e21c20b2c0530da615342a78767003f00940348021003e19c475a810d23ba05f2029c6d3004a49d442540518df205fa012c36500a200941b286fd00a501ae033806d07f6424a029c05300ce01b42ad816b0d9a21b41fd40538aa61042012c54f0a9a01a4033806b00da00943bb885b079201a4033802106d619c475a869880a34cbc49a40258a020544012816110860dec06d887100a23d3c41493470da9014681b8337107a0dbc41c402586ae009437b86f5126900963698357004a019c03680fd0891013670d82ef1c910096234805308761ae4010801f004a105c0b285d500a201341c2826a80a740e421d80530d72007c33f846923aa153c2a38423030224f48ee4423884619b43504423803e009420b854906e9014e9978eb500ce01ac03682910892014c028804d0a4a1632208c06700da4cbc99283fb905a112205bc12d016d0f9659c87f50c210f2643884f1109d0d96438835f909e0d6e27d884686af01a4033806b00da21ca0d6c1ad08450cee33f86ef20610cd622c86bb0d061dca17dc37919e10a9633682a504f106be01482a50d0e06ba176c66724bd0abe03f8192808b0814143804523f507961fe90a6832705fc0c180d581aa064a0aac265014505363c884952005043e498810f265e2932087c931021e0d14528410f821e27c41b28931023319a47f7410f90be0184233879a81e7135445a40bd81d6048c8e480bc81cf0e5c00740b783ca0bbc1f240a786b20d6c4d9409b80923eda007c09b1c7e039c72080b7001e35b40538dc9013638fc079868b1b35039e0078d6d013638fc0538dc901e6366c23d868a801f003c0538dc9028a432205bc0a71b9203740798d9b001e11f471d83fd084e111a04dc0a71b92053404d40a782aa38fc20280a70a7e390400791d71a7a02dc69087cb016e34840aa8e3f001e106403088ab1c71029e0738d6d014e36bc0b782ae81cf02dc0538daf02aa38fc202818701fe06140738d9b00de10b2073c34b016e348406380e705f606343a987330ea21cf40538daf02aa38fc0078cbb196e043c071917f0b2e0444888874508e6053c33e82951c460bb431e839306763d3c19a89f0816f0d7c05b841d02aa38fc00784051a5d02de0538daf02da35b469e80c305f60d5c72087590a7e1d4439380b700163bac08c891e86af029c6d7816d1a7a055471f916b1b3604646b680c305f638e41b992b90e61029e1ab80a702a2055471f82fb030e003c65e83c91a4205f40c0830d1b3603a41fd8e3900de179a1fdc08922ea106438e871f0e9213a40a943c9814e055471f83c91f924aa448f81792395) (ReplayFast.packedGroup 6 0x3740a2804700ce02f40ef8f348183002c02c8da50a76153c4698e6a817b1d2c00581a900b2369407480890daa054c2698e6a817301646d280e9001610040b98d250112054c2698e6b0a9e475a01cc00b0f9203040d4402f8016059c0178e5f007239a41fa80591b4a36cc05c8e6b023e02f4469411f807239a405c853d1cd502e6005854f00b236946d980e9007200bc72f8477001602e473281731a4a022473480591b4a0cbc39f87d307fa1b548ba40bd807239a4017846b1cbd02e66d9802f1cbe00e4734846b00b200e40178e5f074e36940748e6908ee002c0b98d2508320cbc88783ba8073131c00581671b6600bc72f803b08ee01646d2804719b605cc6928419017a39ac2a584a501721b547248039232604b470487210e2a05940f7800e817b022407484d30e9d00be00580bd0aaa336c00580bd0806051435686d3090e467c017923b0cda160205ec00b0352016405e8e6b1cd211dc0058da502ce1b7c6d940bd8016153c05e8d251cd211dc005810f01ee100402c8da5025e03a4197873f0fa6475c6a18891261103de0b38db2817b05cc00540b987ea0fbc734848d1cc902363f88e5e8017002c02c8da51bbe04ac0468e69017236cc05e853b027e463c0c6847708fa1d5473287bd0fe2251472f40bd9bbe023405c8db300b23694734812b0a86288c2358e5f017a05d42f240bd9cd201646d2847708fa053473240b9811a39a46ef80b90a86043a05ccddf0a76002c02c8da523d6350c0b688df1a49023614685470017377c735853f011a002c73580591b4a120473280bd1bbe04ac09f818d0eae011c05c91a500b236940238cdb1cda07cc1b08e491c1210d482d40bd8076026a05cce6d07ee026e8cb8e5e801701646d28ddf025604fc0c687530fa61d4439e808d19b6463c08b91111b660384005816d1a4a45d472f83c71c9217741778e5b0f7e386a046c05911ee39a46ef80591b4a04ac0ba85e51b6605b469280c700820fe47364059811a02e402c855b017a026c51140bf827e377a046c08d200602f404d80bf0996288a05fc0bd011a02e46ef8cdb01ee0c0c187869d0642386c73680bf023e3bcc02481e71cca35dc1f980370c8503de34280bd0136023405c8ddf1c920e7471783110cda3bcc6bb813f1dd603942168db2817b02e46ef80590a7e39aa04dc0b91bbe0164735853f024a39a405c8ddf027e026c09187ef1de635dc098818d0ea61ccc85a80b91bbe35dc09887ef0d0a0ffc0468cdb005e038407a80f722da04043b981370179048e0a1808d0172377c66d88f5047a048c9b681b91aee36cc017802701ea03dc309868111fa44043b990bb003e02f67768f8c8137399405c8ddf027e04947348e6d07e6026c09880bd1aee1fbc779409b824a39a404680b91bbe06343aa809b11ea08f4117409b9cda1fbc7798d77006e222404d8e490606386a092c0b91bbe04e4258808d024a0164735813d256a053473283f108f21ecc3dc87a503060f4a0a6cfd310423a7487d88fc827b23d48108ef2811b336c0a681951cca128c24d813d011a4ad477980eb0cda0b64352408d80b239ac05c8ddf029a39a42a0808d144504f609e81958172377c0a68e6902720164735854108ee04941f884bd0f721e940e683d31cbe060e1d29150829b023405c8ddf080a124c7328477024a336c186814d22ae2b946d9802f22a239b472f83f302f60e9c15c81eb055a350a0a6ccdb0916050c05c8ddf080a04dc724830d092a124c73285971cda0e74717851901be239c2c881fb1c363e342c289c8826f1a742b4814c811b02e402c855b08ee336c2498e65061a08bc05c8ddf19b60c346bb8131027e14ec092818d011a1d5c6a184e707e639b205ec1430172377c66d81370262392405e8d76824b049405c819500b2156a092c125046e107402c8e6b0926399420f8d4320de144c0c14237832a02e402c855b024a02e4355422f817205fa0cac195024a107405c8ddf00b239ac08785411cd21014697842d02f5065605c8ddf00b239ac0ca8e690a82043a0cac41d00b239ac2498e65083e123c6a1413f818e030c69280ab1a85049666d9173083a0164735813f1a86107c732849b024904fe05c906f0a26060205cc0b90a8a39a409f8059032a36cc0b38fcf1aee05a42368d2513fe106472f840121ad065602c80b902a2055c73584d30a8a39a40ca8d77144215147348cdb08d6397c2008fe1024906a60b98d24832b05440ab81948173151473480591cd602e46d990ed22e603dc6bb84e1032b11b44c2409fa56a224c20088a5088e465c04f413da32e399202cc0590a9e15d2093d197256904968b98127201101666ef805921f2150c734411f87fe1a5c2e583030ad20ec48b64059823e377c0d48e6500b24d846d98125045e350c2ae81311aee0bfc47a41259bbe047c02c93611b6606a47328e6902721324218906f0cb101660d48e65023e1f440d48e65046e39a40928ddf023e04f402c9173032908de6ef8e49026e06a4732811f22d636cc264822f87fe45540179162835343e408f91731cd20fc46ef81390096047c09e8d77032a4d846d9818d0ea61ccc826419580e639a46bb80371bbe04e48d2411f823e35dc2488e69093e39941f88ddf08ee459409ec0c7018634948828d42823f04f4075849919b6047c093c5971de504961d490808157)))) (q (q (q (ReplayFast.packedGroup 6 0x27607180d080ab051c92d4051a6d2298a01dc25d14c9009e1c88b60802f009c38089ff002e20dc01d84f31442015435484cd0996014422188e680ab005c02a8019106e1c042e2845d088210ec1f18255075e0f5202ac017004e27fc01d84f3144211a4380801908ba1a349bb83fd088610ec18783e31eb6485427291eb20023d7200bc0170077009c9978a2a802f009c4ff84f314420274061870108ca1174060809d21ce009c4ff84f3144211a421d803b0882110c25c80c307d21c0400b868d017a13940b0838915c639dc7398da700aa35f200bc441088612e401389ff09e628840618469265e1c042e2862b0c4e020c26a80df0ab64ab400b84e50476459c0be401782b6058426d801704ae2b8c32880b504160dd472c409d813a1104380825f099a1aa204ec02713fe13cc510846908761c043ae88d5069602741bb860f230a03a204ec44305120c2c2a791c1013903a65168a2705d62892060c02713fe13cc51087010886110418786a901d2014201dc02713fe13cc51087010886110406084cd0a8e07241fd80c311ae00ec02884df11ce07ec2e940c3888607242a3804f0185030601389ff09e6288421d845d08820fa422184690e021aa4232830f097202f48738a2d143e2844513840707a2419c6c28dab1d0e038c1fc907c804f030401340f789b20d947f582a904f10146380868d00a102fe26587010b8a110c05f884c81d3132c266825e804f009c0748323064a0dba055ce5508da35c2036c46d1b05009e38080ab08ca009c26f86a90882156c041868c804f01b438080ab255a1104221843b0ab64754307845d031e0f9c12f86a926ee12e43ad826f2596009c0868d8a81574cbc055851d0ecd02ae036932f01d202ac22e853901ee4cbc36c83cd02060d2c1e485e882071b643808443265e119449e80bd00ae0dd40b084e50d1a459c041817c817b051c26a925b017903de193832906dd03a638086a880db1c0403686a90c1e037e15d81fd1f521c042e2918501be110444983d5097208ac0cc406d8a8e3ea415d870122a20f0c074806d03f6183c8c240e98ab61aa40fe84a08183132c266844306de151c12f80c10187133438093770d1a132c26f865711ae07f43ad81a107f503069978766817f1a5c25c869d0ae102f634684e481730dd41a9800a816f26ec27d89be816b117c1da40ab8ece147c030409f8d7612aa04dc6b51005023635d860c810b16842824073806206ba031c54d1291016e33c805a80bf0564283405d849222b202dc37f11c10166115889e809b1af40f1403b8c8e193a01cc119134100be341806f0d49002e01c80bf005e39a402c8da5009a11f473288f708ee00e402f805d001635dc094854f0fe2249c8fa8e5f0c3a160c1b987391cd900e60428e6500c6016c6a1803b0a7601646d2800b1aee038c039808d1bbe47e439888c30071023601d853b00c6021473283fd22e102160178e6900b2369423e804d809a01ce0178e69001611b46bb406380b6350c0178e6900b236940058d77083a018c0398e6508fa1882039c05b007614ec0178e6900b236940058d77084e39ac47b85411bbe037404f907880c700ec0178e69001635dc02c80631b49016e0178e690076016c73580d30a82377c02c88f71b4a002c6bb80e3025200dc023832f0e7e1d0c39980851e6a01cc95a810280e710040394085805e39a402c8da5001635dc0718129096e040a031c4b5096e41e202dc03b00b6018c732407383be01cc0a5806680c700bc73480591b4a11f4069842b0a7600bc0058d7700b2369483c88832569016e01d853b07fa475a01dc02f1cd2016c73283f1001635dc01d80590a42369202dc02f001600ec093804d80b2369400590791aed00ee0178e6900b236940058d7701c604a4023847711ee11f4732803b02061cdc02691530119013602c8da5001635dc07181290076040c39d87c3005e39a403184be807700bc73480591b4a11f473284770016053495a402f805e00ec6ef813f0a7601646d2800b1aee038c094818d0ea21cf43f585471cd612048f1809b1cc900ee2aa802e80731e84692402f80b236940058d77025210140178db30072061c0bd8d2f083a02ac6a180c320a24524139872b08ee1cd439483191272392201cc5451bbd00be01c91cb005e04cc8a04039805e11dc02c8da5001635dc071812902261cf43a887430e5a377c8e584050072349405a8d4323d60fb47354039826634ba017c02f0072037443c4039880a133c49c8e6d1c92377c09f800b1aee01646d2804703e600e405b8e5f07e6016a01cce49001635dc02c8da5008e0fdc0f980b6805f39ac3618ddf0a7e043a005c00b01ee01646d280e9007200bc01d8e5e805f00bc00580591b4a0134734832f22d223dc02dc7f11cc901362aa85e68077002c0b98d25011200e402c8da501d200bc026871d0e92054c2698e6b0076002c2a781731a4a106406e802f028a01646d28047025e45a41fa846b1cca0ff421380670daa0212026c419005e01646d291752366016c0648d43022238bc0268e6922d21f44732404d801601646d28405009e07dc0264039805e002c01c803b8d8639a201cc73f0e9601646d2812f0072350c05c8e5f07ea1d1c3e1846b00760ff4732847d097500ee39f874b00b2369409780391a8602e472f83f508d6030401d87430016) (ReplayFast.packedGroup 6 0x1a8206fc6ef052e0d3435a8119004a2a6410186fb177a037c0dc8afb21322eec1768a20811f11dc0d4832d011e046401286b70df61bbc5de8a9915a60dc406f8afb205616ec08483ad1f5d037e990870e811f17cc08c80250d6e4b64569867f0af63ebc3f6808f01bd06e63b781b1a6421d920d7c025148d06a601281a906d63afc3778a468353009459385a9161506660128a42832b13d4510418f828e063c0ca802509d628820cac47705b9063e23b84f505b9013e6e28395009d04963328e9482470e2c091812507260e74712418b826204d46f24025804e009499784448143080c1a786b50c0209ec95e85df0fee1ff4753876d0c721c3419b8333044a101c205840d07460a7414d92950781026e2d489e680db450c860912a8073114c331809a804b063c0128527004e043c1df85d500d900961df8039031e00940509092828f009c08740a1804e043c2f78119136a268c27a8152804b00e40128119133d00e60c7932f0a4e009c01c814700a3043c51684f5141d00e60128527069e046401389cb14c60144347837102b211444f04025804e009408c83bf0a4e4cbc0c789f714c6014451b89b1107e18c2012c18f081e149c012861b00720a5c1a686b5023226d451d827b0406062c4f28a2d032a433419c837702a2139416880a10be6076c52c923914bd06564da82b30f1a1e2c3b882ed1ef2297c4158a58807304640a3837b069a269c1eb89a4804b00941df8119007229f40c7c6ef0f4500e61df861d02ea27ea012c527004e00e408785df04f60efc4f6850b0cee009201cc3bf007102a634286bb0cda0b8433d90c0811709ec2ef85ff040602b41f285cf20da41a4872920f011616741cf80a9074505360a690f283073f2452a818302e2281c2e78a5883170c6417d41839f9227ca0bac6ef042e0acc13d800f0fda3a2c7de884082e31bbc9978fc914aa4cbc3778217004e05be13d8f41001d05960b281c280df0464013801d0df63ea40d8806f214a100c0de415986fe47fc754870a821b165453d87d5004101b616e8b10804f009c299815912221bf408c8671004e46fc334867f265e1814454837700da472c1a5810c82b30cec013406d95762c3c5ae882f150d010e03685c11d05009e99880430f120564013818b05b905663c4804309a24cc437e86bf002e13bc9928611051e17dc0a9ca2913d6173c4d2410d82b2272a021c119021a4cc437e8671008618141a58a21138626a44f78a0300e228fa086d32f021a153c37e8f5702d61fe2086c1530219056651489b114aa01c44fb410d821a05f437e81591eae18fc08c91670a8e1b1c36286a082a7054c99881190dfa05bc28d82dd02e24ab423a891a82e34cc40a9811902e20efc086816f0a3a05d428081510a8e122437e800f127609ec1ca89ad268e209c41187db1d4e4bfc81b831c82eb14040a88475030a0d2c4fb829725e61b720b7c6fd0ab6133437e855b07f60464338933102ea144c0b7820d1d5a195c0b281a082eb1bf41fd83bf266204640c1838902e9060e1068671243607543208ecd077a171c97441758dfa156c7ac866905ca0c442c4416f83a62232086c6fd021a3d5c0b787f8821b1bf433886b70a3a4c3492d810d0c7e19a41834171877e1bf433889b90dfa19c408c932f05ca16fc5b482dd133e173c4e5416793ee28dc1eb89ca82cb071446b415b8b2a15820acc6cb25da1b320a9c6fd23960d2c0a98a0f02321bf433883bf266207d44da89fb00e2273a0a9d33114b1053e3c286f71459053641387db25790526871851b027a049a0a3c5cf05b9051611c90d903ae0f7a0a1c37b039d04de09b8ded08da356a08bc117227a35a423d8d6a827f291424e8a64825b0b8409440b5825a147c05a413d8cae0aa407c8428826f11ac2388d5c826704cc74084711b0d04ce236813282534a3c22e8128825b04b4947413388d63602096c61d0253149c871930d1911049e3488566824b0c5c1a583990715048e1c58dcd071e0e5470e4099813208ca08fc66d059209e2089c6151fc6490c1ed81d7006502160428a4081db03b416c410b85c20c1205fc415006502d6488855a80f30d240b88340806f04a401b40739f32158a027c38d1bb1008e011832902161e7a011c0bf041e013c19386a90dea005c040807900e60a847728347004602d205fc04f054219b435e836f017e1a0c10a8357090a0d7c13c802308b6047c0898ed91d9240ac925812305fa47ac29a8019037d048e25383fd23b2019a089c6bd02ba1a0c99c86a1098a044a08fc62d0d4102fe05f91d506de013c86480068227105c17a40bf86de0a8433686bd0226019c21c80be82270a8433686bd087e02fe298835b04f219fc29b404f854202fc76c8ec9029e013c0fe888d20561a7c9bb852d1fed02fe1508149017e044c23f40bf817e1a14150869705be1a4c2968683029210149bb83470c1e09bc289843b099d02fe00e8149054219b435e8279060e047c1078fe70a8a3f040b692d1017e1174219411f8c5a0c4205fc405245e133c17a80bf0d45044e0ff85b0806f011c01b82b6822335fc15e8e0a80cb019418d410387f600a410692d303aa171c5b480a109bd03a637291c50ae5038e79e838881bf143c1e640d184260702061c26b23e609b2009c205049e16f400940c189e21e6205ec14b058902d60ae84fd000d)) (q (ReplayFast.packedGroup 6 0x170c0a08459009900ae0b0802a80af007417a87028057002435d869f206a083c30486d900ae1bd4792806b066239141c286190a5616fc02c827104da0bc40fc81dd00560f8c7f14059803a08b44654057803a40d402b87030db2182493a844880af007438080608013002402c86f700de015c76183fb2436182202bc01d00de485434d86950d760a9402c86f7079217a434f86351446015c1e28e8d0db101be34d80590d7614ac3728695054a1bdc03780f902be136426d859f00f6052c8e08f551d862534304407b830a429c22b84670db1019e35d845f11d9016600e869b0d2a1aec152806f0e0601642ac817e80b30074037870300120f242f486bb0d361a7c0a8805500b201ec04086d905d205242e18067030a042428084d909b614747b0859f06020a4c17c8083213209ac148863b0b4617ec00e870302c61b74358883f13ea27cc4fc89eb13da27a4483815a810735c46ce80ab2275019e2a8810880b30074037870300120f242f4869b00b215442cd81690322020c1e2830f0afe450c1c4805c80b301540c2801d079217a435d86950d361a7c0b680590b3e159c22f84d90b860f1402b80d9061e450c1c48e551cb235c472b8d9d07f2027202cc01d00de1c0c32b8ead00b204f44674059803a01bc2a68702801300741e4806f0d761a5434d81fd001212b402c870302be03740cd8fd522de0c248bc846707f617d419283c30aa215f4951806681bb0074004806f00b21c0c34a86bb0d3612b40fe83c90bd21a7c2cf856708be136482d85c30eea03bc19280f307fa007403780590e06156400e869f00de07f402c870300121aec2cf84d90d2a1a6c256905b079217a42b3845f0b861dd4077832501e642640c2840108ea22ec06e40f380ce12848ec40ef8db2450c1c4916d1caa35c423680ee80b3002435d81fd01e6136426d86e500b103ce00e869f079217a437b80f30c6a043a079ce8d0179002603786950d36002407a80f30a3e03e60bf814b032503d635d830720b503ce00e87030aa205fa004c69502ae138427187250cae118405f85bf0b8e105482d81970b1e3a3c00480dd036a33447f0807b131d037600e806f0e0607f41e485e90d761a5434f86db00ae03742e180ef803a182c18a81ab16fa2af458987f315e1037600e837705ce182c0d58b7d16f20bac5bd4009803a1c9427181570d2a171c27080bf032e163c747846120b616fc32b81fd079217a434f86f71e8a0b9c30580dd00121b6c02b8a1e81bb071466882af1fc10166370859f00b23f52069c01d0a563ab4381409f87b2027a04bc1f103ce3652037c7010d3e01bc37a8877000d01be06986090c521aec31280f3050201bc38086f509a21a5434d869f08ee121404f819f0232037404b825301de0a2c19e40efa2860ac41c48d411caa03bc07c80f5106236c49848d9c8233007408c85e881bb21dc0cf860901ba0466223833f1d55037615880ef01f205ea069c06f0c5a1a6c18780d301ba121417c82f704d50376037830f01ba1c0437a869f000d03ce03787010dea1a6c34f840f0826105422380dd0c12119c093800680df1a6c34a87010dea1a7c1fe809f00de10e429b406f803a1c0c2008fa908720204312862d0232071477680f3040e01bc968411980fe02041958109a4360fea076c29f204645cc93040df8642037c1b69022817f0ecc23080be81bf037c16d831f251a101426740df86420db431b40b9855249f2050c01d14c1023e34486f70a461baa045c6f71e5d01f60c0818508c603b2038c01d017101be837826e80bf0074219403d807a017c68e82191a2d017e10f821d1bf100f67028e250436348a013c3ab246d0096532801d803a009408c89a4804b007408c802501be26a200ec01d004a009c31e401d81be023c01e805f0df600942f792d900de4ab400e859313860d2c334807d011601c450086830bc5022e01281711772050c5da407d8cd2046401286b716162c7c59183b90d0606940b28e0c80bf037c0cc80df007a00944f780df007a017c04780a1011600941a7807d0dde1df40ba800b06e22b1a045c02514022c2c3be8203069e2d4c36485ff1672022c3b581b11695028606f803d00be009427a890b121a2c2c599834f01420424364407d8b9e06ba02fc025004e2d245908baf0b9e0d145d9403d859e037c01e92ab011e00940d7816f14022d3c5748683241a43cc55b8827082201f402f87db02ba2d2c0a290df169905be06f92ab007a06bc0128a43004a17fc13d856e80fb17cc03e414786f6279a084c6ef0232120c42087ed0016003c1b88fbe81bf009c274810e811f051c0c7808f09d2051c0c78587011f023c01286ef032a2d4a047c10901be023c23b8119004a05bc51084b3035226b45db8acd030606e20d4c02501be0424047816f144212cc334867f1d5e11dc0d481bd156e2b3c1dc89111d0506f60cc81b98cd219fc75789111d06487c43d41a9804a0424510811909ea2adc540818386e20d3c005416f804a1f144e14109a65e009408c80df135219fc334802502e205d478c8b250f0620ba06fc08f004a19c4569802516a6046454c802701be05bc5de40df804a046454c835905662ee401e8b2700e207d2047c119004a15ac0d4832d011e0acc06f8109153201bc0c14109804a06a404780df056619bc2b58477023205c4037867f0d82) (ReplayFast.packedGroup 6 0x92404a8d91008e04bc0158089010e36b469a83e10232034499941199bc20acc16b80371ab1025609180050d36001c34f869518c6025409180051b8637a40f88d11006a3784068813b1b7a012408c8d5902f6062c99a802b010e34d208cc14118c6163203fcdeb0d361a5410e8c63011a046403f8213116a36ec15e82a51ab1047609e812d00390446088800a8237033c03d811b09ea043a08dc61921aa042208ac20d042200b2074c46901a6033c277807a81b702349a9402981d200a4458810e805303a408a89d5005227a406d8a1d023a0ad206dc115005203a44928ed121aa036c50a4029942204544ea80e9011a005c50c865f26a6204474c90f30052287208ac0e9011a005c50c85db022a046c50e92f504ea40d43398a110062197c36b816107cd047632f8a1082370e0c4924115822a149450e411593d20dec0898a15023604544de411b802e2864074808d025a284c33b8189142104560748719142600c6030803102520422018c0310227134408440db89e22842018c0311442197c08981d900c2023422e90991486290433a92ba80fb4264520403180c211bc947811b023a044c03e85010d220fec5b48031035901f6030811521c6054406d807c822b01840468a2103b2197c254845d1485044e030927900c2288432f82e91f6a09441b3860301b211747858a42821709d451a40d9934613ec4d240d7870a01d2048c0c10fb20242046c109011a0d2c1e440b1863e173204fc6bb063e042a04ac32106d102361a8807d93ce13ec4f540398abe00e203cc5ab10460d548298f471d4101d6492806080df00a403780750dc211142158efc80eb0364014867f0dd2172430b807926f6191c350406f80de00a433f80750dd2172430b9015089901d6014867f0d721b8434d887700ea401c152817c80eb47ac77e406fa06a00a40b0805e80bb1a6c2b640298cfe1bdc78c401f8d4e001c3504009854e0d0a003c69b0d2a002402e801f005204fc34f894906da001c03a8485030a05fc15180b106ca027c25c405d803e04fc004806f0dea0c9c194836d07f6017485982070366484c764807d030206747a2407d82da096408a8c9080df007c014813f00121a5434f836d242a023400340598872178200fc029027e002419086950d361a7c03786f500ea007c90a8fe7011a001c16982bb0712450c20d83cb00b2288a00fc69f0d361a54004813f005201bc37a801f00eb1aec16a830705b21164003401f8d3e1a6c34a8009027e00a403786f50d76007c08f8459067a01f200fc3290d76064c003818509b2025400f809f01b212e2037c69f0052002407a86bb06520c8434d8695027e1594198832700de1b94370852b00fa035c8378fb903ca3f8a037c6bb06520c842b28331064e0fec8598445041a155c03a81b700dd01d6106840f0d7649640d0807507fa3e92078c2d325ed01761fd90b30366425c764876309c500b635d867d003d00a6004805d01e2153401482d505ae1d8c84b84e28053153490a83fb06da00a401681e080bb03c434f869b0d2a002419087010dee153407c805d0a9a485437b86bb07f63f9c01483892286007c450805913fe054c0b1405d8d760b5418382d705b222841fd8fe70afe00a41c4914323ba017207ccfe7020903c60048701064e03c4918407d8d761ffc03e82d5023e13640be40f181e215341fd40f180120ca414181bb04ee0c840968701064e00a40169211022610f437b914302c64bd407888270fb603e44fb89e114aa1e1c05040f981f2188a09fc55900c103160e88a7906ba031200ec01d027d00ee00e803a827b00747c74137803a1302053c01d014d04ce00e87e2824f00742f44119803a0d4a08bc01d11dd042600e8766820b007439140f9803a2d7a07bc01d1e9903d600e870281e7007457c40ef803a28e2074c01d1435037600e89e281a7007452240cf803a28aa062c01d165102ae00e89f8813b007452e4097803a2272041c01d1399020600e8ad080ff0074537407b803a283203bc01d136501be00e85f880d7007452b4057803a2b0a026c01d163500ae0648b6e8013007435d804d0b3e0a4c004802b06ea0d2c34d805705520c0417c82ab00ce01ac37086bb040a0414116826c80d70074035878f020a1c0c5b4816300de0dec0a384fb13f101ae00e806b145a1e3c9be406b803a140403589eb13f2197c254878f13ed01ae280878f020a034c27292f50e09019e15483fa80af1a6c34a86bb054a00ac34f86d900d6450c1c4805700b200744f589d7137e28ac3f98a2c80af019c1e2404d809a0c9403b807f0d361a5435d82a508be1164015869f078a01ec37b86f500ae043a03dd143071201640378a2c80b31b3c235846d1af1015e29d844e809b007422f800900560dd4230820b0d361a5435d82a508b2170c32b869f009a015c02c406b8dee018600e806080b30b148c481a080af0074014845f06ea118410584590cae0d2c35d82e92132486c0ea8235048606d412083150b6e0ddc1c383eb11d20164035816b09ba091c02b8549046214ec0b1822104d22284062806f02ce04dc099818d0b321d448d2873d04fa045c04b406f803a27ac4df8a2b0e32287a035c17d09c64b2c2e392f880b3117c35d80f709ae03a42a8817c809b117c230820b06ca02fc1fd8033015e05f40518551019d00ae35d869b0056))) (q (q (ReplayFast.packedGroup 6 0xd9c000c11b01ba00341be86790712001478288270fb61c5c0018011000e000403585f5037600342ff80ab21ca16d433c837d1e0a20a438688270fb61c5c001820504ee20943c0877b0532020c18c902d26d6071c85b826d0186027430d802b049a00a433381a320ce41e415f40018002001c08d800d01ba19e41be80051e0a02ac41387db0e2e000c008820504ee20943c0877b05320e241b6808306324dac33282c1038e068c14280928003046c00280dd0156001c00882770712002c000804f0ab2048a003c0110236003406e867906fa001478280ab104e1f6c38b8003104a1e0414c838906960e5c00382f28023037400280ab0022049c006867906fa3c1441387db0e2e000c2ff81bb00d6176431140118236003433c837d1e0a20a438688270fb61c5c00188250bfe0e7c5958317010619b40dd80bd00d603bc01c80ce800b0374055811b071200341be80050ec21e54008839f0632020c0208017021e0064022404181ba046c00680ab000a1d843ca837d00220e7c18c80830712027430192e700060066020836d1c49004600680dd01560a6408d800506fa0e2413b8019013a180c78d92e721ca000c100804b00fe0044760831904960db40414019801a19e414c837d0b661e0400b80570d02043c0e3805b1ede0c5c1ce80830cda1a9c00c804580ee4b9c0ac86070a1600a46b280ee803301548c68c63012d001606e80ab0532046c1c4800d06fa0d2c082801904ee0e5c003800505e601343c0810f104a3ac43858f1b0052142c04e805901dd0066082804b0696046c1c480dd001a0df4102807f00aa0114020824b19563b042178018800f071c13b8205050a030c80e40018532001c0698317001a0df433c87610b6616b402d8795038e0e7c1d08277050a022c00082d3010e000c102809381860932043c31706fa1d843ca839f04f6021c0ac400184ee09ac0c380010186033404982050165022e04186b3019d021e00b80f68103022c37b808701ae195428f80c11442020418b89110aee196c06b80c709f62ba2063c319158e4abc55740c18182046a043c67f010e1914063408181020c6407940099fee0022063c0e9001100460088008808b011400440238046002200bc017001101ce0398008818b14a400440bd8c3a04da05ac6870011028622e8008812f192c00440958576002200cc019001102262398008810f4094004407f8f1e0022037c5630011017667d800880b33ca40044057906e002202acf5f0011013e30e80f4809b1c04004404b8be20022024c5ed0011011e30e8e8a80830a1c004403d82c2035c5239297145900de0468f1c806b1bdc05a402b869a1922012c55f024900260048a2880270c840764009814213ec5054005801e0024693821d00260d2c3bc8deb0296023401289250a9e39ec002801d1026049c08e800c800b10f40028076804b004c1a5877910ee37aa004c01306961de46f5814b01aa0024159834b0ef237ac04685451cf205cc6bf8169026a36d493b846d0e761f34012854f1cf500261a587791bd6151473c808d001205cc6bf846d00ad0026009834b0ef237ac2a28e79011a0d340b981111afe05a405e800908da0132012c53d09a613fa009c0e71c9500461be882510521e0438682f3073e071c13b8f30801b046c012400381b201da000c001072a0e3c001800b02460034716813b1c22079c0248d1b018e00d4653869f009e041c02e90e8801b00041c783951b3238b40958001071e0e5468d80c7000600340c687570eaa00d400581230d3e013c499915f03ce37dc7088013212900361c7800b072a048c2a1869f1c51000e000838f072a346c06380350016048c34f8e2d009e0fe409c80031b32150c02382b3031a46943a981ed0e6637dc3a282d71acd000e000838f02460e541938321194e0da2000c0010246060402a81848003000c71a800d000238940078d1d018e00d404681230d3e38c409c80110a7603c4124803d1bf2025c43540118022000c0008e25001e048c34f8e310d2a03d40158e330dda15042a988dd018900ae00180011c4a003c091801101ea00ac078806f04920312015c00f0d3e150c71840118006000400781230d3e38c4003800d1a3a031c40f80590e02004423b85430081004629782291c650036001800f02461a7c71a83f91c61000e00081230736002c0018d9d006e04ac023839b0196003403f8010801b348c01e8e0503d20032001c0010736002c6918ccd019619b4159812300fe00ac01e8e05006e000c6b880eb059a1a7c72a8139001a1fa40258e191ca60edc468400381960acc0988003001900ae09180010736002c03f866d059600ac01b801187360b5c6b881311a46032c0088217001901fe0f88e58806f1a7c72c83f91ca900461cd8011001500ae666804b0092394c70c83b70606065c87e858b0b95004606582b305ae35c401b8d9d0262348c33688e30c661ea438d873702020384008869f1caa1a2c8cb8e591ca642c470c8edb0606065c87e88d10af23aca006c035056600ac3898887001a1d7c6b881a705ae3812000c12318c634446e18dd3043a02346f5869f1bd237940f88087012e01fc190832700020da46c840018566032410e80351bc204bc08c802b0e2636ec3af8000810f370c6e98deb024637a40f8869f1bca001c68880c9043a00d46f08c63000a) (ReplayFast.packedGroup 6 0x2344dc86610022043c00389fb0bfe006c00940118002003400289b92136204474c801113a243cc00e40118002003400289b92136204474c8661011a1a1400884cb0efe130c4f589fb13da13c433b8f0d265627bc95d80290a021c94033921506ee186c75680fb100a42640ea822300650046002852513f617fc3428001001a26e484d88111d3200444f9866b0002001400f89ef1e2a004a008c005001a26e4008800503950046000909b10321f6c010400d800a0034008801d813627ea008c6d1002200340028001011a00744e891430b7247f200ec005001a008c4f686770da200441598001011a27ac32f84f709e24aec257810f13de0ddc28a806d0052145c9464011801a0042009c03113d900460008017021e001445c400d9fce0422004c10b13b1001e04d8005822600240128011000a00040468a4706f6001c5108a2f0cbe19dc95d8016801300940878005000200740128005001a00240018001002600c406f40258022001437b805e802300343f68010804700c4000401180460044002800d0012000c00b8001011a002c1b6809100020dec04685db0cc20a5c03c80371fa2134c03e4023800200149494011800a0034000810f0022004c00ec4ed148d004e0878001011a0dec27689c30cc20a5c03c85a50cea0212008c001011a002c004836d0005001600690990026043c00e80010022001484d88110896003401185270049008e000909b102e176c14b86610046009e00086af14be28ec1768a2c804b146c871810302a20ddc81b402386f61c6401b8a34802700040468005003a14ec027800b0012000c10280110d76003419680130052103c30d822d0462486c0118e91246a0f74071843106ca02ec03440238002176c330802309f24d3450740238002297c38c85271469004e0098000803b00343f680631d1900160068009000600741c38004803b008c00880090006012c00082050aae00a4009cbc706f6143403c4011801a002400180010022043c00984f91375004e17080de8023005c00480030002018400e801310461c2400880da803b02dc0004013801a00240018001011a0b841b6801d00160ddc0a780131e0a3c6c0bb401d8d760b841b680b0801b00d408b8035065a00b4768802b000200340128379003a043c04780fd002e009c4e1931b138100d6196802d1da200ac09985ae805b000401589250812043a015c001001a009404692cd005628ec2d38453145900ae0128001001a0234966802b02520142015c0250002003404692cd2525009600e8001136e00944f2871900622762012c32d004a27640478060804b00744db800108ee009484d80531032204401487b10896180403a861906ee1f842da8027021e142421083cf07a247bc4ef40278002176c046800d052e3f440a8909b103a1c3440b877b12221ae400e8009000614ec04086f707420e7c161800b030e032c07f80e5006a05f477580990085009600480b50005008e00b810e803b00744eb800109f6274a00ec001001a0234966800900060db4005814f00c1006600080158cbe18ba008c0010cbe19740dd8a24801b000432f86610cba00240018a25037626fa004c00d00020024087801100622f1a008c00d0002002408784f7000228b450f837b0a162022006c011001a005400c89d707023a34329928c80330004101808d25063d0c387865d0f1a068c51287db247a289c2fe92bc802b0004062808913ae09fc51240118002002427b810e801b002400689bf021e13dc000400d80023a94408844b219a0ddc03a4009802e002449283770dee085c1968001011a09ec3f680710de2023c336879712220e7c18b85768013000400b85d1029e085c196800100e228b432f92830fde2792003c0010062053a002c6bb012d0006084800501de00045b480608003001c00280ef02120004209841500f6119c067833500d6043484c809c800f001407780a100c100160038083001a00240024007800e042435d8001002202a486081212519004600880010d0a042435d850308be0c84170866d06ca486c05c80272519004608480010d0a1aec281845f022a0a7c19082e1000e004400a82e3243645cc05f802d02aa0c4a00ac6bb0a06117c08a8461053e0b8416d817d21da0c4c05c8265017e028c0164011800a001c1b6807704060004190834b001a02940bc80ad122e01740d1809d00f6180c2f5803e800f001408486bb00021a14006800701060b84190829f0a06027c80f831308be3b840d180b906ca00b41bb80bf01da0274133826504c23c6c14080a3104e175c05280af0ee203e41138076800f0014006837b000d002630f80ce800f000408480cf05660014196800d024e0f5c0779099013a180c33a801502a2438c0304005815604240b0903500030374000800700d60014067801101de01ec22980090032020a008c07b00020044067801989de3f9c0694011819e0014003806b00020374041800908aa00440694009801a19e43588801004a208c001804b0011004693c810f09ea01ea003c007000b001403b800d0bfe053406e4007800a000406e8007010600041b18022801300348518607005201bc2078008800f0acc0538007212a0252004c11b001a0df43858f1b007600746b2809c800f083c024800d00ae02743018b2b04ee01cc0044005800a00041e48108800b)) (q (ReplayFast.packedGroup 3 0x649a990eb001220440018e9921e6108c00e4009800e000400285ff21d64a1c0014007800a0004046800700260df40088661095e19dc33a803100110046009837d000e0014000800d011a26dc13a8673002212ba009c007001a000404680150951001e002800d0046001c00d80130cee270200dc0010bb6023433092bb23fa00dc33b8008800f008c00380050002426c4088e9906fa0ddc33085ff00360074153800104123c2c001401d93b24b8c4ed401b8a02204c00240138bfe00042ed800d011a001c7ec80118cbe26fa003c005001a00041be89b7213200c44e485110b2a019433589c6800b00042ed800d000a) (ReplayFast.packedGroup 2 0x2005c0304001800a035c0038001029e013a000c001001a001406b8007139e1984046909b102e1dec00489e520ba068c14a800b06ce000c326827b14b2003c335923d008e009c7de802e80130014003803d2069001e2ff80050002003404680070062))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27163 : (runProg 6 (evenMask 217) (s27163,get4 s27163 0) p27163).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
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
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h15 h32 h46 h64 h78 h79 h87 h96 h102 h104 h106 h116 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27163 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3835,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,(R (R (R Z4993 u15 15) u79 79) u102 102),Z1023,Z1023⟩,⟨(R u104 (R u68 Z1857 68) 104),Z6058,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u53 Z2809 53),Z7514,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z173 68),Z4136,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1205 u23 23),(R Z5130 u102 102),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2207,Z6382,Z2207,Z2207⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7810 u116 116),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R Z461 u14 14),Z4414,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1374,Z5498,Z1374,Z1374⟩,⟨Z2401,(R Z6686 u64 64),Z2401,Z2401⟩,(R u124 Z3307 124)⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4689,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u87 Z1590 87),(R Z5761 u106 106),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2611,(R Z7150 u116 116),Z2611,Z2611⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1097,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1097,Z1097⟩,⟨(R Z1998 u40 40),Z6134,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2881 u64 64),(R Z7641 u116 116),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z219 65),Z4185,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1268 121),Z5182,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2234,(R Z6448 u64 64),Z2234,Z2234⟩,(R u124 (R Z3099 u116 116) 124)⟩,⟨⟨(R Z541 u79 79),(R Z4510 u102 102),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u124 Z1424 124),Z5559,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2432,(R Z6828 u64 64),Z2432,Z2432⟩,Z3375⟩,⟨⟨Z859,(R (R Z4907 u15 15) u79 79),Z859,Z859⟩,⟨(R (R u32 Z1629 32) u64 64),Z5795,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R Z2691 u60 60),Z7252,(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4066 u15 15) u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1119,(R (R Z5031 u15 15) u79 79),Z1119,Z1119⟩,⟨(R u104 Z2073 104),Z6222,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u121 Z2931 121),(R Z7686 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4306,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1310,(R Z5378 u106 106),Z1310,Z1310⟩,⟨Z2273,Z6498,Z2273,Z2273⟩,(R Z3180 u64 64)⟩,⟨⟨(R u68 Z580 68),(R Z4585 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1495,(R (R Z5670 u102 102) u106 106),Z1495,Z1495⟩,⟨Z2461,Z6992,Z2461,Z2461⟩,Z3425⟩,⟨⟨Z914,(R (R Z4943 u15 15) u79 79),Z914,Z914⟩,⟨Z1738,Z5846,Z1738,Z1738⟩,⟨(R u117 Z2741 117),Z7424,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3730⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4098 u15 15) u79 79),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u87 Z1166 87),(R (R Z5052 u15 15) u79 79),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨(R u121 Z2128 121),Z6314,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2953 57),Z7749,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z387,Z4354,Z387,Z387⟩,⟨Z1337,Z5417,Z1337,Z1337⟩,⟨(R Z2344 u110 110),Z6582,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3245⟩,⟨⟨(R u78 Z635 78),Z4630,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1531,(R Z5697 u102 102),Z1531,Z1531⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7084,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3496⟩,⟨⟨(R u4 Z973 4),(R (R Z4962 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1808,Z5986,Z1808,Z1808⟩,⟨(R u53 Z2758 53),Z7453,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3854,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1058 117),(R (R (R Z4997 u15 15) u79 79) u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1879 53),Z6082,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2833 117),(R Z7530 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4153,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1215 87),(R Z5149 u106 106),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2217,(R Z6400 u64 64),Z2217,Z2217⟩,⟨(R u121 Z3037 121),(R Z7847 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4477 u102 102),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1381,Z5508,Z1381,Z1381⟩,⟨Z2406,Z6716,Z2406,Z2406⟩,Z3331⟩,⟨⟨(R u32 Z777 32),Z4694,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5767 u106 106),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2658,(R Z7166 u64 64),Z2658,Z2658⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3886,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1102,(R (R (R Z5017 u15 15) u79 79) u106 106),Z1102,Z1102⟩,⟨(R u104 Z2010 104),Z6158,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 Z2899 104),Z7647,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R Z250 u14 14),Z4257,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 Z1276 121),Z5322,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2238,Z6458,Z2238,Z2238⟩,(R u124 (R Z3103 u116 116) 124)⟩,⟨⟨(R u4 Z548 4),Z4530,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u124 Z1436 124),Z5570,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2439,(R Z6862 u64 64),Z2439,Z2439⟩,Z3384⟩,⟨⟨Z887,(R (R Z4913 u15 15) u79 79),Z887,Z887⟩,⟨(R u65 Z1689 65),Z5802,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2723 53),(R Z7270 u116 116),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4078 u15 15) u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1123,(R (R Z5036 u15 15) u79 79),Z1123,Z1123⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6242,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u121 Z2935 121),(R Z7696 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4312,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1315,Z5383,Z1315,Z1315⟩,⟨(R u124 Z2278 124),(R Z6530 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3206⟩,⟨⟨(R u68 Z587 68),Z4589,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1499,(R Z5680 u102 102),Z1499,Z1499⟩,⟨Z2486,(R Z7030 u64 64),Z2486,Z2486⟩,Z3441⟩,⟨⟨Z926,(R (R Z4947 u15 15) u79 79),Z926,Z926⟩,⟨(R Z1762 u106 106),Z5859,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2745 117),(R Z7433 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4106 u15 15) u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u87 Z1175 87),(R Z5076 u102 102),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2145,Z6330,Z2145,Z2145⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7762 u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4373 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,(R Z5446 u102 102),Z1341,Z1341⟩,⟨(R u46 Z2349 46),Z6610,(R u46 Z2349 46),(R u46 Z2349 46)⟩,Z3259⟩,⟨⟨(R u78 Z680 78),Z4644,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1535,Z5718,Z1535,Z1535⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7113,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3505⟩,⟨⟨(R u4 Z982 4),(R (R Z4968 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1816,Z6002,Z1816,Z1816⟩,⟨(R u53 Z2762 53),(R Z7459 u116 116),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3873,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R (R Z5002 u15 15) u79 79) u106 106),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u117 Z1913 117),(R Z6100 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2843 117),Z7568,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z193 1),Z4165,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R Z1234 u96 96),(R Z5156 u106 106),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2222,Z6412,Z2222,Z2222⟩,(R u121 Z3041 121)⟩,⟨⟨(R Z514 u15 15),(R Z4489 u102 102),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1390,(R Z5531 u102 102),Z1390,Z1390⟩,⟨Z2413,Z6784,Z2413,Z2413⟩,Z3351⟩,⟨⟨(R u78 Z799 78),Z4708,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u32 Z1611 32),(R Z5773 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2663 u116 116),Z7193,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3934 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1107,(R (R Z5022 u15 15) u79 79),Z1107,Z1107⟩,⟨Z2021,Z6178,Z2021,Z2021⟩,⟨(R u57 Z2914 57),Z7655,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4266 u102 102),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1282,Z5334,Z1282,Z1282⟩,⟨Z2242,Z6474,Z2242,Z2242⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z557 4),(R Z4560 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1459,Z5586,Z1459,Z1459⟩,⟨(R Z2449 u79 79),Z6934,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3412⟩,⟨⟨Z894,(R (R Z4917 u15 15) u79 79),Z894,Z894⟩,⟨(R u65 Z1700 65),Z5821,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2729 53),Z7353,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4086 u15 15) u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1127,(R (R Z5041 u15 15) u79 79),Z1127,Z1127⟩,⟨Z2083,Z6266,Z2083,Z2083⟩,⟨(R u121 Z2939 121),Z7733,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4326,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1320,Z5395,Z1320,Z1320⟩,⟨Z2295,Z6544,Z2295,Z2295⟩,Z3211⟩,⟨⟨Z599,Z4602,Z599,Z599⟩,⟨(R u32 Z1504 32),(R Z5685 u102 102),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2490,Z7042,Z2490,Z2490⟩,Z3469⟩,⟨⟨(R Z942 u23 23),(R (R Z4952 u15 15) u79 79),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1782,Z5954,Z1782,Z1782⟩,⟨(R u117 Z2750 117),(R Z7443 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3757⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4116 u15 15) u79 79),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u87 Z1179 87),Z5087,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u46 Z2154 46),(R Z6348 u64 64),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2979 121),(R Z7775 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4390,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,(R Z5464 u106 106),Z1358,Z1358⟩,⟨(R u46 Z2354 46),(R Z6628 u64 64),(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3292⟩,⟨⟨(R u78 Z686 78),Z4668,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u78 Z1545 78),Z5737,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2581,Z7128,Z2581,Z2581⟩,Z3531⟩,⟨⟨(R u4 Z989 4),(R (R Z4972 u15 15) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1827 4),(R Z6026 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2783 117),(R Z7467 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1087,(R (R Z5008 u15 15) u79 79),Z1087,Z1087⟩,⟨(R u46 Z1942 46),Z6118,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7588,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4174,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1248 57),Z5171,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2228,Z6430,Z2228,Z2228⟩,(R u124 Z3090 124)⟩,⟨⟨Z523,(R Z4498 u102 102),Z523,Z523⟩,⟨(R u32 Z1395 32),(R Z5547 u106 106),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2424 u15 15),(R Z6805 u64 64),(R Z2424 u15 15),(R Z2424 u15 15)⟩,Z3357⟩,⟨⟨(R u65 Z843 65),Z4720,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1618 32),(R Z5785 u106 106),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2672,Z7228,Z2672,Z2672⟩,Z3619⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4052 u15 15) u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1115,(R (R Z5027 u15 15) u79 79),Z1115,Z1115⟩,⟨(R u104 Z2062 104),Z6198,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u57 Z2927 57),(R Z7666 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z4290,(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨Z1300,(R Z5356 u102 102),Z1300,Z1300⟩,⟨Z2264,(R Z6490 u64 64),Z2264,Z2264⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z564 4),(R Z4568 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1472,(R (R Z5665 u102 102) u106 106),Z1472,Z1472⟩,⟨(R Z2453 u79 79),(R Z6958 u64 64),(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3418⟩,⟨⟨Z901,(R (R Z4938 u15 15) u79 79),Z901,Z901⟩,⟨Z1729,Z5827,Z1729,Z1729⟩,⟨(R u117 Z2737 117),Z7401,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4091 u15 15) u79 79),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u87 Z1160 87),(R (R Z5046 u15 15) u79 79),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u121 Z2121 121),Z6298,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2945 121),(R Z7739 u116 116),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z4342,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1330,Z5406,Z1330,Z1330⟩,⟨Z2334,(R Z6566 u64 64),Z2334,Z2334⟩,(R Z3233 u64 64)⟩,⟨⟨(R u78 Z631 78),Z4622,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1511 32),(R Z5691 u102 102),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u104 Z2500 104),Z7073,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3488⟩,⟨⟨Z958,(R (R Z4957 u15 15) u79 79),Z958,Z958⟩,⟨Z1793,Z5970,Z1793,Z1793⟩,⟨(R u53 Z2754 53),Z7448,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4128,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 Z1196 32),Z5108,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2194,Z6362,Z2194,Z2194⟩,⟨(R u57 Z3012 57),(R Z7790 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4402,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1369,Z5486,Z1369,Z1369⟩,⟨(R u46 Z2362 46),(R Z6650 u64 64),(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3298⟩,⟨⟨(R u78 Z695 78),Z4677,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1554 32),(R Z5755 u106 106),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2605,Z7137,Z2605,Z2605⟩,Z3563⟩,⟨⟨(R u68 Z1004 68),(R (R Z4977 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1838 4),Z6042,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2805 u102 102),Z7503,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3837,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1032 53),(R (R (R Z4994 u15 15) u79 79) u102 102),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1859 68),Z6062,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2817 53),(R Z7520 u116 116),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4141 u102 102),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 Z1209 87),(R Z5131 u102 102),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2210,Z6390,Z2210,Z2210⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7811 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R Z462 u14 14),Z4416,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1375,Z5501,Z1375,Z1375⟩,⟨Z2402,(R Z6702 u116 116),Z2402,Z2402⟩,(R Z3314 u96 96)⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4690,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1592,(R Z5762 u106 106),Z1592,Z1592⟩,⟨Z2613,(R Z7151 u64 64),Z2613,Z2613⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1098,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1098,Z1098⟩,⟨(R u104 Z2004 104),Z6138,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z7642 u64 64),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨Z225,Z4186,Z225,Z225⟩,⟨(R u121 Z1270 121),Z5186,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2235,Z6450,Z2235,Z2235⟩,(R u124 (R Z3100 u116 116) 124)⟩,⟨⟨Z543,Z4517,Z543,Z543⟩,⟨(R u124 Z1429 124),Z5560,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2433,Z6839,Z2433,Z2433⟩,Z3376⟩,⟨⟨Z864,(R (R (R Z4909 u15 15) u79 79) u102 102),Z864,Z864⟩,⟨(R (R u32 Z1630 32) u64 64),Z5796,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R Z2692 u60 60),Z7254,(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4068 u15 15) u79 79),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1120,(R (R Z5032 u15 15) u79 79),Z1120,Z1120⟩,⟨(R u104 Z2076 104),(R Z6226 u116 116),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u121 Z2932 121),(R (R Z7687 u64 64) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4308,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1311,(R Z5380 u106 106),Z1311,Z1311⟩,⟨(R u124 Z2274 124),Z6502,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3199⟩,⟨⟨(R u68 Z581 68),(R Z4586 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1496,(R (R Z5671 u102 102) u106 106),Z1496,Z1496⟩,⟨(R u46 Z2467 46),(R Z7000 u64 64),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3427⟩,⟨⟨Z915,(R (R Z4944 u15 15) u79 79),Z915,Z915⟩,⟨Z1741,Z5849,Z1741,Z1741⟩,⟨(R u117 Z2742 117),Z7425,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4101 u15 15) u79 79),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u87 Z1169 87),(R (R Z5053 u15 15) u79 79),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R Z2131 u106 106),Z6316,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2954 57),Z7751,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4362,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1338,(R Z5421 u106 106),Z1338,Z1338⟩,⟨(R Z2345 u110 110),(R Z6594 u116 116),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3246⟩,⟨⟨Z645,Z4633,Z645,Z645⟩,⟨(R u78 Z1532 78),(R Z5704 u102 102),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7093 u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3498⟩,⟨⟨(R u4 Z976 4),(R (R Z4964 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1813,Z5990,Z1813,Z1813⟩,⟨(R u53 Z2759 53),Z7454,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1059 117),(R (R (R Z4998 u15 15) u79 79) u102 102),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1883 53),Z6090,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2834 117),(R Z7538 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z182 1),Z4154,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u87 Z1218 87),(R Z5150 u106 106),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2219,Z6402,Z2219,Z2219⟩,(R u121 Z3038 121)⟩,⟨⟨(R u78 Z478 78),(R Z4481 u102 102),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1384,(R Z5524 u102 102),Z1384,Z1384⟩,⟨Z2407,Z6719,Z2407,Z2407⟩,Z3337⟩,⟨⟨(R u32 Z778 32),Z4702,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u32 Z1607 32),(R Z5768 u106 106),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2659,(R Z7171 u64 64),Z2659,Z2659⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3902,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1103,(R (R (R Z5019 u15 15) u79 79) u106 106),Z1103,Z1103⟩,⟨(R u104 Z2012 104),(R Z6162 u116 116),(R u104 Z2012 104),(R u104 Z2012 104)⟩,⟨(R u104 Z2901 104),Z7649,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R Z254 u14 14),Z4258,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u121 Z1277 121),Z5326,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2239,Z6460,Z2239,Z2239⟩,(R u124 (R Z3104 u116 116) 124)⟩,⟨⟨(R u4 Z551 4),Z4538,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1441 u96 96),Z5575,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2441,(R Z6900 u64 64),Z2441,Z2441⟩,Z3385⟩,⟨⟨Z888,(R (R Z4914 u15 15) u79 79),Z888,Z888⟩,⟨(R u65 Z1692 65),Z5806,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2725 53),(R Z7277 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3649⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4080 u15 15) u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1124,(R (R Z5037 u15 15) u79 79),Z1124,Z1124⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6246,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u121 Z2936 121),(R Z7704 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4314,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1316,Z5390,Z1316,Z1316⟩,⟨(R u124 Z2285 124),Z6534,(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R Z3207 u110 110)⟩,⟨⟨(R u68 Z589 68),Z4590,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1500,(R Z5681 u102 102),Z1500,Z1500⟩,⟨Z2487,(R Z7035 u64 64),Z2487,Z2487⟩,Z3443⟩,⟨⟨(R Z938 u23 23),(R (R Z4948 u15 15) u79 79),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5862,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u117 Z2747 117),Z7434,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3743⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4108 u15 15) u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u87 Z1176 87),(R Z5078 u106 106),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u46 Z2147 46),Z6338,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7767 u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4374 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1346,(R Z5449 u102 102),Z1346,Z1346⟩,⟨(R u46 Z2350 46),Z6618,(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3260⟩,⟨⟨(R u78 Z681 78),Z4650,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u78 Z1536 78),Z5724,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2560,Z7115,Z2560,Z2560⟩,Z3527⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1817,Z6010,Z1817,Z1817⟩,⟨(R u53 Z2763 53),(R Z7460 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3874,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1067 117),(R (R Z5003 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1914 117),Z6102,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2844 117),(R Z7576 u116 116),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4166,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1235,Z5165,Z1235,Z1235⟩,⟨Z2224,Z6414,Z2224,Z2224⟩,(R u124 Z3084 124)⟩,⟨⟨(R Z515 u15 15),(R Z4490 u102 102),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1391,(R Z5542 u106 106),Z1391,Z1391⟩,⟨Z2415,Z6790,Z2415,Z2415⟩,Z3352⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4713,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u32 Z1612 32),(R Z5777 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2665,Z7197,Z2665,Z2665⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3935 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1110,(R (R Z5023 u15 15) u79 79),Z1110,Z1110⟩,⟨Z2022,Z6182,Z2022,Z2022⟩,⟨(R u57 Z2918 57),Z7657,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z277 u102 102),(R Z4273 u106 106),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1288,Z5339,Z1288,Z1288⟩,⟨Z2243,Z6482,Z2243,Z2243⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z560 4),(R Z4564 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1469,(R Z5655 u102 102),Z1469,Z1469⟩,⟨(R Z2450 u79 79),Z6936,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3413⟩,⟨⟨Z895,(R (R Z4919 u15 15) u79 79),Z895,Z895⟩,⟨(R u65 Z1703 65),Z5822,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2732 53),(R Z7361 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4088 u15 15) u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1128,(R (R Z5042 u15 15) u79 79),Z1128,Z1128⟩,⟨(R u57 Z2086 57),Z6274,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2942 121),Z7734,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R Z4329 u106 106),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1325,Z5396,Z1325,Z1325⟩,⟨(R u46 Z2299 46),Z6550,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3230⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4605,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1505,(R Z5686 u102 102),Z1505,Z1505⟩,⟨(R u104 Z2497 104),Z7044,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3470⟩,⟨⟨(R u87 Z944 87),(R (R (R Z4954 u15 15) u79 79) u102 102),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1787,Z5958,Z1787,Z1787⟩,⟨(R u117 Z2751 117),Z7444,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4118 u15 15) u79 79),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u87 Z1180 87),(R Z5090 u102 102),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u46 Z2155 46),Z6350,(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨(R u121 Z2981 121),(R Z7780 u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4397,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1363,(R Z5468 u106 106),Z1363,Z1363⟩,⟨(R u46 Z2356 46),Z6634,(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3293⟩,⟨⟨(R u78 Z689 78),Z4670,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u78 Z1546 78),Z5738,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2582,Z7129,Z2582,Z2582⟩,Z3533⟩,⟨⟨(R u4 Z990 4),(R (R Z4973 u15 15) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1828 4),Z6030,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2784 117),Z7480,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1088,(R (R Z5010 u15 15) u79 79),Z1088,Z1088⟩,⟨(R Z1947 u40 40),Z6122,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7596 u64 64),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4182,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1253 57),Z5176,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2230,Z6438,Z2230,Z2230⟩,(R u124 Z3091 124)⟩,⟨⟨Z529,(R Z4506 u102 102),Z529,Z529⟩,⟨(R u32 Z1400 32),(R Z5549 u106 106),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2428,Z6819,Z2428,Z2428⟩,Z3359⟩,⟨⟨(R u65 Z845 65),Z4730,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1620 32),(R Z5788 u106 106),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2678,(R Z7237 u64 64),Z2678,Z2678⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4058 u15 15) u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1116,(R (R Z5028 u15 15) u79 79),Z1116,Z1116⟩,⟨(R u104 Z2064 104),Z6202,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u57 Z2928 57),(R Z7672 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u87 Z323 87),Z4291,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1302,(R Z5359 u102 102),Z1302,Z1302⟩,⟨(R Z2266 u60 60),(R Z6491 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z566 4),(R Z4573 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1476,(R (R Z5666 u102 102) u106 106),Z1476,Z1476⟩,⟨Z2454,(R Z6970 u64 64),Z2454,Z2454⟩,Z3420⟩,⟨⟨Z908,(R (R (R Z4940 u15 15) u79 79) u102 102),Z908,Z908⟩,⟨Z1734,Z5831,Z1734,Z1734⟩,⟨(R u117 Z2738 117),Z7402,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4092 u15 15) u79 79),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u87 Z1161 87),(R (R Z5047 u15 15) u79 79),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u121 Z2123 121),Z6302,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2946,(R Z7740 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z377 68),Z4345,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1331,Z5407,Z1331,Z1331⟩,⟨Z2336,(R Z6568 u64 64),Z2336,Z2336⟩,(R Z3234 u64 64)⟩,⟨⟨(R u78 Z632 78),Z4624,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1513 32),(R Z5692 u102 102),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2503 u110 110),Z7074,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3489⟩,⟨⟨(R u87 Z961 87),(R (R Z4958 u15 15) u79 79),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1794,Z5974,Z1794,Z1794⟩,⟨(R u53 Z2755 53),Z7450,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4130,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u32 Z1197 32),Z5109,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2196,Z6366,Z2196,Z2196⟩,⟨(R u57 Z3013 57),(R Z7795 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4404,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1370,Z5487,Z1370,Z1370⟩,⟨(R u46 Z2365 46),(R Z6652 u64 64),(R u46 Z2365 46),(R u46 Z2365 46)⟩,(R u124 Z3301 124)⟩,⟨⟨(R u78 Z699 78),Z4678,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1557 32),(R Z5756 u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2607 u116 116),Z7140,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3566⟩,⟨⟨(R u68 Z1008 68),(R (R Z4978 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1848 68),Z6046,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2806,Z7504,Z2806,Z2806⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3839,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R (R Z4995 u15 15) u79 79) u102 102),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z6070,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u53 Z2818 53),Z7522,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z175,(R Z4142 u102 102),Z175,Z175⟩,⟨(R u87 Z1211 87),(R Z5133 u102 102),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2212,(R Z6394 u116 116),Z2212,Z2212⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7816 u64 64),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨Z464,Z4420,Z464,Z464⟩,⟨Z1377,Z5502,Z1377,Z1377⟩,⟨Z2403,(R (R Z6710 u64 64) u116 116),Z2403,Z2403⟩,Z3317⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4691,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u87 Z1594 87),(R Z5764 u106 106),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2623,(R Z7157 u64 64),Z2623,Z2623⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3883,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1100,(R (R (R Z5015 u15 15) u79 79) u106 106),Z1100,Z1100⟩,⟨(R u104 Z2007 104),Z6142,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 Z2893 104),Z7643,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z228,Z4188,Z228,Z228⟩,⟨(R u121 Z1271 121),Z5189,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2236,Z6454,Z2236,Z2236⟩,(R u124 Z3101 124)⟩,⟨⟨(R Z544 u79 79),Z4522,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u124 Z1430 124),Z5562,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2435,(R Z6847 u64 64),Z2435,Z2435⟩,Z3378⟩,⟨⟨Z882,(R (R (R Z4911 u15 15) u79 79) u106 106),Z882,Z882⟩,⟨Z1659,Z5798,Z1659,Z1659⟩,⟨(R u53 Z2721 53),(R Z7256 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4074 u15 15) u79 79) u102 102),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1121,(R (R Z5034 u15 15) u79 79),Z1121,Z1121⟩,⟨(R u104 (R Z2077 u102 102) 104),Z6234,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u121 Z2933 121),Z7688,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4310,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1313,(R Z5381 u106 106),Z1313,Z1313⟩,⟨Z2275,Z6506,Z2275,Z2275⟩,Z3202⟩,⟨⟨(R u68 Z583 68),(R Z4587 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1497,(R Z5673 u102 102),Z1497,Z1497⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z7015 u64 64),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3428⟩,⟨⟨Z916,(R (R Z4945 u15 15) u79 79),Z916,Z916⟩,⟨(R (R Z1760 u102 102) u106 106),Z5855,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u117 Z2743 117),Z7429,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4102 u15 15) u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 Z1172 87),(R (R Z5056 u15 15) u79 79),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u46 Z2141 46),Z6318,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u57 Z2955 57),(R Z7753 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4366,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1339,Z5429,Z1339,Z1339⟩,⟨(R Z2346 u110 110),(R Z6598 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3247⟩,⟨⟨(R Z651 u79 79),Z4634,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1533,(R Z5713 u106 106),Z1533,Z1533⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7094 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3500⟩,⟨⟨(R u4 Z978 4),(R (R Z4965 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1814,Z5994,Z1814,Z1814⟩,⟨(R u53 Z2760 53),Z7456,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3866,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R (R Z5000 u15 15) u79 79) u102 102),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u53 Z1887 53),(R Z6094 u116 116),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2835 117),(R Z7545 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4157,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1221,(R Z5153 u106 106),Z1221,Z1221⟩,⟨Z2220,Z6406,Z2220,Z2220⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z490 u106 106),(R Z4483 u102 102),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1387,(R Z5525 u102 102),Z1387,Z1387⟩,⟨Z2409,Z6781,Z2409,Z2409⟩,Z3339⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4704,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u32 Z1608 32),(R Z5770 u106 106),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R Z2660 u116 116),Z7191,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3910,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1104,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1104,Z1104⟩,⟨(R u104 Z2013 104),(R Z6166 u64 64),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u104 Z2905 104),(R Z7650 u116 116),(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R u78 Z256 78),Z4260,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u121 Z1279 121),(R Z5330 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2240,Z6462,Z2240,Z2240⟩,Z3105⟩,⟨⟨(R u4 Z554 4),Z4546,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1447,Z5576,Z1447,Z1447⟩,⟨Z2444,Z6910,Z2444,Z2444⟩,Z3386⟩,⟨⟨Z890,(R (R Z4915 u15 15) u79 79),Z890,Z890⟩,⟨(R u65 Z1694 65),Z5817,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2726 53),Z7298,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1125,(R (R Z5038 u15 15) u79 79),Z1125,Z1125⟩,⟨(R u104 Z2081 104),Z6250,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u121 Z2937 121),(R Z7710 u116 116),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4321 u102 102),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1317,Z5391,Z1317,Z1317⟩,⟨(R u124 Z2287 124),Z6536,(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R Z3208 u110 110)⟩,⟨⟨(R u68 Z590 68),Z4594,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1501 32),(R Z5682 u102 102),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u104 Z2488 104),(R (R Z7036 u64 64) u116 116),(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3445⟩,⟨⟨(R Z940 u23 23),(R (R Z4950 u15 15) u79 79),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5868,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u117 Z2748 117),Z7435,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3749⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4113 u15 15) u79 79),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u87 Z1177 87),Z5080,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u46 Z2149 46),(R Z6342 u116 116),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z7768 u64 64) u116 116),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4381 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1347,(R Z5450 u102 102),Z1347,Z1347⟩,⟨(R u46 Z2351 46),(R Z6622 u116 116),(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3263⟩,⟨⟨(R u78 Z683 78),Z4652,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u78 Z1543 78),Z5725,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2576,(R Z7117 u64 64),Z2576,Z2576⟩,Z3528⟩,⟨⟨(R u4 Z986 4),(R (R Z4970 u15 15) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1818,Z6018,Z1818,Z1818⟩,⟨(R u117 Z2780 117),Z7463,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1069 117),(R (R Z5004 u15 15) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1917 117),Z6110,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7577 u64 64),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4170,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1239 57),Z5168,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2225,Z6418,Z2225,Z2225⟩,(R u124 Z3085 124)⟩,⟨⟨Z517,(R Z4494 u102 102),Z517,Z517⟩,⟨Z1393,(R Z5544 u106 106),Z1393,Z1393⟩,⟨Z2418,(R Z6792 u64 64),Z2418,Z2418⟩,Z3353⟩,⟨⟨(R u1 Z814 1),Z4714,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1614 32),(R Z5778 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2667,Z7215,Z2667,Z2667⟩,Z3614⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3958,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1113,(R (R Z5024 u15 15) u79 79),Z1113,Z1113⟩,⟨Z2029,Z6186,Z2029,Z2029⟩,⟨(R u57 Z2920 57),(R Z7658 u116 116),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R Z4275 u106 106),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨Z1290,(R (R Z5353 u102 102) u106 106),Z1290,Z1290⟩,⟨Z2247,(R Z6486 u116 116),Z2247,Z2247⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z561 4),(R Z4565 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1470,(R (R Z5663 u102 102) u106 106),Z1470,Z1470⟩,⟨(R Z2451 u79 79),Z6937,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3415⟩,⟨⟨Z897,(R (R Z4920 u15 15) u79 79),Z897,Z897⟩,⟨Z1706,Z5823,Z1706,Z1706⟩,⟨(R u53 Z2735 53),(R Z7369 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3713⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4089 u15 15) u79 79),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u87 Z1156 87),(R (R Z5043 u15 15) u79 79),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R u57 Z2089 57),(R Z6286 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2943 121),Z7736,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4334,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1326,Z5402,Z1326,Z1326⟩,⟨Z2321,(R Z6562 u116 116),Z2321,Z2321⟩,Z3231⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4606,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1507,(R Z5687 u102 102),Z1507,Z1507⟩,⟨(R u104 Z2498 104),Z7048,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3471⟩,⟨⟨(R u87 Z954 87),(R (R Z4955 u15 15) u79 79),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1788,Z5962,Z1788,Z1788⟩,⟨(R u117 Z2752 117),Z7445,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4120 u15 15) u79 79),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 Z1181 87),Z5101,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2160,Z6354,Z2160,Z2160⟩,⟨(R u57 Z3010 57),Z7788,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4398,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1364,(R Z5472 u106 106),Z1364,Z1364⟩,⟨(R u46 Z2359 46),Z6642,(R u46 Z2359 46),(R u46 Z2359 46)⟩,(R u124 Z3295 124)⟩,⟨⟨(R u78 Z690 78),Z4674,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1548 u96 96),Z5742,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2583,Z7132,Z2583,Z2583⟩,Z3534⟩,⟨⟨(R u68 Z999 68),(R (R Z4974 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1833 4),Z6034,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2786 117),Z7501,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1090,(R (R Z5011 u15 15) u79 79),Z1090,Z1090⟩,⟨Z1977,Z6126,Z1977,Z1977⟩,⟨Z2859,Z7633,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z214 65),Z4183,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1254 57),Z5177,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2232,(R Z6442 u116 116),Z2232,Z2232⟩,(R u124 Z3094 124)⟩,⟨⟨Z535,(R Z4508 u102 102),Z535,Z535⟩,⟨(R Z1418 u60 60),(R Z5550 u106 106),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2429,Z6820,Z2429,Z2429⟩,Z3372⟩,⟨⟨(R u65 Z851 65),Z4732,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1623 32),Z5789,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2679,Z7248,Z2679,Z2679⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4060 u15 15) u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1117,(R (R Z5029 u15 15) u79 79),Z1117,Z1117⟩,⟨(R u104 Z2065 104),Z6206,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u57 Z2929 57),Z7679,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z329 u79 79),Z4294,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1305,(R Z5373 u106 106),Z1305,Z1305⟩,⟨(R Z2267 u60 60),(R Z6492 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z574 68),(R Z4583 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1479,(R (R Z5667 u102 102) u106 106),Z1479,Z1479⟩,⟨(R u46 Z2455 46),(R Z6981 u64 64),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3422⟩,⟨⟨Z911,(R (R Z4941 u15 15) u79 79),Z911,Z911⟩,⟨Z1735,Z5834,Z1735,Z1735⟩,⟨(R u117 Z2739 117),Z7414,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4094 u15 15) u79 79),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u87 Z1163 87),(R (R Z5049 u15 15) u79 79),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u121 Z2125 121),Z6306,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2951 57),Z7743,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z4346,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1335,Z5411,Z1335,Z1335⟩,⟨Z2339,Z6570,Z2339,Z2339⟩,(R Z3235 u64 64)⟩,⟨⟨(R u78 Z633 78),Z4625,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1515 32),(R Z5694 u102 102),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2507,Z7077,Z2507,Z2507⟩,Z3493⟩,⟨⟨Z967,(R (R Z4960 u15 15) u79 79),Z967,Z967⟩,⟨Z1803,Z5978,Z1803,Z1803⟩,⟨(R u53 Z2756 53),(R Z7451 u116 116),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4133,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u32 Z1200 32),Z5114,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2198,Z6370,Z2198,Z2198⟩,⟨(R u57 Z3015 57),(R (R Z7796 u64 64) u116 116),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z436,Z4405,Z436,Z436⟩,⟨Z1372,Z5493,Z1372,Z1372⟩,⟨(R u46 (R Z2370 u14 14) 46),Z6678,(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,(R u124 Z3302 124)⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4686,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u32 Z1560 32),(R Z5759 u106 106),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2608 u116 116),(R Z7143 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3568⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z4991 u15 15) u79 79) u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u104 (R u68 Z1851 68) 104),Z6050,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u53 Z2807 53),(R Z7510 u116 116),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3841,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u117 Z1056 117),(R (R (R Z4996 u15 15) u79 79) u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1874 53),Z6074,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2820 53),Z7528,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4149 u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1212 87),(R Z5134 u102 102),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2216,(R Z6398 u64 64),Z2216,Z2216⟩,⟨(R u121 Z3036 121),(R Z7826 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4473 u102 102) u106 106),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1378,Z5505,Z1378,Z1378⟩,⟨Z2404,(R (R Z6712 u64 64) u116 116),Z2404,Z2404⟩,Z3321⟩,⟨⟨Z758,Z4692,Z758,Z758⟩,⟨(R u87 Z1597 87),(R Z5766 u106 106),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2634,(R Z7165 u116 116),Z2634,Z2634⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3884,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1101,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1101,Z1101⟩,⟨(R u104 Z2008 104),Z6150,(R u104 Z2008 104),(R u104 Z2008 104)⟩,⟨(R u104 Z2895 104),Z7644,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R Z249 u14 14),Z4254,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u121 Z1274 121),Z5192,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2237,Z6456,Z2237,Z2237⟩,(R u124 (R Z3102 u116 116) 124)⟩,⟨⟨Z546,Z4529,Z546,Z546⟩,⟨(R u124 Z1435 124),Z5565,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2438,(R Z6855 u64 64),Z2438,Z2438⟩,Z3382⟩,⟨⟨Z885,(R (R Z4912 u15 15) u79 79),Z885,Z885⟩,⟨(R u1 Z1663 1),Z5801,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2722 53),(R Z7263 u116 116),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4076 u15 15) u79 79) u102 102),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1122,(R (R Z5035 u15 15) u79 79),Z1122,Z1122⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6238,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u121 Z2934 121),Z7692,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4311,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1314,Z5382,Z1314,Z1314⟩,⟨(R u124 Z2276 124),(R Z6526 u116 116),(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u68 Z586 68),(R Z4588 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1498,(R Z5675 u102 102),Z1498,Z1498⟩,⟨(R u104 Z2485 104),(R Z7021 u64 64),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3430⟩,⟨⟨Z917,(R (R Z4946 u15 15) u79 79),Z917,Z917⟩,⟨(R Z1761 u102 102),Z5856,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u117 Z2744 117),(R Z7432 u116 116),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4104 u15 15) u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u87 Z1173 87),Z5074,(R u87 Z1173 87),(R u87 Z1173 87)⟩,⟨(R u46 Z2143 46),Z6322,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u57 Z2956 57),Z7760,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4368,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1340,Z5430,Z1340,Z1340⟩,⟨Z2347,Z6602,Z2347,Z2347⟩,Z3258⟩,⟨⟨(R u78 Z679 78),Z4642,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u78 Z1534 78),Z5717,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7108,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3501⟩,⟨⟨(R u4 Z980 4),(R (R (R Z4967 u15 15) u79 79) u102 102),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1815,Z5998,Z1815,Z1815⟩,⟨(R u53 Z2761 53),Z7458,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3868,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R (R Z5001 u15 15) u79 79) u102 102),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u117 Z1911 117),(R Z6098 u64 64),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7567,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u1 Z192 1),Z4158,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1224,(R Z5155 u106 106),Z1224,Z1224⟩,⟨Z2221,Z6410,Z2221,Z2221⟩,(R u121 Z3040 121)⟩,⟨⟨Z493,(R Z4488 u102 102),Z493,Z493⟩,⟨Z1389,(R Z5528 u102 102),Z1389,Z1389⟩,⟨Z2412,Z6783,Z2412,Z2412⟩,Z3341⟩,⟨⟨(R u78 Z797 78),Z4707,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u32 Z1609 32),(R Z5772 u106 106),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R Z2661 u116 116),Z7192,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3926 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,(R (R Z5021 u15 15) u79 79),Z1105,Z1105⟩,⟨Z2016,Z6174,Z2016,Z2016⟩,⟨(R Z2907 u116 116),(R Z7651 u64 64),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4265 u102 102),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u121 Z1280 121),Z5332,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2241,Z6466,Z2241,Z2241⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z555 4),(R Z4557 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1450,Z5583,Z1450,Z1450⟩,⟨Z2448,(R Z6916 u64 64),Z2448,Z2448⟩,Z3390⟩,⟨⟨Z892,(R (R Z4916 u15 15) u79 79),Z892,Z892⟩,⟨(R u65 Z1698 65),Z5819,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2728 53),(R Z7342 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1126,(R (R Z5040 u15 15) u79 79),Z1126,Z1126⟩,⟨(R u104 (R Z2082 u102 102) 104),Z6262,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u121 Z2938 121),Z7724,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4322 u102 102),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1319,Z5393,Z1319,Z1319⟩,⟨(R Z2290 u106 106),Z6538,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u68 Z592 68),Z4600,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1502 32),(R Z5683 u102 102),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u104 Z2489 104),Z7038,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3446⟩,⟨⟨Z941,(R (R Z4951 u15 15) u79 79),Z941,Z941⟩,⟨Z1765,(R Z5947 u116 116),Z1765,Z1765⟩,⟨(R u117 Z2749 117),(R Z7442 u116 116),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4114 u15 15) u79 79),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u87 Z1178 87),Z5086,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2151,(R Z6346 u64 64),Z2151,Z2151⟩,⟨(R u121 Z2977 121),Z7771,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4386,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1349,(R Z5453 u102 102),Z1349,Z1349⟩,⟨(R u46 Z2353 46),(R Z6626 u64 64),(R u46 Z2353 46),(R u46 Z2353 46)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u78 Z684 78),Z4666,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1544,Z5731,Z1544,Z1544⟩,⟨Z2580,(R Z7126 u116 116),Z2580,Z2580⟩,Z3530⟩,⟨⟨(R u4 Z987 4),(R (R Z4971 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1822 4),(R Z6022 u116 116),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2781 117),Z7465,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3876,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1076,(R (R Z5005 u15 15) u79 79),Z1076,Z1076⟩,⟨(R Z1919 u102 102),Z6114,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u117 Z2846 117),(R Z7586 u116 116),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4173,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1242 57),Z5170,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2226,Z6422,Z2226,Z2226⟩,(R u124 Z3088 124)⟩,⟨⟨(R Z518 u15 15),(R Z4497 u102 102),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1394,(R Z5545 u106 106),Z1394,Z1394⟩,⟨(R Z2423 u15 15),Z6797,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3355⟩,⟨⟨(R u65 Z840 65),Z4718,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1617 32),(R Z5782 u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2669,Z7220,Z2669,Z2669⟩,Z3615⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4050 u15 15) u79 79),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1114,(R (R Z5025 u15 15) u79 79),Z1114,Z1114⟩,⟨(R u104 Z2061 104),Z6194,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u57 Z2922 57),(R Z7659 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z303 u15 15),Z4289,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1299,(R Z5355 u102 102),Z1299,Z1299⟩,⟨Z2253,(R Z6489 u64 64),Z2253,Z2253⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z563 4),(R Z4567 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1471,(R (R Z5664 u102 102) u106 106),Z1471,Z1471⟩,⟨(R Z2452 u79 79),(R Z6945 u64 64),(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3417⟩,⟨⟨Z899,(R (R Z4937 u15 15) u79 79),Z899,Z899⟩,⟨Z1712,Z5824,Z1712,Z1712⟩,⟨(R u53 Z2736 53),Z7399,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4090 u15 15) u79 79),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u87 Z1157 87),(R (R Z5045 u15 15) u79 79),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u57 Z2095 57),Z6294,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2944 121),Z7738,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4338,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1328,Z5403,Z1328,Z1328⟩,⟨Z2332,(R Z6564 u116 116),Z2332,Z2332⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4614,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1509,(R Z5689 u102 102),Z1509,Z1509⟩,⟨Z2499,Z7071,Z2499,Z2499⟩,Z3472⟩,⟨⟨(R u87 Z956 87),(R (R (R Z4956 u15 15) u79 79) u106 106),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1789,Z5966,Z1789,Z1789⟩,⟨Z2753,Z7446,Z2753,Z2753⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4126,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1182,(R Z5105 u106 106),Z1182,Z1182⟩,⟨Z2189,Z6358,Z2189,Z2189⟩,⟨(R u57 Z3011 57),(R Z7789 u116 116),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4400,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1368,Z5476,Z1368,Z1368⟩,⟨(R u46 Z2360 46),(R Z6646 u116 116),(R u46 Z2360 46),(R u46 Z2360 46)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u78 Z692 78),Z4676,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1553,(R Z5753 u106 106),Z1553,Z1553⟩,⟨Z2585,(R Z7136 u64 64),Z2585,Z2585⟩,Z3550⟩,⟨⟨(R u68 Z1002 68),(R (R Z4975 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1834 4),Z6038,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2788 117),Z7502,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1093,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1093,Z1093⟩,⟨Z1995,Z6130,Z1995,Z1995⟩,⟨(R (R Z2880 u40 40) u64 64),Z7634,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z218 65),Z4184,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1265 121),Z5181,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2233,(R Z6446 u64 64),Z2233,Z2233⟩,(R u124 Z3097 124)⟩,⟨⟨(R Z540 u79 79),(R Z4509 u102 102),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1423,Z5551,Z1423,Z1423⟩,⟨Z2430,Z6821,Z2430,Z2430⟩,Z3373⟩,⟨⟨(R u65 Z854 65),(R (R Z4905 u15 15) u79 79),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5794,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R Z2690 u60 60),Z7250,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4062 u15 15) u79 79),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1118,(R (R Z5030 u15 15) u79 79),Z1118,Z1118⟩,⟨(R u104 Z2066 104),Z6214,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u121 Z2930 121),(R Z7681 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z334,Z4298,Z334,Z334⟩,⟨Z1309,(R Z5376 u106 106),Z1309,Z1309⟩,⟨(R Z2268 u60 60),Z6494,(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3158⟩,⟨⟨(R u68 Z577 68),(R Z4584 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1490,(R (R Z5668 u102 102) u106 106),Z1490,Z1490⟩,⟨(R u46 Z2458 46),(R Z6991 u64 64),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3424⟩,⟨⟨Z913,(R (R (R Z4942 u15 15) u79 79) u106 106),Z913,Z913⟩,⟨Z1736,Z5842,Z1736,Z1736⟩,⟨(R u117 Z2740 117),Z7423,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4096 u15 15) u79 79),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u87 Z1164 87),(R (R Z5050 u15 15) u79 79),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u121 Z2126 121),Z6310,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2952 57),(R Z7747 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z4350,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1336,Z5414,Z1336,Z1336⟩,⟨(R Z2342 u110 110),Z6574,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3237⟩,⟨⟨(R u78 Z634 78),Z4626,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1518,(R Z5696 u102 102),Z1518,Z1518⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7083,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3495⟩,⟨⟨Z970,(R (R Z4961 u15 15) u79 79),Z970,Z970⟩,⟨Z1805,Z5982,Z1805,Z1805⟩,⟨(R u53 Z2757 53),(R Z7452 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4134,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u32 Z1202 32),(R (R Z5128 u102 102) u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2200,Z6374,Z2200,Z2200⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7801 u116 116),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z440,Z4406,Z440,Z440⟩,⟨Z1373,Z5494,Z1373,Z1373⟩,⟨(R u46 (R Z2371 u14 14) 46),(R Z6682 u116 116),(R u46 (R Z2371 u14 14) 46),(R u46 (R Z2371 u14 14) 46)⟩,Z3304⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4688,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1566,(R Z5760 u106 106),Z1566,Z1566⟩,⟨(R Z2610 u116 116),(R Z7144 u64 64),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3570⟩,⟨⟨(R u68 Z1013 68),(R (R (R (R Z4992 u15 15) u79 79) u102 102) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1853 68),Z6054,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2808 53),(R Z7511 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27163 ok27163)
