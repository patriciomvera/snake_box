import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s35062 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391821) (lf 6125057707475405668378) (lf 90117)) (node (lf 8191210140077751713934) (lf 8412553054010376405022) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 51132458639373) (lf 7822347331036307374138) (lf 51132458639373) (lf 51132458639373)) (node (lf 65427989127207) (lf 999902478013808700) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 1155085) (lf 3473779) (lf 6494001601647080685604) (lf 1155085)) (node (lf 33538393350181) (lf 94565516623916) (lf 33538393350181) (lf 33538393350181)) (node (lf 5704933443) (lf 9371909873022863589454) (lf 5704933443) (lf 5704933443)) (node (lf 16980484269) (lf 6936768482219049484300) (lf 16980484269) (lf 16980484269))) (node (node (lf 7748434236364146507923) (lf 918836587491065914) (lf 8560280138883256778800) (lf 7748434236364146507923)) (node (lf 94905178115550791936065562) (lf 981886979388424238) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1777753) (lf 1022413881831981068) (lf 1777753) (lf 1777753)) (node (lf 2056411) (lf 7305703364793423233038) (lf 2056411) (lf 2056411))) (node (node (lf 10805747853) (lf 1035953267681312868) (lf 10805747853) (lf 10805747853)) (node (lf 55531042086981) (lf 1035944469373550644) (lf 55531042086981) (lf 55531042086981)) (node (lf 52232909938719) (lf 1022438072027676698) (lf 52232909938719) (lf 52232909938719)) (node (lf 3277079) (lf 6493947550754970746902) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3359063) (lf 8560289133987883630618) (lf 1335443)) (node (lf 8338730055520019054755) (lf 954849989938020382) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8707854109071898132676) (lf 963872582355566650) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 108807456308923179341512744) (lf 1022431477910601798) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 43433863553039) (lf 3383707) (lf 7969876235535350530084) (lf 43433863553039)) (node (lf 8707709976289488437388) (lf 8486421102795223040044) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 46734814781461) (lf 981901274516242516) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114718415) (lf 5903624714399380570126) (lf 17114718415) (lf 17114718415))) (node (node (lf 84023517546404981246148614) (lf 1135009369739460666) (lf 8560181067388035842110) (lf 84023517546404981246148614)) (node (lf 68723570810925) (lf 116555749425198) (lf 68723570810925) (lf 68723570810925)) (node (lf 104576584825607806998102042) (lf 1022408384407977998) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8523604031) (lf 7674728318260832927758) (lf 8523604031) (lf 8523604031))) (node (node (lf 1302559) (lf 138547525812336) (lf 1302559) (lf 1302559)) (node (lf 56630687899719) (lf 126451354222644) (lf 56630687899719) (lf 56630687899719)) (node (lf 140202699514015) (lf 1022439171941974048) (lf 140202699514015) (lf 140202699514015)) (node (lf 3195173) (lf 8560009908611962896406) (lf 3195173) (lf 3195173)))) (node (node (node (lf 319495) (lf 3318163) (lf 7231916398394055458848) (lf 319495)) (node (lf 30239724199971) (lf 9298194927933650157598) (lf 30239724199971) (lf 30239724199971)) (node (lf 114912858300615) (lf 1144016568390123578) (lf 114912858300615) (lf 114912858300615)) (node (lf 614443) (lf 5903597691702104670220) (lf 614443) (lf 614443))) (node (node (lf 3288473615) (lf 1134993976576671774) (lf 8191201136722760400934) (lf 3288473615)) (node (lf 11215841098488869093392) (lf 8412679162496524402732) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510330671253) (lf 9298194958719975735382) (lf 121510330671253) (lf 121510330671253)) (node (lf 974931) (lf 5903651735997144842254) (lf 974931) (lf 974931))) (node (node (lf 50031738740763) (lf 1035941173053407310) (lf 8191345269503022563398) (lf 50031738740763)) (node (lf 69823216705583) (lf 138546787516462) (lf 69823216705583) (lf 69823216705583)) (node (lf 51133398294605) (lf 1022405086275698708) (lf 51133398294605) (lf 51133398294605)) (node (lf 3326211) (lf 8559964871516177481748) (lf 3326211) (lf 3326211))) (node (node (lf 34636696838159) (lf 8486276979910565527582) (lf 34636696838159) (lf 34636696838159)) (node (lf 1035945575865442438) (lf 1035940071326974006) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 6241853521) (lf 1022424878693253158) (lf 6241853521) (lf 6241853521)) (node (lf 3522863) (lf 8191147084731138834454) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1187975) (lf 3342697) (lf 8191210140623480274976) (lf 1187975)) (node (lf 7046832169) (lf 837764092583641132) (lf 7046832169) (lf 7046832169)) (node (lf 5436465229) (lf 9298140910026889052236) (lf 5436465229) (lf 5436465229)) (node (lf 9224444023323630321834) (lf 8559964867118130970636) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14027071633) (lf 139647037456430) (lf 8117414165925346115632) (lf 14027071633)) (node (lf 64324987297813) (lf 9372080991117006307372) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151126) (lf 9371981942711529554020) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852433461) (lf 8117288046444081840142) (lf 7852433461) (lf 7852433461))) (node (node (lf 102815008776331) (lf 1035945570965700694) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819243169) (lf 1026922976333217844) (lf 12819243169) (lf 12819243169)) (node (lf 16980353237) (lf 1022408384944848918) (lf 16980353237) (lf 16980353237)) (node (lf 3326221) (lf 8191147083631627206676) (lf 3326221) (lf 3326221))) (node (node (lf 122608365609119) (lf 918821190502875166) (lf 122608365609119) (lf 122608365609119)) (node (lf 6107521091) (lf 125351842578486) (lf 6107521091) (lf 6107521091)) (node (lf 1859779) (lf 1022435874480783408) (lf 1859779) (lf 1859779)) (node (lf 3506491) (lf 8117504223624242528278) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 7010555466210603302938) (lf 77978150488493595035746308)) (node (lf 10805829777) (lf 9371783745845017919518) (lf 10805829777) (lf 10805829777)) (node (lf 100344827939107644646129676) (lf 927843785336537146) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 108203214782563297027211302) (lf 1022424880303865918) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9887797121270329483268) (lf 3342711) (lf 7674638258362913259556) (lf 9887797121270329483268)) (node (lf 59926403915789) (lf 7822257251347178405932) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107586579) (lf 1026933972255146062) (lf 6107586579) (lf 6107586579)) (node (lf 7584211047) (lf 8117360102938608271372) (lf 7584211047) (lf 7584211047))) (node (node (lf 10182836929063844724740) (lf 954865384510095418) (lf 8191210156016643063868) (lf 10182836929063844724740)) (node (lf 105015911276715) (lf 1144016568389681198) (lf 105015911276715) (lf 105015911276715)) (node (lf 12691760790363645214744) (lf 1022424876948422668) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 8389566525) (lf 8560081961807954444302) (lf 8389566525) (lf 8389566525))) (node (node (lf 14832377997) (lf 1135032459483644004) (lf 14832377997) (lf 14832377997)) (node (lf 97926681115943859833552900) (lf 981902372551442484) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 69825364418639) (lf 1022413883174158368) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277083) (lf 7969687076654419230742) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1089541) (lf 3490135) (lf 7305649331493499338784) (lf 1089541)) (node (lf 55528894341157) (lf 963857189192777758) (lf 55528894341157) (lf 55528894341157)) (node (lf 8707854107422429315212) (lf 8486484160886587736122) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15638257893) (lf 1044959921408114758) (lf 15638257893) (lf 15638257893))) (node (node (lf 81605370723237347941498886) (lf 3506559) (lf 8117504231320823922724) (lf 81605370723237347941498886)) (node (lf 34637904994319) (lf 7822347323339725979692) (lf 34637904994319) (lf 34637904994319)) (node (lf 51132995510293) (lf 9371972926716181774420) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129856913457) (lf 8559955861018387841038) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117657878806662) (lf 1035940071326973957) (lf 8560226103384309628990) (lf 117657878806662)) (node (lf 12685107373) (lf 1135024762163740718) (lf 12685107373) (lf 12685107373)) (node (lf 121510733439131) (lf 1022420479036063758) (lf 121510733439131) (lf 121510733439131)) (node (lf 140204511707326) (lf 8191246159524894654478) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 52229017165851) (lf 1144052852743716988) (lf 52229017165851) (lf 52229017165851)) (node (lf 98530627489893313900199942) (lf 1144052852273938484) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1144036915530023070) (lf 846766896543399972) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3211559) (lf 7010501420816051503126) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1368199) (lf 3424613) (lf 8560081971703559094304) (lf 1368199)) (node (lf 88859811120682653817520134) (lf 94561490026540) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131406606508239) (lf 9298086866831360507980) (lf 131406606508239) (lf 131406606508239)) (node (lf 2056429) (lf 7674485122781442850828) (lf 2056429) (lf 2056429))) (node (node (lf 5435957261) (lf 1035922479140667397) (lf 8117423167627042734118) (lf 5435957261)) (node (lf 11879678096) (lf 981879284283686956) (lf 11879678096) (lf 11879678096)) (node (lf 990909030104334484) (lf 8486529214475047567450) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 679987) (lf 7010456380421731205134) (lf 679987) (lf 679987))) (node (node (lf 10404369013426299748362) (lf 1135020364855738446) (lf 8191345275000580702288) (lf 10404369013426299748362)) (node (lf 69823216672799) (lf 112155286749236) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389369941) (lf 846758100450377748) (lf 8389369941) (lf 8389369941)) (node (lf 3383707) (lf 7010483405318030360596) (lf 3383707) (lf 3383707))) (node (node (lf 86441664369572614550798358) (lf 86864908632094) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 7047028807) (lf 113257214492726) (lf 7047028807) (lf 7047028807)) (node (lf 6241787937) (lf 1022438072832983078) (lf 6241787937) (lf 6241787937)) (node (lf 3424565) (lf 7969840199041750106134) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1006739467) (lf 3457387) (lf 8560172043696106668064) (lf 1006739467)) (node (lf 3154468899) (lf 963864884029063212) (lf 3154468899) (lf 3154468899)) (node (lf 7583965263) (lf 9371972922318135263308) (lf 7583965263) (lf 7583965263)) (node (lf 7584194637) (lf 6051252709085342334988) (lf 7584194637) (lf 7584194637))) (node (node (lf 1543675923) (lf 126452897726516) (lf 8560145030894435418160) (lf 1543675923)) (node (lf 93091568025196665124454420) (lf 119852807651374) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441748167) (lf 1135033558256975974) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798679) (lf 6936714440123032567822) (lf 7986798679) (lf 7986798679))) (node (node (lf 120409073868939) (lf 1135024762902249558) (lf 120409073868939) (lf 120409073868939)) (node (lf 104466222547104) (lf 927853678659469364) (lf 104466222547104) (lf 104466222547104)) (node (lf 6376087639) (lf 1022424877619511318) (lf 6376087639) (lf 6376087639)) (node (lf 3260687) (lf 8191210134026410508308) (lf 3260687) (lf 3260687))) (node (node (lf 105014032031887) (lf 86868935213086) (lf 105014032031887) (lf 105014032031887)) (node (lf 14698520779) (lf 1135033558256894006) (lf 14698520779) (lf 14698520779)) (node (lf 57731139018789) (lf 1044959919931719728) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359043) (lf 8191327228716233981974) (lf 3359043) (lf 3359043))))) (node (node (node (node (lf 1597573) (lf 3490127) (lf 7010609509406131847194) (lf 1597573)) (node (lf 2617548835) (lf 918821192918990878) (lf 2617548835) (lf 2617548835)) (node (lf 121510062301381) (lf 8412670162993851039802) (lf 121510062301381) (lf 121510062301381)) (node (lf 1071984270166999206) (lf 999903577525436478) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 112711552835723) (lf 3375485) (lf 7010609514903689986084) (lf 112711552835723)) (node (lf 103915728511141) (lf 837764096207568940) (lf 103915728511141) (lf 103915728511141)) (node (lf 14295916691) (lf 1144027563506401358) (lf 14295916691) (lf 14295916691)) (node (lf 8523735143) (lf 7674692288364302270476) (lf 8523735143) (lf 8523735143))) (node (node (lf 14295408787) (lf 981886982408585274) (lf 8191291220809935880252) (lf 14295408787)) (node (lf 9224227824150620029082) (lf 1135019264605519918) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52233044189267) (lf 1022438071088152588) (lf 52233044189267) (lf 52233044189267)) (node (lf 114852565098911132447113276) (lf 7969840194643703595022) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14832607381) (lf 126452897808486) (lf 14832607381) (lf 14832607381)) (node (lf 125908377182403) (lf 1026940568519524404) (lf 125908377182403) (lf 125908377182403)) (node (lf 140202699612375) (lf 1022421579755667488) (lf 140202699612375) (lf 140202699612375)) (node (lf 3490079) (lf 6125039690877872898070) (lf 3490079) (lf 3490079)))) (node (node (node (lf 565253) (lf 3227993) (lf 6494001599448057430048) (lf 565253)) (node (lf 94569074278532) (lf 981871587702292510) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535523106831) (lf 8486529196882861523002) (lf 44535523106831) (lf 44535523106831)) (node (lf 893003) (lf 1022439175163199568) (lf 893003) (lf 893003))) (node (node (lf 711647915559436422) (lf 86870478716958) (lf 8560289139485441769508) (lf 711647915559436422)) (node (lf 91277957943850287122169894) (lf 7896161321232462676012) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121510599237843) (lf 1135023662652325972) (lf 121510599237843) (lf 121510599237843)) (node (lf 62129454063665) (lf 6936651389728249266190) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214797335) (lf 1135019265209892940) (lf 7674737355146901635140) (lf 2214797335)) (node (lf 16980091053) (lf 1135026961187029038) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029675162) (lf 1022431474152505358) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1040509) (lf 8191327224318187470862) (lf 1040509) (lf 1040509))) (node (node (lf 34636831121423) (lf 774706000816341022) (lf 34636831121423) (lf 34636831121423)) (node (lf 98531217821735768159698950) (lf 1026922976333217846) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 778333) (lf 1022431475628900388) (lf 778333) (lf 778333)) (node (lf 3440941) (lf 7010510428015306260502) (lf 3440941) (lf 3440941)))) (node (node (node (lf 204805) (lf 3424615) (lf 7969840204539308245024) (lf 204805)) (node (lf 126455045701766) (lf 954857684640055340) (lf 126455045701766) (lf 126455045701766)) (node (lf 122609439662223) (lf 9298113888429124780108) (lf 122609439662223) (lf 122609439662223)) (node (lf 2056431) (lf 7674512144379207122956) (lf 2056431) (lf 2056431))) (node (node (lf 9731956877) (lf 9060139054) (lf 8117504232420335550502) (lf 9731956877)) (node (lf 3959873587) (lf 1026915280557473836) (lf 3959873587) (lf 3959873587)) (node (lf 65427317923927) (lf 1035947768579670106) (lf 65427317923927) (lf 65427317923927)) (node (lf 1859763) (lf 8559982882616152113166) (lf 1859763) (lf 1859763))) (node (node (lf 14698143899) (lf 1026937272333533268) (lf 8560280160873489334360) (lf 14698143899)) (node (lf 17114325151) (lf 7516635188) (lf 17114325151) (lf 17114325151)) (node (lf 121510733455565) (lf 1022435872601735188) (lf 121510733455565) (lf 121510733455565)) (node (lf 3260681) (lf 7231862348601457147924) (lf 3260681) (lf 3260681))) (node (node (lf 88521357615255) (lf 954849988058660894) (lf 88521357615255) (lf 88521357615255)) (node (lf 5973352521) (lf 1144030862041055286) (lf 5973352521) (lf 5973352521)) (node (lf 729121) (lf 846773495223779376) (lf 729121) (lf 729121)) (node (lf 3408183) (lf 7969849206241004863510) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9597722763) (lf 3375473) (lf 7969930276531855818784) (lf 9597722763)) (node (lf 11611234467) (lf 1135001672419278892) (lf 11611234467) (lf 11611234467)) (node (lf 14027440332) (lf 1135019264605814860) (lf 14027440332) (lf 14027440332)) (node (lf 7315693613) (lf 7674566187574735667212) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403094675) (lf 113258757996598) (lf 8560172052492199690288) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 102258474139694) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311441649815) (lf 138001326563388) (lf 119311441649815) (lf 119311441649815)) (node (lf 1908953) (lf 6494001589552452780046) (lf 1908953) (lf 1908953))) (node (node (lf 12684894363) (lf 119855693824090) (lf 12684894363) (lf 12684894363)) (node (lf 13356277955) (lf 1026932871938015284) (lf 13356277955) (lf 13356277955)) (node (lf 6376054863) (lf 1022438071759241238) (lf 6376054863) (lf 6376054863)) (node (lf 3195157) (lf 8560172037099036901396) (lf 3195157) (lf 3195157))) (node (node (lf 122606218043535) (lf 918821190502891550) (lf 122606218043535) (lf 122606218043535)) (node (lf 14698504387) (lf 7600977394952135344186) (lf 14698504387) (lf 14698504387)) (node (lf 130307766132933) (lf 891816086956720188) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227973) (lf 6493974574551758274586) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597575) (lf 3424597) (lf 7674737332057157451802) (lf 1597575)) (node (lf 12013838499) (lf 927828392173748254) (lf 12013838499) (lf 12013838499)) (node (lf 121510062301325) (lf 9371900854828492554298) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129454243941) (lf 1022435875822960708) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7527046280383705464964) (lf 3473789) (lf 7231979450987862016036) (lf 7527046280383705464964)) (node (lf 8707709976289488486564) (lf 7822338316140471222316) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698569923) (lf 963886876006727764) (lf 14698569923) (lf 14698569923)) (node (lf 8523735087) (lf 8560226075896518934540) (lf 8523735087) (lf 8523735087))) (node (node (lf 47832447000599) (lf 102262098051079) (lf 8191345264005464424508) (lf 47832447000599)) (node (lf 1548349) (lf 113257214492718) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357961290) (lf 1022399588314824718) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139104999932092) (lf 8117423154432903200782) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 990895282853200020) (lf 1144040758115811430) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1026937276495052932) (lf 1144034160575987764) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 140202699612319) (lf 1022431475360464928) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244321) (lf 7674566193072293806102) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1613957) (lf 3473755) (lf 7969741125347505913888) (lf 1613957)) (node (lf 1368103) (lf 1026907583976079390) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929465414) (lf 1035930176393625658) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 909355) (lf 1022439175968505948) (lf 909355) (lf 909355))) (node (node (lf 927828394254614662) (lf 1035914784774340638) (lf 8117360117232259432486) (lf 927828394254614662)) (node (lf 1450033) (lf 954857686519414828) (lf 1450033) (lf 1450033)) (node (lf 121510330785941) (lf 9298140915524447191126) (lf 121510330785941) (lf 121510330785941)) (node (lf 958563) (lf 7969669057857863204878) (lf 958563) (lf 958563))) (node (node (lf 5972959257) (lf 1144026463994478599) (lf 8560289157077627813956) (lf 5972959257)) (node (lf 34638576148527) (lf 1144039658134208558) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810525) (lf 1022439170734014478) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 5903633724897170210836) (lf 3195139) (lf 3195139))) (node (node (lf 34636696870935) (lf 7822194193255813709854) (lf 34636696870935) (lf 34636696870935)) (node (lf 127008023109831) (lf 927853678659469366) (lf 127008023109831) (lf 127008023109831)) (node (lf 6376071201) (lf 1044959919126413348) (lf 6376071201) (lf 6376071201)) (node (lf 3408175) (lf 7010555464011580047382) (lf 3408175) (lf 3408175)))) (node (node (node (lf 335897) (lf 3178857) (lf 7305766425083811184672) (lf 335897)) (node (lf 3288670247) (lf 94565516558380) (lf 3288670247) (lf 3288670247)) (node (lf 8781650092566125297806) (lf 9298122895628379537484) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1859755) (lf 6936651388628737638412) (lf 1859755) (lf 1859755))) (node (node (lf 10805715085) (lf 8926396462) (lf 7231970450385677025328) (lf 10805715085)) (node (lf 12550824083) (lf 9298194935630231552044) (lf 12550824083) (lf 12550824083)) (node (lf 65427317907527) (lf 1144034160576168026) (lf 65427317907527) (lf 65427317907527)) (node (lf 8389566549) (lf 7010483402019495477262) (lf 8389566549) (lf 8389566549))) (node (node (lf 14698111115) (lf 116557293158484) (lf 14698111115) (lf 14698111115)) (node (lf 12819341489) (lf 927843783054671924) (lf 12819341489) (lf 12819341489)) (node (lf 14832853197) (lf 1130531059751780372) (lf 14832853197) (lf 14832853197)) (node (lf 3195149) (lf 7231916391796985692180) (lf 3195149) (lf 3195149))) (node (node (lf 105014166282391) (lf 1134993975837835294) (lf 105014166282391) (lf 105014166282391)) (node (lf 5302231115) (lf 119854284357686) (lf 5302231115) (lf 5302231115)) (node (lf 811075) (lf 1022425978875985968) (lf 811075) (lf 811075)) (node (lf 3359035) (lf 7674728322658879438870) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13624270987) (lf 3482023) (lf 8117540257918819696672) (lf 13624270987)) (node (lf 12550758539) (lf 954857684640120876) (lf 12550758539) (lf 12550758539)) (node (lf 14027423888) (lf 9298113889528636407886) (lf 14027423888) (lf 14027423888)) (node (lf 16980484325) (lf 7231862344203410636812) (lf 16980484325) (lf 16980484325))) (node (node (lf 12013723795) (lf 7516635143) (lf 8560181059691454447664) (lf 12013723795)) (node (lf 33539064422427) (lf 138546787041326) (lf 33539064422427) (lf 33539064422427)) (node (lf 999917878962176150) (lf 1022401787203895308) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1007707) (lf 8191102044336818536462) (lf 1007707) (lf 1007707))) (node (node (lf 14832328853) (lf 1144034161046044762) (lf 14832328853) (lf 14832328853)) (node (lf 8338874188302428700867) (lf 113257214492724) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6375989279) (lf 1022413882771505178) (lf 6375989279) (lf 6375989279)) (node (lf 3326229) (lf 8560280123490093989908) (lf 3326229) (lf 3326229))) (node (node (lf 8191075032088930599054) (lf 1144001175226859550) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 42336231399437) (lf 8486421110491804434490) (lf 42336231399437) (lf 42336231399437)) (node (lf 1044961022799544484) (lf 972880880249536572) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3227975) (lf 7969714100451206758426) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155659) (lf 3440973) (lf 6493992588950267789338) (lf 155659)) (node (lf 1318945) (lf 8486340030305348829214) (lf 1318945) (lf 1318945)) (node (lf 59928551661581) (lf 8043708259921224646714) (lf 59928551661581) (lf 59928551661581)) (node (lf 57731273252903) (lf 1044938474623098940) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9887652990688889487364) (lf 3506547) (lf 6936723459416915230756) (lf 9887652990688889487364)) (node (lf 26941055082509) (lf 1135001672419295276) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 981897975981359182) (lf 6107619411) (lf 6107619411)) (node (lf 15906480301) (lf 7231916387398939181068) (lf 15906480301) (lf 15906480301))) (node (node (lf 1220629) (lf 918836587625283642) (lf 8560289146082511536176) (lf 1220629)) (node (lf 94905178124557991190806554) (lf 1026922976333217838) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 5973401685) (lf 846753702403866636) (lf 5973401685) (lf 5973401685)) (node (lf 2056379) (lf 7674638246268285353998) (lf 2056379) (lf 2056379))) (node (node (lf 12684894357) (lf 125353251962980) (lf 12684894357) (lf 12684894357)) (node (lf 97926090784102505085681668) (lf 116555749425204) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 69825364451407) (lf 1130525562596212762) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326231) (lf 6936669408524805292054) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597587) (lf 3408215) (lf 6936714450018637217824) (lf 1597587)) (node (lf 1351717) (lf 9298113863140357341214) (lf 1351717) (lf 1351717)) (node (lf 8117504253868195217548) (lf 9298122885732774887482) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13282128667113555558440) (lf 1022435875957178438) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 43433863667727) (lf 3408255) (lf 8191237164420267802660) (lf 43433863667727)) (node (lf 26941189349391) (lf 918828889500385324) (lf 26941189349391) (lf 26941189349391)) (node (lf 51133264076869) (lf 9298140914424935563348) (lf 51133264076869) (lf 51133264076869)) (node (lf 139654017630414) (lf 6493920524759159963662) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 118208171532435) (lf 1144016568994218042) (lf 7969930293024530235454) (lf 118208171532435)) (node (lf 12685107373) (lf 1135023662652096558) (lf 12685107373) (lf 12685107373)) (node (lf 122610379350227) (lf 1022413881966198798) (lf 122610379350227) (lf 122610379350227)) (node (lf 115457101795695841518534718) (lf 8191237152325639897102) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 18144022454295) (lf 139646903238768) (lf 18144022454295) (lf 18144022454295)) (node (lf 47834057990211) (lf 1135033558256894004) (lf 47834057990211) (lf 47834057990211)) (node (lf 1144036915530088654) (lf 1044959918857977888) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3260709) (lf 6125057705276382412822) (lf 3260709) (lf 3260709)))) (node (node (node (lf 581639) (lf 3514795) (lf 7305703374689027883040) (lf 581639)) (node (lf 56628003266595) (lf 1134993975838375966) (lf 56628003266595) (lf 56628003266595)) (node (lf 122609573945543) (lf 9372080998813587701818) (lf 122609573945543) (lf 122609573945543)) (node (lf 109412288176133264657432618) (lf 6493893502061884063756) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5435957263) (lf 1144001175831429150) (lf 7305766428382346068006) (lf 5435957263)) (node (lf 11216124826914795094032) (lf 9298122878036193493036) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 990910679573217476) (lf 1135024762163953750) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 974899) (lf 6051225688587089690638) (lf 974899) (lf 974899))) (node (node (lf 50031738707987) (lf 113258624057422) (lf 8560289158177139441734) (lf 50031738707987)) (node (lf 69823216705567) (lf 139646433361966) (lf 69823216705567) (lf 69823216705567)) (node (lf 68725718605909) (lf 1022407285298987028) (lf 68725718605909) (lf 68725718605909)) (node (lf 3416479) (lf 6493947549655459119124) (lf 3416479) (lf 3416479))) (node (node (lf 52228882882575) (lf 774706004842872862) (lf 52228882882575) (lf 52228882882575)) (node (lf 4899528773) (lf 112157702848566) (lf 4899528773) (lf 4899528773)) (node (lf 761945) (lf 1022425978204897318) (lf 761945) (lf 761945)) (node (lf 3211569) (lf 8560081966206000955414) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1187973) (lf 3359083) (lf 8560145022098342395936) (lf 1187973)) (node (lf 1400875) (lf 918828887084269612) (lf 1400875) (lf 1400875)) (node (lf 62127843434573) (lf 9371927886321861476428) (lf 62127843434573) (lf 62127843434573)) (node (lf 1941613) (lf 6051225687487578062860) (lf 1941613) (lf 1941613))) (node (node (lf 14027202705) (lf 113258757996596) (lf 8191201142220318539824) (lf 14027202705)) (node (lf 11363716799950764785700) (lf 3624304686) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 103367511432038939215052822) (lf 1135032458745348196) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523800679) (lf 8191075022739054264334) (lf 8523800679) (lf 8523800679))) (node (node (lf 120407194820747) (lf 117656670568534) (lf 120407194820747) (lf 120407194820747)) (node (lf 1548465) (lf 102262098051124) (lf 1548465) (lf 1548465)) (node (lf 16980353229) (lf 1022413882503069718) (lf 16980353229) (lf 16980353229)) (node (lf 3162383) (lf 8560081965106489327636) (lf 3162383) (lf 3162383))) (node (node (lf 87421577519247) (lf 954849988058710046) (lf 87421577519247) (lf 87421577519247)) (node (lf 6107521035) (lf 1135032458745249846) (lf 6107521035) (lf 6107521035)) (node (lf 1859747) (lf 1022438073504071728) (lf 1859747) (lf 1859747)) (node (lf 3522875) (lf 8191291199919214952470) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138821) (lf 3408207) (lf 7674638252865355120666) (lf 1138821)) (node (lf 1319071) (lf 7600977379558972555294) (lf 1319071) (lf 1319071)) (node (lf 121510062301387) (lf 9298086856935755857978) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407277777095) (lf 1022425979815510078) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9731940491) (lf 3449251) (lf 8117360116132747804708) (lf 9731940491)) (node (lf 90673421238059478307651620) (lf 7896044227642150830124) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430150867) (lf 1035941171509903438) (lf 14430150867) (lf 14430150867)) (node (lf 8523751535) (lf 8191147079233580695564) (lf 8523751535) (lf 8523751535))) (node (node (lf 10182981044251920580612) (lf 954865384644313146) (lf 7674737350748855124028) (lf 10182981044251920580612)) (node (lf 105015911276699) (lf 927853678659469358) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564384981) (lf 1022425976460066828) (lf 14564384981) (lf 14564384981)) (node (lf 8389501021) (lf 7010609502809062080526) (lf 8389501021) (lf 8389501021))) (node (node (lf 14832607393) (lf 1144039658604183652) (lf 14832607393) (lf 14832607393)) (node (lf 97926681115943860034904068) (lf 117655261069364) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 52232641437727) (lf 1130500274231050272) (lf 52232641437727) (lf 52232641437727)) (node (lf 3408159) (lf 8117261029244364079126) (lf 3408159) (lf 3408159)))) (node (node (node (lf 106501) (lf 3539287) (lf 7674584212968361459744) (lf 106501)) (node (lf 88253503491431971867082756) (lf 9298122870339612098590) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8707854109071898083468) (lf 981886980865081402) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15638249700) (lf 1130531063107223622) (lf 15638249700) (lf 15638249700))) (node (node (lf 81605370723245044590043142) (lf 3539327) (lf 8191291207615796346916) (lf 81605370723245044590043142)) (node (lf 34637770743847) (lf 8043708252224643252268) (lf 34637770743847) (lf 34637770743847)) (node (lf 102762974726248130400632900) (lf 1035944470044786772) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584194609) (lf 5682272792713718054926) (lf 7584194609) (lf 7584194609))) (node (node (lf 117658348609670) (lf 1035940073407561804) (lf 8117540274411494113342) (lf 117658348609670)) (node (lf 139100906021037) (lf 1144031961552699438) (lf 139100906021037) (lf 139100906021037)) (node (lf 122610245066907) (lf 1022424877082640398) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204511576254) (lf 8560181040999756775438) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 18144022421519) (lf 1144052852273938439) (lf 18144022421519) (lf 18144022421519)) (node (lf 98531217785703672605851654) (lf 918836583665713206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1144036915261587614) (lf 1022420480512458788) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3227943) (lf 7231862349700968775702) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1630343) (lf 3457381) (lf 7010609512704666730528) (lf 1630343)) (node (lf 88859811120685952419553286) (lf 94561624244268) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 122609573945487) (lf 9371873843126332932172) (lf 122609573945487) (lf 122609573945487)) (node (lf 1941707) (lf 8559928838321111941132) (lf 1941707) (lf 1941707))) (node (node (lf 3288604689) (lf 94566926385196) (lf 8191210143922015158310) (lf 3288604689)) (node (lf 1466419) (lf 9298140892434703007788) (lf 1466419) (lf 1466419)) (node (lf 990910679573102740) (lf 1026940569324912730) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 111830139851395718072385586) (lf 7674539167076483022862) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10671579283) (lf 1144027563976278094) (lf 8560280156475442823248) (lf 10671579283)) (node (lf 69823216607263) (lf 116553870131252) (lf 69823216607263) (lf 69823216607263)) (node (lf 8389369933) (lf 1022424877485293588) (lf 8389369933) (lf 8389369933)) (node (lf 3178761) (lf 7674566191972782178324) (lf 3178761) (lf 3178761))) (node (node (lf 86441664369572614550798350) (lf 86865042849822) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 5436416069) (lf 1135020364117164086) (lf 5436416069) (lf 5436416069)) (node (lf 761889) (lf 1044959919260631078) (lf 761889) (lf 761889)) (node (lf 3473717) (lf 8191201127926667378710) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1812045835) (lf 3506539) (lf 7969885240535582031904) (lf 1812045835)) (node (lf 3959808043) (lf 981879282806980652) (lf 3959808043) (lf 3959808043)) (node (lf 5436465169) (lf 1035940071998275660) (lf 5436465169) (lf 5436465169)) (node (lf 7584194605) (lf 6493974566855176880140) (lf 7584194605) (lf 7584194605))) (node (node (lf 1812111379) (lf 8926396468) (lf 7305793455477668479024) (lf 1812111379)) (node (lf 34638307581975) (lf 7516618798) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748119) (lf 1144040757645934694) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798647) (lf 7010501416418004992014) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043618172539877081226) (lf 1144031962022789206) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4765294659) (lf 954875276826345524) (lf 4765294659) (lf 4765294659)) (node (lf 6376087631) (lf 1022425977131155478) (lf 6376087631) (lf 6376087631)) (node (lf 3293455) (lf 7674728321559367811092) (lf 3293455) (lf 3293455))) (node (node (lf 122606218076303) (lf 1134993975837884446) (lf 122606218076303) (lf 122606218076303)) (node (lf 13758980235) (lf 138546787516470) (lf 13758980235) (lf 13758980235)) (node (lf 107598678076773038304280644) (lf 855787289937690684) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3424579) (lf 8560262110191096102934) (lf 3424579) (lf 3424579))))) (node (node (node (node (lf 1138823) (lf 3539279) (lf 8191201130125690634266) (lf 1138823)) (node (lf 87650737709102135901454371) (lf 9298077834343338311710) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 130306155323589) (lf 8486457139288823463994) (lf 130306155323589) (lf 130306155323589)) (node (lf 1044962122311188646) (lf 1044959920871243838) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 11611021453) (lf 3391869) (lf 7674692301558441803812) (lf 11611021453)) (node (lf 97318390243469) (lf 9297996777246626889772) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698602707) (lf 9372081009808703979598) (lf 14698602707) (lf 14698602707)) (node (lf 7449927759) (lf 8191201122429109239820) (lf 7449927759) (lf 7449927759))) (node (node (lf 116558232961156) (lf 1026922978682372154) (lf 8560226102284798001212) (lf 116558232961156)) (node (lf 9224227824150619963546) (lf 1144026463994478638) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52233044189211) (lf 1022439170599796748) (lf 52233044189211) (lf 52233044189211)) (node (lf 139104127525053) (lf 8191201123528620867598) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14832607373) (lf 1135033558256893957) (lf 14832607373) (lf 14832607373)) (node (lf 125908377247941) (lf 1035947767908483124) (lf 125908377247941) (lf 125908377247941)) (node (lf 122610245099679) (lf 1022424878290599968) (lf 122610245099679) (lf 122610245099679)) (node (lf 3522847) (lf 6493974572352735019030) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1155205) (lf 3359067) (lf 6936723457217891975200) (lf 1155205)) (node (lf 125355399856260) (lf 9298140884738121613342) (lf 125355399856260) (lf 125355399856260)) (node (lf 52232238784527) (lf 1026922977138868282) (lf 52232238784527) (lf 52232238784527)) (node (lf 892971) (lf 1044959922079203408) (lf 892971) (lf 892971))) (node (node (lf 7600770206283894702214) (lf 86870478733342) (lf 6936768496512700645414) (lf 7600770206283894702214)) (node (lf 91277957943850287122169870) (lf 8043735273822407524396) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311307530437) (lf 1144030862041284692) (lf 119311307530437) (lf 119311307530437)) (node (lf 7583965233) (lf 7010438366023221690382) (lf 7583965233) (lf 7583965233))) (node (node (lf 5972893719) (lf 1135019265344110668) (lf 8191246189211708604484) (lf 5972893719)) (node (lf 2072765) (lf 1144034160575987758) (lf 2072765) (lf 2072765)) (node (lf 9224371956933029609626) (lf 936826796073680910) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1040497) (lf 8191345238716696985614) (lf 1040497) (lf 1040497))) (node (node (lf 52229017165839) (lf 6862963501421172195358) (lf 52229017165839) (lf 52229017165839)) (node (lf 118211393151171) (lf 102262098051126) (lf 118211393151171) (lf 118211393151171)) (node (lf 6376103969) (lf 1022435873675477028) (lf 6376103969) (lf 6376103969)) (node (lf 3457325) (lf 7674593214670058078230) (lf 3457325) (lf 3457325)))) (node (node (node (lf 204817) (lf 3457383) (lf 8117414157129253093408) (lf 204817)) (node (lf 15436406918) (lf 963864884029014060) (lf 15436406918) (lf 15436406918)) (node (lf 8781650092566125297862) (lf 9371900864724097204300) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1958091) (lf 8191020978444014092300) (lf 1958091) (lf 1958091))) (node (node (lf 10805715087) (lf 102263641554990) (lf 8191291208715307974694) (lf 10805715087)) (node (lf 3691405347) (lf 9298185928430976794668) (lf 3691405347) (lf 3691405347)) (node (lf 52232775720983) (lf 9298194960918998990938) (lf 52232775720983) (lf 52232775720983)) (node (lf 1728691) (lf 6051252710184853962766) (lf 1728691) (lf 1728691))) (node (node (lf 12550627475) (lf 1035944469373550597) (lf 8560289170271767347292) (lf 12550627475)) (node (lf 140200551866527) (lf 138546787041332) (lf 140200551866527) (lf 140200551866527)) (node (lf 139103053766869) (lf 1022438071625023508) (lf 139103053766869) (lf 139103053766869)) (node (lf 3293449) (lf 7674584206371291693076) (lf 3293449) (lf 3293449))) (node (node (lf 88521357615247) (lf 981871586225537054) (lf 88521357615247) (lf 88521357615247)) (node (lf 7047094345) (lf 117655261069366) (lf 7047094345) (lf 7047094345)) (node (lf 663585) (lf 1130506872374657072) (lf 663585) (lf 663585)) (node (lf 3424567) (lf 8117423158830949711894) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10403029131) (lf 3408241) (lf 8117504229121800667168) (lf 10403029131)) (node (lf 12550774955) (lf 1144008871808237612) (lf 12550774955) (lf 12550774955)) (node (lf 114912791199888) (lf 1144026463994773580) (lf 114912791199888) (lf 114912791199888)) (node (lf 8389501005) (lf 8117288045344570212364) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013707411) (lf 119855827861558) (lf 7674737344151785357360) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 112155286749230) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122609976631495) (lf 1022395190134030348) (lf 122609976631495) (lf 122609976631495)) (node (lf 1900760) (lf 7010510423617259749390) (lf 1900760) (lf 1900760))) (node (node (lf 14832378011) (lf 119855828041818) (lf 14832378011) (lf 14832378011)) (node (lf 14161584323) (lf 112157702848564) (lf 14161584323) (lf 14161584323)) (node (lf 8523604055) (lf 999881587292880918) (lf 8523604055) (lf 8523604055)) (node (lf 3227925) (lf 8117504222524730900500) (lf 3227925) (lf 3227925))) (node (node (lf 122608365592727) (lf 981871586225602590) (lf 122608365592727) (lf 122608365592727)) (node (lf 14698504331) (lf 7896125300132025040954) (lf 14698504331) (lf 14698504331)) (node (lf 128108474179749) (lf 1022425979681292348) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342661) (lf 6936696432321592819738) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204363) (lf 3473749) (lf 7969930273233320935450) (lf 1204363)) (node (lf 11476983971) (lf 9298086841542593069086) (lf 11476983971) (lf 11476983971)) (node (lf 130306155323533) (lf 8043744288718243676218) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129454243913) (lf 1022438074846249028) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1171471) (lf 3506557) (lf 7674701308757696561188) (lf 1171471)) (node (lf 8707655931444491223180) (lf 7896125292435443646508) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569875) (lf 9298122900026426048596) (lf 14698569875) (lf 14698569875)) (node (lf 7449731119) (lf 8560280119092047478796) (lf 7449731119) (lf 7449731119))) (node (node (lf 47832447049751) (lf 102263641997370) (lf 8560280145480326545468) (lf 47832447049751)) (node (lf 33539064504365) (lf 1135020364117164078) (lf 33539064504365) (lf 33539064504365)) (node (lf 104576584825608357357961242) (lf 1022401787338113038) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1139548160517701820) (lf 8191210130727875624974) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 990895282853200012) (lf 138546787516421) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1026937276964839556) (lf 1035953265466703924) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 140202699579599) (lf 1022435873407041568) (lf 140202699579599) (lf 140202699579599)) (node (lf 3277089) (lf 7969714098252183502870) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1105927) (lf 3490139) (lf 8560036935707285307424) (lf 1105927)) (node (lf 30239724216359) (lf 9298185920734395400222) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929465358) (lf 9298194943326812946490) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 811083) (lf 1130525567025397852) (lf 811083) (lf 811083))) (node (node (lf 1187857) (lf 86870344990750) (lf 8191147093527231856678) (lf 1187857)) (node (lf 26941189365801) (lf 9298113870836938735660) (lf 26941189365801) (lf 26941189365801)) (node (lf 121510599237829) (lf 9371927891819419615318) (lf 121510599237829) (lf 121510599237829)) (node (lf 958547) (lf 8117243010447808053262) (lf 958547) (lf 958547))) (node (node (lf 1269787) (lf 1144026464598868044) (lf 8117504250012521594950) (lf 1269787)) (node (lf 34638576148511) (lf 126451354222638) (lf 34638576148511) (lf 34638576148511)) (node (lf 6241869909) (lf 1044959917650018318) (lf 6241869909) (lf 6241869909)) (node (lf 3227907) (lf 6493929535256949604372) (lf 3227907) (lf 3227907))) (node (node (lf 52228882915351) (lf 7895981169550786134046) (lf 52228882915351) (lf 52228882915351)) (node (lf 963883583311200390) (lf 963882476215304246) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 778321) (lf 1022413883576811558) (lf 778321) (lf 778321)) (node (lf 3440943) (lf 7674638250666331865110) (lf 3440943) (lf 3440943)))) (node (node (node (lf 598041) (lf 3211625) (lf 7674701306558673305632) (lf 598041)) (node (lf 7046766631) (lf 1135001672419229740) (lf 7046766631) (lf 7046766631)) (node (lf 8781650092566125265038) (lf 9371909871923351961676) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056395) (lf 7010438364923710062604) (lf 2056395) (lf 2056395))) (node (node (lf 11879456909) (lf 9060614190) (lf 7305757426680649449520) (lf 11879456909)) (node (lf 102266595197074) (lf 9371981911925203976236) (lf 102266595197074) (lf 102266595197074)) (node (lf 52232641372183) (lf 9372081016405773746266) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566517) (lf 7305631307199385174030) (lf 8389566517) (lf 8389566517))) (node (node (lf 14698373275) (lf 1135023663390621780) (lf 14698373275) (lf 14698373275)) (node (lf 12819341473) (lf 954865381221548084) (lf 12819341473) (lf 12819341473)) (node (lf 16980353243) (lf 1022401787874983958) (lf 16980353243) (lf 16980353243)) (node (lf 3244301) (lf 7305703368091958116372) (lf 3244301) (lf 3244301))) (node (node (lf 122606352326807) (lf 1144001175226794014) (lf 122606352326807) (lf 122606352326807)) (node (lf 5167996995) (lf 1135026961187029046) (lf 5167996995) (lf 5167996995)) (node (lf 811043) (lf 936845486160740400) (lf 811043) (lf 811043)) (node (lf 3391803) (lf 8117450180428713984022) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11476885643) (lf 3359091) (lf 8191327234213792120864) (lf 11476885643)) (node (lf 837764100167843978) (lf 963864884029079596) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1728595) (lf 8043744299713359953998) (lf 1728595) (lf 1728595)) (node (lf 15906676941) (lf 7674584201973245181964) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161207443) (lf 9060614198) (lf 8117504237917893689392) (lf 14161207443)) (node (lf 94905178124558541550665770) (lf 139646432886830) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 972895731106496662) (lf 1022405085738827788) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1007675) (lf 6936768483318561112078) (lf 1007675) (lf 1007675))) (node (node (lf 12684845197) (lf 1144034161180262490) (lf 12684845197) (lf 12684845197)) (node (lf 1613893) (lf 1135020364117164084) (lf 1613893) (lf 1613893)) (node (lf 8523603999) (lf 846761398985261082) (lf 8523603999) (lf 8523603999)) (node (lf 3162391) (lf 8560289130689348747284) (lf 3162391) (lf 3162391))) (node (node (lf 8191210140627843104918) (lf 7527109338470707314718) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 51132727140421) (lf 918836586081779770) (lf 51132727140421) (lf 51132727140421)) (node (lf 1062975421309026468) (lf 1022435875286089788) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3260743) (lf 8117288053041151606810) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 286731) (lf 3457357) (lf 6936714446720102334490) (lf 286731)) (node (lf 2214846489) (lf 837756399626174494) (lf 2214846489) (lf 2214846489)) (node (lf 100344827939109294114947140) (lf 8412643141396086767674) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108203214782563847118798918) (lf 1044959920737026108) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9887797105876965343236) (lf 3539315) (lf 7674593222366639472676) (lf 9887797105876965343236)) (node (lf 33538393350157) (lf 1144008871808253996) (lf 33538393350157) (lf 33538393350157)) (node (lf 5839151171) (lf 9298140911126400680014) (lf 5839151171) (lf 5839151171)) (node (lf 1135037413527748780) (lf 7305703363693911605260) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 46732801122323) (lf 927843786745823290) (lf 7231979464182001549372) (lf 46732801122323)) (node (lf 105016045559987) (lf 102262098051118) (lf 105016045559987) (lf 105016045559987)) (node (lf 5973401673) (lf 1022420478901846028) (lf 5973401673) (lf 5973401673)) (node (lf 2072701) (lf 8117360104038119899150) (lf 2072701) (lf 2072701))) (node (node (lf 14832378005) (lf 125353386180708) (lf 14832378005) (lf 14832378005)) (node (lf 97926681079912863791333380) (lf 1135023662652096564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 52232909873183) (lf 1022407286104293408) (lf 52232909873183) (lf 52232909873183)) (node (lf 3162395) (lf 7010456384819777716246) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597603) (lf 3424599) (lf 7010501426313609642016) (lf 1597603)) (node (lf 55528894275619) (lf 9371900839435329765406) (lf 55528894275619) (lf 55528894275619)) (node (lf 8707800064226900869260) (lf 9371909862027747311674) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13282160193960348811304) (lf 1022438074980466758) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 81604190059559036492267526) (lf 3441023) (lf 7674737337554715590692) (lf 81604190059559036492267526)) (node (lf 34637904994343) (lf 9298077842039919706156) (lf 34637904994343) (lf 34637904994343)) (node (lf 51133264076821) (lf 9371927890719907987540) (lf 51133264076821) (lf 51133264076821)) (node (lf 7584211049) (lf 7010429358823966933006) (lf 7584211049) (lf 7584211049))) (node (node (lf 86871553228934) (lf 927853682484691020) (lf 8117504245614475083838) (lf 86871553228934)) (node (lf 1548475) (lf 1144030862041055278) (lf 1548475) (lf 1548475)) (node (lf 122610379350219) (lf 1130500273023090702) (lf 122610379350219) (lf 122610379350219)) (node (lf 140203773386943) (lf 8560172033800502018062) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 18144022454287) (lf 139647037456496) (lf 18144022454287) (lf 18144022454287)) (node (lf 56630151012419) (lf 138546787516468) (lf 56630151012419) (lf 56630151012419)) (node (lf 1004422578034032798) (lf 1022408385884373028) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3309861) (lf 6493992586751244533782) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1171591) (lf 3375461) (lf 7674638256163890004000) (lf 1171591)) (node (lf 56628540203047) (lf 1144001175227334686) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405666967751) (lf 8412643151291691417676) (lf 131405666967751) (lf 131405666967751)) (node (lf 1958125) (lf 6936615359831718608908) (lf 1958125) (lf 1958125))) (node (node (lf 2214731789) (lf 837764097751072812) (lf 7674701309857208188966) (lf 2214731789)) (node (lf 11216124826914660876304) (lf 8412697176895033917484) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 990910679573217428) (lf 1144031961552912470) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 811091) (lf 6493947546356924235790) (lf 811091) (lf 811091))) (node (node (lf 50031738707979) (lf 113258758275150) (lf 8117540284307098763344) (lf 50031738707979)) (node (lf 34638307647519) (lf 1144052852273938478) (lf 34638307647519) (lf 34638307647519)) (node (lf 68725718605901) (lf 1022408384810631188) (lf 68725718605901) (lf 68725718605901)) (node (lf 3514795) (lf 6493974571253223391252) (lf 3514795) (lf 3514795))) (node (node (lf 52231030431767) (lf 9297933719155262193694) (lf 52231030431767) (lf 52231030431767)) (node (lf 5436416071) (lf 1135019264605519926) (lf 5436416071) (lf 5436416071)) (node (lf 6241853473) (lf 1022431475763118118) (lf 6241853473) (lf 6241853473)) (node (lf 3309873) (lf 7010609507207108591638) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9664774276) (lf 3391851) (lf 7305793446681575456800) (lf 9664774276)) (node (lf 3154485291) (lf 927836086473228332) (lf 3154485291) (lf 3154485291)) (node (lf 44535523155985) (lf 8486529206778466173004) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584194661) (lf 6493947545257412608012) (lf 7584194661) (lf 7584194661))) (node (node (lf 7674638256168252850316) (lf 116557292929076) (lf 8560136023695180660784) (lf 7674638256168252850316)) (node (lf 11363716799950764785684) (lf 102258474123310) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 103367511432038389123694614) (lf 1144039658134306916) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523800663) (lf 8560009904213916385294) (lf 8523800663) (lf 8523800663))) (node (node (lf 120409073901723) (lf 117656804786262) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548449) (lf 1135009369000722484) (lf 1548449) (lf 1548449)) (node (lf 1135028616763703500) (lf 846759199962005526) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 3211535) (lf 7674692292762348781588) (lf 3211535) (lf 3211535))) (node (node (lf 105014032031895) (lf 981871586225586206) (lf 105014032031895) (lf 105014032031895)) (node (lf 13893214411) (lf 1144039658134208566) (lf 13893214411) (lf 13893214411)) (node (lf 1876069) (lf 1022439173015715888) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 8560226081394077073430) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3440975) (lf 8191147086930162090010) (lf 1204357)) (node (lf 1319057) (lf 8043699237328807100446) (lf 1319057) (lf 1319057)) (node (lf 114912724082829) (lf 7896161328929044070458) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108608413863) (lf 936853182742134846) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11610988683) (lf 3187075) (lf 8191147092427720228900) (lf 11610988683)) (node (lf 90673421184014633310388236) (lf 8043618180232095678508) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14698586323) (lf 9298194954321929224270) (lf 14698586323) (lf 14698586323)) (node (lf 7584211023) (lf 8560081960708442816524) (lf 7584211023) (lf 7584211023))) (node (node (lf 83418980840614172431630340) (lf 963872583764852794) (lf 7969930291925018607676) (lf 83418980840614172431630340)) (node (lf 105015911211163) (lf 1026932871938015278) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564376788) (lf 1022431474018287628) (lf 14564376788) (lf 14564376788)) (node (lf 8389500989) (lf 7305757407988951777294) (lf 8389500989) (lf 8389500989))) (node (node (lf 12684796045) (lf 126451354222597) (lf 12684796045) (lf 12684796045)) (node (lf 117111747289283) (lf 1135024762163740724) (lf 117111747289283) (lf 117111747289283)) (node (lf 69825364418591) (lf 846764697520144416) (lf 69825364418591) (lf 69825364418591)) (node (lf 3440927) (lf 8191048005539336503318) (lf 3440927) (lf 3440927)))) (node (node (node (lf 172037) (lf 3178841) (lf 7969732118148251156512) (lf 172037)) (node (lf 88255274414891845003001860) (lf 9371909846634584522782) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1695823) (lf 9298140900131284402234) (lf 1695823) (lf 1695823)) (node (lf 893027) (lf 1022435876628267088) (lf 893027) (lf 893027))) (node (node (lf 113810124972175) (lf 138547391594503) (lf 8560226089090658467876) (lf 113810124972175)) (node (lf 34637770711055) (lf 8412643133699505373228) (lf 34637770711055) (lf 34637770711055)) (node (lf 102762974726248130400632852) (lf 9298194957620464107604) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584161873) (lf 5903633721598635327502) (lf 7584161873) (lf 7584161873))) (node (node (lf 963857191810515078) (lf 112159112429644) (lf 8191327250706466537534) (lf 963857191810515078)) (node (lf 16980091067) (lf 1026940568519524398) (lf 16980091067) (lf 16980091067)) (node (lf 122610245001371) (lf 1022425976594284558) (lf 122610245001371) (lf 122610245001371)) (node (lf 1148555359906676926) (lf 8117504219226196017166) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 34636831121431) (lf 1144052852877934716) (lf 34636831121431) (lf 34636831121431)) (node (lf 98531217821732469624815622) (lf 954865381221548086) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6376104025) (lf 1022424878559035428) (lf 6376104025) (lf 6376104025)) (node (lf 3309863) (lf 7674584207470803320854) (lf 3309863) (lf 3309863)))) (node (node (node (lf 139271) (lf 3506533) (lf 7305757417884556427296) (lf 139271)) (node (lf 11208507526) (lf 837764092583591980) (lf 11208507526) (lf 11208507526)) (node (lf 131405666967695) (lf 8043735291414593568844) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941675) (lf 6493920523659648335884) (lf 1941675) (lf 1941675))) (node (node (lf 5436088337) (lf 1135001673023848492) (lf 7674737338654227218470) (lf 5436088337)) (node (lf 3691421747) (lf 9371927868729675431980) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 9298185953719744233562) (lf 1761367) (lf 1761367)) (node (lf 2056419) (lf 8117261024846317568014) (lf 2056419) (lf 2056419))) (node (node (lf 10671579275) (lf 1144027564110495822) (lf 8560289163674697580624) (lf 10671579275)) (node (lf 12819325087) (lf 119852807667764) (lf 12819325087) (lf 12819325087)) (node (lf 68725718556749) (lf 1022425976996937748) (lf 68725718556749) (lf 68725718556749)) (node (lf 3211529) (lf 8117288049742616723476) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572614550765582) (lf 837756396002197534) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 5973286981) (lf 116555749425206) (lf 5973286981) (lf 5973286981)) (node (lf 729169) (lf 846773493613166640) (lf 729169) (lf 729169)) (node (lf 3506485) (lf 7305766419586253045782) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2885787659) (lf 3539307) (lf 8191246169420499304480) (lf 2885787659)) (node (lf 3154468875) (lf 1035922479140732972) (lf 3154468875) (lf 3154468875)) (node (lf 7583965261) (lf 9298194953222417596492) (lf 7583965261) (lf 7583965261)) (node (lf 8389501029) (lf 6936696424625011425292) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812127763) (lf 138547391594548) (lf 7674728336952530599984) (lf 1812127763)) (node (lf 65425170161703) (lf 138546787024942) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610110881991) (lf 9372081023002843512934) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986667575) (lf 7674584203072756809742) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805797013) (lf 1035947767908483077) (lf 10805797013) (lf 10805797013)) (node (lf 5570650179) (lf 963882476215304244) (lf 5570650179) (lf 5570650179)) (node (lf 8523604059) (lf 1022431474689376278) (lf 8523604059) (lf 8523604059)) (node (lf 3326223) (lf 8117450179329202356244) (lf 3326223) (lf 3326223))) (node (node (lf 122608365592731) (lf 1144001175226843166) (lf 122608365592731) (lf 122608365592731)) (node (lf 14698537163) (lf 139646433361974) (lf 14698537163) (lf 14698537163)) (node (lf 107598678076773038304280612) (lf 882808887701962812) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178821) (lf 8191345243114743496726) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 7674701303260138422298) (lf 1204359)) (node (lf 11208532131) (lf 9371864810638310735902) (lf 11208532131) (lf 11208532131)) (node (lf 114912724033677) (lf 954865383100809274) (lf 114912724033677) (lf 114912724033677)) (node (lf 1071983720075411622) (lf 1022425980218163268) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 13758505101) (lf 3416479) (lf 8117414159328276348964) (lf 13758505101)) (node (lf 103915728511117) (lf 9371783753541599313964) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430134467) (lf 8043744303011894837332) (lf 14430134467) (lf 14430134467)) (node (lf 7449927727) (lf 8191210129628363997196) (lf 7449927727) (lf 7449927727))) (node (node (lf 1237015) (lf 102262098051077) (lf 8117540273311982485564) (lf 1237015)) (node (lf 9224218816401005428890) (lf 981897974504865838) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 52232909905947) (lf 1044959917515800588) (lf 52232909905947) (lf 52232909905947)) (node (lf 139105000063196) (lf 7674701296663068655630) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 846764701211852940) (lf 1135033558861054054) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 954875284410613892) (lf 119854284357684) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 140202699612367) (lf 1022425977802244128) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178785) (lf 6936696430122569564182) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1220741) (lf 3391835) (lf 7010510433512864399392) (lf 1220741)) (node (lf 1026915284114751620) (lf 9371927861033094037534) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 52232104534031) (lf 9298185936127558189114) (lf 52232104534031) (lf 52232104534031)) (node (lf 909411) (lf 1022438076188426328) (lf 909411) (lf 909411))) (node (node (lf 927820697673220230) (lf 837756401169678366) (lf 7010555472807673069606) (lf 927820697673220230)) (node (lf 91277957943850287122137102) (lf 8412670155297269645356) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 119311307530389) (lf 9372081013107238862932) (lf 119311307530389) (lf 119311307530389)) (node (lf 111225344864161882050265136) (lf 7305586271203111387150) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 2214797333) (lf 1144026463994478597) (lf 8191291225207982391364) (lf 2214797333)) (node (lf 16980091053) (lf 125351842578478) (lf 16980091053) (lf 16980091053)) (node (lf 9224362949183415074970) (lf 1022435872199081998) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1024113) (lf 8560280120191559106574) (lf 1024113) (lf 1024113))) (node (node (lf 52231030448159) (lf 7527046288075924013086) (lf 52231030448159) (lf 52231030448159)) (node (lf 127007486173379) (lf 1135009369000722486) (lf 127007486173379) (lf 127007486173379)) (node (lf 6376071249) (lf 1022438072698765348) (lf 6376071249) (lf 6376071249)) (node (lf 3522861) (lf 8117315072439892623382) (lf 3522861) (lf 3522861)))) (node (node (node (lf 335889) (lf 3506535) (lf 8191201133424225517600) (lf 335889)) (node (lf 126455045701766) (lf 981879282806931500) (lf 126455045701766) (lf 126455045701766)) (node (lf 8191291231262545068174) (lf 8412679180088710447180) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1958059) (lf 8559955859918876213260) (lf 1958059) (lf 1958059))) (node (node (lf 11879456911) (lf 112159112134702) (lf 8560226090190170095654) (lf 11879456911)) (node (lf 3691405331) (lf 9371972904725949218860) (lf 3691405331) (lf 3691405331)) (node (lf 48934106488855) (lf 9371981937213971415130) (lf 48934106488855) (lf 48934106488855)) (node (lf 137454121795762) (lf 6493974567954688507918) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 14698111123) (lf 1035944471454072916) (lf 14698111123) (lf 14698111123)) (node (lf 139650796044446) (lf 139646432886836) (lf 139650796044446) (lf 139650796044446)) (node (lf 14832853205) (lf 1022439171136667668) (lf 14832853205) (lf 14832853205)) (node (lf 3326217) (lf 6494001592850987663380) (lf 3326217) (lf 3326217))) (node (node (lf 122606352326811) (lf 1026907583170330654) (lf 122606352326811) (lf 122606352326811)) (node (lf 7047159881) (lf 1135024762163740726) (lf 7047159881) (lf 7047159881)) (node (lf 827491) (lf 1022421580829409328) (lf 827491) (lf 827491)) (node (lf 3473719) (lf 8191210135125922136086) (lf 3473719) (lf 3473719)))) (node (node (node (lf 10403045515) (lf 3441009) (lf 8191291205416773091360) (lf 10403045515)) (node (lf 11611234443) (lf 837764092583657516) (lf 11611234443) (lf 11611234443)) (node (lf 114912791199888) (lf 9372081008709192351820) (lf 114912791199888) (lf 114912791199888)) (node (lf 8389500973) (lf 8560009903114404757516) (lf 8389500973) (lf 8389500973))) (node (node (lf 14161191059) (lf 7516635141) (lf 8117459201921619902512) (lf 14161191059)) (node (lf 1531963) (lf 125351036895278) (lf 1531963) (lf 1531963)) (node (lf 122609976533143) (lf 1022398488668962828) (lf 122609976533143) (lf 122609976533143)) (node (lf 1024123) (lf 7674593210272011567118) (lf 1024123) (lf 1024123))) (node (node (lf 10403094669) (lf 1135026961791287386) (lf 10403094669) (lf 10403094669)) (node (lf 13624729795) (lf 1144026463994478644) (lf 13624729795) (lf 13624729795)) (node (lf 6376054815) (lf 1044959918186889238) (lf 6376054815) (lf 6376054815)) (node (lf 3277077) (lf 8191291198819703324692) (lf 3277077) (lf 3277077))) (node (node (lf 122608365592719) (lf 86868935229470) (lf 122608365592719) (lf 122608365592719)) (node (lf 1679437) (lf 8043699252721969889338) (lf 1679437) (lf 1679437)) (node (lf 1062977070778040516) (lf 936852083230507068) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3162439) (lf 7010483408616565243930) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335435) (lf 3490133) (lf 8191291202118238208026) (lf 1335435)) (node (lf 12013854883) (lf 8043735266125826129950) (lf 12013854883) (lf 12013854883)) (node (lf 121509793800333) (lf 8412679170193105797178) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129454243881) (lf 1022439174357893188) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 25840603766799) (lf 3539325) (lf 8191210142822503530532) (lf 25840603766799)) (node (lf 8707709976289488486540) (lf 8043699245025388494892) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8043744303020015894674) (lf 8412697198885266473044) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114718439) (lf 8560289126291302236172) (lf 17114718439) (lf 17114718439))) (node (node (lf 84022336846697872777953286) (lf 1135009369605242938) (lf 7674728344649111994430) (lf 84022336846697872777953286)) (node (lf 68723570860085) (lf 1144027563506122798) (lf 68723570860085) (lf 68723570860085)) (node (lf 104576584825608357357895706) (lf 1022405085873045518) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1139548160517701820) (lf 8560145012202737745934) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 990895282450497676) (lf 138547391594608) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1630279) (lf 125351842578484) (lf 1630279) (lf 1630279)) (node (lf 122609976598687) (lf 1022438072430329888) (lf 122609976598687) (lf 122609976598687)) (node (lf 3359011) (lf 8117288050842128351254) (lf 3359011) (lf 3359011)))) (node (node (node (lf 122887) (lf 3539291) (lf 6936768493214165762080) (lf 122887)) (node (lf 56628003282983) (lf 9371972897029367824414) (lf 56628003282983) (lf 56628003282983)) (node (lf 100949364644900102929432590) (lf 9371981919621785370682) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 811051) (lf 1044959922884509788) (lf 811051) (lf 811051))) (node (node (lf 1140973581) (lf 86870479208478) (lf 8560081975002093977638) (lf 1140973581)) (node (lf 62125695688749) (lf 9371900847131911159852) (lf 62125695688749) (lf 62125695688749)) (node (lf 121510599237781) (lf 1026938370301657174) (lf 121510599237781) (lf 121510599237781)) (node (lf 958515) (lf 8191029986742780477454) (lf 958515) (lf 958515))) (node (node (lf 50029859659795) (lf 954876379760590926) (lf 8191291226307494019142) (lf 50029859659795)) (node (lf 69823216705591) (lf 1135033558256893998) (lf 69823216705591) (lf 69823216705591)) (node (lf 6241869901) (lf 1022399588717477908) (lf 6241869901) (lf 6241869901)) (node (lf 3260675) (lf 7010438369321756573716) (lf 3260675) (lf 3260675))) (node (node (lf 34636696870927) (lf 8043555122140730982430) (lf 34636696870927) (lf 34636696870927)) (node (lf 1035941177349128326) (lf 981896874993221686) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6376005665) (lf 792724802137096230) (lf 6376005665) (lf 6376005665)) (node (lf 3457327) (lf 7969786155846221561878) (lf 3457327) (lf 3457327)))) (node (node (node (lf 598057) (lf 3228009) (lf 7969849211738563002400) (lf 598057)) (node (lf 3288670245) (lf 1144008871808188460) (lf 3288670245) (lf 3288670245)) (node (lf 8781650092016033906830) (lf 8412697194487219961932) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056363) (lf 7674521151578461880332) (lf 2056363) (lf 2056363))) (node (node (lf 14026940557) (lf 138547391594542) (lf 7674692308155511570480) (lf 14026940557)) (node (lf 33538661834773) (lf 1135001672419770412) (lf 33538661834773) (lf 33538661834773)) (node (lf 65426780905495) (lf 1035953266137808996) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852564565) (lf 7674566188674247294990) (lf 7852564565) (lf 7852564565))) (node (node (lf 102815008776339) (lf 1144030862511161428) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564849) (lf 963872580610506804) (lf 1564849) (lf 1564849)) (node (lf 139103053717709) (lf 1022405086409916438) (lf 139103053717709) (lf 139103053717709)) (node (lf 3260685) (lf 7674638249566820237332) (lf 3260685) (lf 3260685))) (node (node (lf 105014166282383) (lf 86865042898974) (lf 105014166282383) (lf 105014166282383)) (node (lf 6107537483) (lf 1144034160575987766) (lf 6107537483) (lf 6107537483)) (node (lf 1876195) (lf 1022431476434206768) (lf 1876195) (lf 1876195)) (node (lf 3440955) (lf 7674737329858134196246) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13624369291) (lf 3391859) (lf 8191345248612301635616) (lf 13624369291)) (node (lf 1417261) (lf 981879282806997036) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 963883577471844430) (lf 5839167571) (lf 5839167571)) (node (lf 15906676909) (lf 8191093036038052151308) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013756563) (lf 138547391594550) (lf 8191291214212866113584) (lf 12013756563)) (node (lf 94905178124558541550665754) (lf 918836583665713198) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 999917878962077846) (lf 1022407284762116108) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2072827) (lf 7010555459613533536270) (lf 2072827) (lf 2072827))) (node (node (lf 14832328845) (lf 1035953265466703877) (lf 14832328845) (lf 14832328845)) (node (lf 55531042021443) (lf 981901273039798324) (lf 55531042021443) (lf 55531042021443)) (node (lf 52232909938767) (lf 1022424877887946778) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211543) (lf 5903651740395191353366) (lf 3211543) (lf 3211543))) (node (node (lf 8191210140627843104910) (lf 7822257243650597011486) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 44535388872717) (lf 9298077849736501100602) (lf 44535388872717) (lf 44535388872717)) (node (lf 1892455) (lf 990895278759051324) (lf 1892455) (lf 1892455)) (node (lf 3342663) (lf 8191075029336124031002) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 548899) (lf 3490125) (lf 6936768489915630878746) (lf 548899)) (node (lf 1297054836638023696) (lf 9297996769550045495326) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 100344827939109294114947084) (lf 8486430117691059191866) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108203214782563847118798886) (lf 1130531062436134972) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 6936768495413189017636) (lf 81000834017446539126980612)) (node (lf 33538124849165) (lf 7527109346167288709164) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107586627) (lf 9371927887421373104206) (lf 6107586627) (lf 6107586627)) (node (lf 1957999) (lf 7674638245168773726220) (lf 1957999) (lf 1957999))) (node (node (lf 46732801155093) (lf 927843786880041018) (lf 7674701321951836094524) (lf 46732801155093)) (node (lf 103916399648923) (lf 1135009369000722478) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973401625) (lf 1022421578413490188) (lf 5973401625) (lf 5973401625)) (node (lf 8389566557) (lf 8191147080333092323342) (lf 8389566557) (lf 8389566557))) (node (node (lf 12684894349) (lf 1135032459349426276) (lf 12684894349) (lf 12684894349)) (node (lf 97926681115941660810297348) (lf 1144030862041055284) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 69825364451359) (lf 1022408385615937568) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244315) (lf 7674539171474529533974) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7158066364012550996100) (lf 3473751) (lf 7231862355198526914592) (lf 7158066364012550996100)) (node (lf 55528894308389) (lf 8043744273325080887326) (lf 55528894308389) (lf 55528894308389)) (node (lf 8707854109071898132620) (lf 8412697184591615311930) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13282160193960214593576) (lf 1022439174492110918) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 81605370651179753903570950) (lf 3473791) (lf 7969930278730879074340) (lf 81605370651179753903570950)) (node (lf 26941189316623) (lf 9371864818334892130348) (lf 26941189316623) (lf 26941189316623)) (node (lf 48933972254741) (lf 1026937270790029396) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856913489) (lf 7674512145478718750734) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 963857191810515078) (lf 981896878013235276) (lf 8191291221909447508030) (lf 963857191810515078)) (node (lf 16980091067) (lf 117655261069358) (lf 16980091067) (lf 16980091067)) (node (lf 122610379350171) (lf 846754801915494414) (lf 122610379350171) (lf 122610379350171)) (node (lf 140204511707358) (lf 8117459183229922230286) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 34636831121435) (lf 1144052852273938437) (lf 34636831121435) (lf 34636831121435)) (node (lf 56630687948871) (lf 139646433361972) (lf 56630687948871) (lf 56630687948871)) (node (lf 1144036915530088606) (lf 1022413883442593828) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3162407) (lf 6936714444521079078934) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1237127) (lf 3391845) (lf 8191147090228696973344) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 9372080983420424912926) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912858267791) (lf 927853680941187148) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941731) (lf 7010402336126691033100) (lf 1941731) (lf 1941731))) (node (node (lf 3288473613) (lf 963864887317676076) (lf 7969849215037097885734) (lf 3288473613)) (node (lf 11879686289) (lf 8486484153190006341676) (lf 11879686289) (lf 11879686289)) (node (lf 972894631594852500) (lf 9372081014206750490710) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 811059) (lf 6936669404126758780942) (lf 811059) (lf 811059))) (node (node (lf 10404368998033136959498) (lf 1135020364721520718) (lf 8191327260602071187536) (lf 10404368998033136959498)) (node (lf 69823216672815) (lf 102258474139700) (lf 69823216672815) (lf 69823216672815)) (node (lf 6241820749) (lf 1022413882368851988) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 6936696429023057936404) (lf 3547567) (lf 3547567))) (node (node (lf 52231030431759) (lf 9371720695450234617886) (lf 52231030431759) (lf 52231030431759)) (node (lf 5973286983) (lf 1144026463994478646) (lf 5973286983) (lf 5973286983)) (node (lf 761937) (lf 1022435873809694758) (lf 761937) (lf 761937)) (node (lf 3375413) (lf 7674692293861860409366) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1138699) (lf 3441003) (lf 7674728328156437577760) (lf 1138699)) (node (lf 3959791659) (lf 954857684640104492) (lf 3959791659) (lf 3959791659)) (node (lf 5436465225) (lf 1026932872743518284) (lf 5436465225) (lf 5436465225)) (node (lf 8389533805) (lf 8559982881516640485388) (lf 8389533805) (lf 8389533805))) (node (node (lf 1204243) (lf 126450682724357) (lf 8117423173124600873008) (lf 1204243)) (node (lf 11363716796102272647188) (lf 116553870114862) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610110882003) (lf 9372081021903331885156) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800631) (lf 6493992582353198022670) (lf 8523800631) (lf 8523800631))) (node (node (lf 120409073868947) (lf 1135024762768031830) (lf 120409073868947) (lf 120409073868947)) (node (lf 1450145) (lf 1144016568389681204) (lf 1450145) (lf 1450145)) (node (lf 1826911) (lf 1022420479572934678) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 7674701299961603538964) (lf 3244303) (lf 3244303))) (node (node (lf 122606218076311) (lf 1026907583170379806) (lf 122606218076311) (lf 122606218076311)) (node (lf 13758980291) (lf 126451354222646) (lf 13758980291) (lf 13758980291)) (node (lf 59930430971941) (lf 1130525564072607792) (lf 59930430971941) (lf 59930430971941)) (node (lf 3547567) (lf 8117540252421261557782) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 8560081968405024210970) (lf 1335429)) (node (lf 1335331) (lf 8412634118803669221406) (lf 1335331) (lf 1335331)) (node (lf 112713566560397) (lf 8043735281518988918842) (lf 112713566560397) (lf 112713566560397)) (node (lf 1071984270166999238) (lf 1022431477373730878) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 13758472331) (lf 3219847) (lf 8560081973902582349860) (lf 13758472331)) (node (lf 90673421238057828838834188) (lf 8412553061706957799468) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14295916739) (lf 1135020364117442638) (lf 14295916739) (lf 14295916739)) (node (lf 7584210991) (lf 7010609501709550452748) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182981059645284720644) (lf 963872583899070522) (lf 8117504244514963456060) (lf 10182981059645284720644)) (node (lf 9224227824150620029098) (lf 112157702848558) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1794139) (lf 1022435872064864268) (lf 1794139) (lf 1794139)) (node (lf 8389369917) (lf 7674692289463813898254) (lf 8389369917) (lf 8389369917))) (node (node (lf 14832279693) (lf 126452763590758) (lf 14832279693) (lf 14832279693)) (node (lf 125907840311491) (lf 1144031961552699444) (lf 125907840311491) (lf 125907840311491)) (node (lf 122610245099727) (lf 1022420480244023328) (lf 122610245099727) (lf 122610245099727)) (node (lf 3473695) (lf 8559982887014198624278) (lf 3473695) (lf 3473695)))) (node (node (node (lf 303109) (lf 3211609) (lf 8191093047033168429088) (lf 303109)) (node (lf 125905692565667) (lf 8412697169198452523038) (lf 125905692565667) (lf 125905692565667)) (node (lf 52232238784583) (lf 9371927876426256826426) (lf 52232238784583) (lf 52232238784583)) (node (lf 1007725) (lf 1022438075651555408) (lf 1007725) (lf 1007725))) (node (node (lf 113810124955787) (lf 774706006386376734) (lf 8191327236412815376420) (lf 113810124955787)) (node (lf 91276186993368266130636814) (lf 9298086849239174463532) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 102762974726246480931749908) (lf 9371981933915436531796) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584161841) (lf 6493929531958414721038) (lf 7584161841) (lf 7584161841))) (node (node (lf 1677910037) (lf 112159246647372) (lf 8560280146579838173246) (lf 1677910037)) (node (lf 1548461) (lf 119854284357678) (lf 1548461) (lf 1548461)) (node (lf 9224371956933029675210) (lf 936826794463068174) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8523849841) (lf 8191291195521168441358) (lf 8523849841) (lf 8523849841))) (node (node (lf 52229017165847) (lf 774706000413687838) (lf 52229017165847) (lf 52229017165847)) (node (lf 98531217821735768226848774) (lf 981886979388424246) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6376104017) (lf 1022425978070679588) (lf 6376104017) (lf 6376104017)) (node (lf 3375405) (lf 6936723451720333836310) (lf 3375405) (lf 3375405)))) (node (node (node (lf 204807) (lf 3408231) (lf 7674692299359418548256) (lf 204807)) (node (lf 126455045701766) (lf 918828887084220460) (lf 126455045701766) (lf 126455045701766)) (node (lf 122609439694991) (lf 954875278705459276) (lf 122609439694991) (lf 122609439694991)) (node (lf 1958115) (lf 7231790286609372577804) (lf 1958115) (lf 1958115))) (node (node (lf 5436219409) (lf 1144008872412823596) (lf 8560181054193896308774) (lf 5436219409)) (node (lf 3959857203) (lf 8486529189186280128556) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721043) (lf 9371972930014716657754) (lf 52232775721043) (lf 52232775721043)) (node (lf 1859795) (lf 8191048001141289992206) (lf 1859795) (lf 1859795))) (node (node (lf 12550660251) (lf 981901276059746388) (lf 8191345279398627213400) (lf 12550660251)) (node (lf 17114325179) (lf 125351036895284) (lf 17114325179) (lf 17114325179)) (node (lf 12839492372788973043788) (lf 1022431474555158548) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3227913) (lf 8560009907512451268628) (lf 3227913) (lf 3227913))) (node (node (lf 86441664369572064459407374) (lf 918821190502826014) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 7047028805) (lf 1135023662652096566) (lf 7047028805) (lf 7047028805)) (node (lf 5973352481) (lf 1022420481317765168) (lf 5973352481) (lf 5973352481)) (node (lf 3522869) (lf 7674701301061115166742) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1812062219) (lf 3285391) (lf 8560181050895361425440) (lf 1812062219)) (node (lf 3959775243) (lf 94565516607532) (lf 3959775243) (lf 3959775243)) (node (lf 114912858316945) (lf 9371981929517390020684) (lf 114912858316945) (lf 114912858316945)) (node (lf 7315693645) (lf 7010483400919983849484) (lf 7315693645) (lf 7315693645))) (node (node (lf 10134659219) (lf 102263641554998) (lf 8117450194722365145136) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 139646432870446) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610110881943) (lf 1144052852273938544) (lf 122610110881943) (lf 122610110881943)) (node (lf 13798732086115580952630) (lf 8560027918612425900046) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 10805797005) (lf 1035947770123173978) (lf 10805797005) (lf 10805797005)) (node (lf 97322144410151951708749891) (lf 981896874993221684) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6376087583) (lf 1022435872735952918) (lf 6376087583) (lf 6376087583)) (node (lf 3178773) (lf 8191237155624174780436) (lf 3178773) (lf 3178773))) (node (node (lf 105014031999119) (lf 837756396002263070) (lf 105014031999119) (lf 105014031999119)) (node (lf 13893197963) (lf 1144052852273938486) (lf 13893197963) (lf 13893197963)) (node (lf 107598678076771388835266596) (lf 1022424880169648188) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195205) (lf 8560289131788860375062) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 7969849208440028119066) (lf 1335431)) (node (lf 11476967587) (lf 8043708244528061857822) (lf 11476967587) (lf 11476967587)) (node (lf 130306960662733) (lf 9298113878533520130106) (lf 130306960662733) (lf 130306960662733)) (node (lf 1908841) (lf 1022431477776384068) (lf 1908841) (lf 1908841))) (node (node (lf 13758734477) (lf 3441021) (lf 8191201135623248773156) (lf 13758734477)) (node (lf 6936768500368374268044) (lf 7600977387255553949740) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430134419) (lf 8412679184486756958292) (lf 14430134419) (lf 14430134419)) (node (lf 8523735119) (lf 8117450174931155845132) (lf 8523735119) (lf 8523735119))) (node (node (lf 30238650343447) (lf 102263507779642) (lf 8191327249606954909756) (lf 30238650343447)) (node (lf 9224227823600260169882) (lf 1035941170838618158) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232909840411) (lf 1022398488803180558) (lf 52232909840411) (lf 52232909840411)) (node (lf 139105000063164) (lf 7969849201842958352398) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 990879889287708812) (lf 1135033558995271782) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1026932878448541828) (lf 1135026961187029044) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 122610245034143) (lf 936836690067718176) (lf 122610245034143) (lf 122610245034143)) (node (lf 3211553) (lf 7010483406417541988374) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1351813) (lf 3440987) (lf 7674593220167616217120) (lf 1351813)) (node (lf 125355869642884) (lf 8486529181489698734110) (lf 125355869642884) (lf 125355869642884)) (node (lf 52232104501263) (lf 9371972912422530613306) (lf 52232104501263) (lf 52232104501263)) (node (lf 909387) (lf 1044959922616074328) (lf 909387) (lf 909387))) (node (node (lf 927828394321764486) (lf 1026907585519583262) (lf 7674638259462424887334) (lf 927828394321764486)) (node (lf 91277957943849737030778894) (lf 8486457131592242069548) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510330785989) (lf 981902374027870294) (lf 121510330785989) (lf 121510330785989)) (node (lf 974965) (lf 7674521152677973508110) (lf 974965) (lf 974965))) (node (node (lf 5972893717) (lf 1144026464464650316) (lf 8191345268403510935620) (lf 5972893717)) (node (lf 1564735) (lf 1135032458745249838) (lf 1564735) (lf 1564735)) (node (lf 9224371956382669815962) (lf 1022438071222370318) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162371) (lf 8560289127390813863950) (lf 3162371) (lf 3162371))) (node (node (lf 17044242358287) (lf 7600833264370896437278) (lf 17044242358287) (lf 17044242358287)) (node (lf 127008023044291) (lf 1144016568389681206) (lf 127008023044291) (lf 127008023044291)) (node (lf 778329) (lf 1022439172210409508) (lf 778329) (lf 778329)) (node (lf 3359023) (lf 6936768487716607623190) (lf 3359023) (lf 3359023)))) (node (node (node (lf 598033) (lf 3539303) (lf 8560136014899087638560) (lf 598033)) (node (lf 2751782949) (lf 1026915279751725100) (lf 2751782949) (lf 2751782949)) (node (lf 8781587041621250719886) (lf 963882477960216652) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1859787) (lf 6493929530858903093260) (lf 1859787) (lf 1859787))) (node (node (lf 14026940559) (lf 119855827861550) (lf 8560289140584953397286) (lf 14026940559)) (node (lf 12550824099) (lf 1035922479812231212) (lf 12550824099) (lf 12550824099)) (node (lf 47834326425623) (lf 1135026961187209306) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389566565) (lf 6936696425724523053070) (lf 8389566565) (lf 8389566565))) (node (node (lf 12550627467) (lf 116557158940756) (lf 12550627467) (lf 12550627467)) (node (lf 1564861) (lf 918836583665713204) (lf 1564861) (lf 1564861)) (node (lf 139103053766861) (lf 1044959918052671508) (lf 139103053766861) (lf 139103053766861)) (node (lf 3178765) (lf 6936768486617095995412) (lf 3178765) (lf 3178765))) (node (node (lf 88521357582479) (lf 86868935163934) (lf 88521357582479) (lf 88521357582479)) (node (lf 1663051) (lf 1026940568519524406) (lf 1663051) (lf 1663051)) (node (lf 843875) (lf 1022424879364341808) (lf 843875) (lf 843875)) (node (lf 3522871) (lf 8560145016600784257046) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11476787339) (lf 3457393) (lf 8560226086891635212320) (lf 11476787339)) (node (lf 12550758563) (lf 918828887084285996) (lf 12550758563) (lf 12550758563)) (node (lf 14027440272) (lf 954876378217087054) (lf 14027440272) (lf 14027440272)) (node (lf 7315497005) (lf 6125057699778824273932) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403111059) (lf 8926396470) (lf 8191246178216592326704) (lf 10403111059)) (node (lf 34638710399003) (lf 7516635182) (lf 34638710399003) (lf 34638710399003)) (node (lf 999917878962176198) (lf 1022399588180606988) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1040507) (lf 8117315068041846112270) (lf 1040507) (lf 1040507))) (node (node (lf 12684845205) (lf 1135026961925505114) (lf 12684845205) (lf 12684845205)) (node (lf 14161600707) (lf 981897974504865844) (lf 14161600707) (lf 14161600707)) (node (lf 8523604047) (lf 1022405086678351898) (lf 8523604047) (lf 8523604047)) (node (lf 3293461) (lf 8560226080294565445652) (lf 3293461) (lf 3293461))) (node (node (lf 7010483411371519295630) (lf 1134993975837900830) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 51132458688581) (lf 8412634134196832010298) (lf 51132458688581) (lf 51132458688581)) (node (lf 1062977070778040484) (lf 1022431477239513148) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3211591) (lf 7674566195271317061658) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597579) (lf 3539285) (lf 8560226083593100328986) (lf 1597579)) (node (lf 12013887651) (lf 8412670147600688250910) (lf 12013887651) (lf 12013887651)) (node (lf 130305886822541) (lf 8486466146488078221370) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129454227529) (lf 1044959921273897028) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 43432789811215) (lf 3359103) (lf 7674728330355460833316) (lf 43432789811215)) (node (lf 8707709974640019669132) (lf 8412634126500250615852) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1744981) (lf 8486484175180238897236) (lf 1744981) (lf 1744981)) (node (lf 16040911055) (lf 5534689832924518449166) (lf 16040911055) (lf 16040911055))) (node (node (lf 84023517438318590189256710) (lf 1135009369000722439) (lf 7674737351848366751806) (lf 84023517438318590189256710)) (node (lf 68723570860077) (lf 981901273039798318) (lf 68723570860077) (lf 68723570860077)) (node (lf 104576584816600607743361050) (lf 1022407284896333838) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2089087) (lf 7305793436785970806798) (lf 2089087) (lf 2089087))) (node (node (lf 990895282853150860) (lf 138546787516423) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 47834058006599) (lf 1144039658134208564) (lf 47834058006599) (lf 47834058006599)) (node (lf 140202699579551) (lf 1130524463487221792) (lf 140202699579551) (lf 140202699579551)) (node (lf 3522851) (lf 8191075027137100775446) (lf 3522851) (lf 3522851)))) (node (node (node (lf 188423) (lf 3342685) (lf 7010555469509138186272) (lf 188423)) (node (lf 56628540153895) (lf 1035914783230836766) (lf 56628540153895) (lf 56628540153895)) (node (lf 100949364644899552838074382) (lf 1135009369001164858) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1007691) (lf 1044959923018727518) (lf 1007691) (lf 1007691))) (node (node (lf 2214731791) (lf 1134993976442454046) (lf 7674692302657953431590) (lf 2214731791)) (node (lf 62125695672361) (lf 8043744281021662281772) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311307415701) (lf 1035945569556414550) (lf 119311307415701) (lf 119311307415701)) (node (lf 974947) (lf 8559964868217642598414) (lf 974947) (lf 974947))) (node (node (lf 50029859659787) (lf 981897977524863054) (lf 8560226107782356140102) (lf 50029859659787)) (node (lf 34638576082975) (lf 1144040757645852718) (lf 34638576082975) (lf 34638576082975)) (node (lf 8389369947) (lf 1022401787740766228) (lf 8389369947) (lf 8389369947)) (node (lf 3293443) (lf 7674521155976508391444) (lf 3293443) (lf 3293443))) (node (node (lf 52228882915343) (lf 8412490003615593103390) (lf 52228882915343) (lf 52228882915343)) (node (lf 1035945575395639430) (lf 1026932871938015286) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 778273) (lf 846767996055027750) (lf 778273) (lf 778273)) (node (lf 3506479) (lf 8117360108436166410262) (lf 3506479) (lf 3506479)))) (node (node (node (lf 79791760605869320014184452) (lf 3309929) (lf 8117423164328507850784) (lf 79791760605869320014184452)) (node (lf 7046766629) (lf 94561624293420) (lf 7046766629) (lf 7046766629)) (node (lf 1712209) (lf 981896876469731404) (lf 1712209) (lf 1712209)) (node (lf 1663147) (lf 8117243009348296425484) (lf 1663147) (lf 1663147))) (node (node (lf 11879587985) (lf 138547525812270) (lf 7969840213335401267248) (lf 11879587985)) (node (lf 33538661720085) (lf 1144008871808729132) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038939215151174) (lf 9298194966416557129828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852564533) (lf 7969714093854136991758) (lf 7852564533) (lf 7852564533))) (node (node (lf 120407194820755) (lf 1144030862041055239) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564833) (lf 981886979388424244) (lf 1564833) (lf 1564833)) (node (lf 14832804045) (lf 1022407285433204758) (lf 14832804045) (lf 14832804045)) (node (lf 3293453) (lf 8117360107336654782484) (lf 3293453) (lf 3293453))) (node (node (lf 122606352326799) (lf 837756396002246686) (lf 122606352326799) (lf 122606352326799)) (node (lf 6107553867) (lf 1035953265466703926) (lf 6107553867) (lf 6107553867)) (node (lf 1892579) (lf 936845487771353136) (lf 1892579) (lf 1892579)) (node (lf 3473723) (lf 7969930271034297679894) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7453250302387237781643) (lf 3424627) (lf 8560289137286418513952) (lf 7453250302387237781643)) (node (lf 24741897609229) (lf 1026915279751790636) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 9298122896727891165262) (lf 6107603027) (lf 6107603027)) (node (lf 16980484301) (lf 7674593209172499939340) (lf 16980484301) (lf 16980484301))) (node (node (lf 14161240211) (lf 138547525812278) (lf 8191345257408394657840) (lf 14161240211)) (node (lf 94905178124558541550600218) (lf 954865381221548078) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 999917328870719638) (lf 1022408384273760268) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2089211) (lf 7231916388498450808846) (lf 2089211) (lf 2089211))) (node (node (lf 14832607387) (lf 1035953267547095140) (lf 14832607387) (lf 14832607387)) (node (lf 46734412161093) (lf 1026937269984591924) (lf 46734412161093) (lf 46734412161093)) (node (lf 69825364451415) (lf 1022431474957811738) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227927) (lf 6051225692985136201750) (lf 3227927) (lf 3227927))) (node (node (lf 8191210140627843072142) (lf 8043618172535514284062) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 51132727140365) (lf 9371864826031473524794) (lf 51132727140365) (lf 51132727140365)) (node (lf 65427989127239) (lf 1022438074309378108) (lf 65427989127239) (lf 65427989127239)) (node (lf 3375437) (lf 8560009910810986151962) (lf 3375437) (lf 3375437)))))))
set_option maxRecDepth 524288 in
private def p35062 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8cc14d52938baa175c66f529187b2118421d528f89fa13e41bb83bca51b122c26343ef87de02bc03f44b7896e1b52945c48d0da94a2600b8232a0b3416476c843120b53fee7fd8f9d036e3b82943c5d70d2a1bac1228606a50b478c15852838f8e0b8a940c11b0fa7222c3e982f0a4ff1f2c3d9c8790f6549f61ef9162a4f700d40198194a2db09ac8b6480f90f2203a274c4e90da949e616d86d4a4ef1bec135833905f5212e42588790f9549d6424888b0f6149ce82d85cd20b949c63de87dea327464c36547b791421eda937c2571b9549b68e6840490a32144445880ca4d7142c27b526990f2212a3a7c8870e9e017a933c8491116225a932c4ed09e207fa3bdc88d0ef521f644a887d0d951dc64478770a4c729cc18e8a949b3f16fc6cf52618f8a21043b5525f81d2047a640c5690ad615b46404c7b98f632ec2b88c8698f715cc2bb8c7a98a3497c29d853d18a1497e6308547194549761a38b06a4972ed49258beea4b71b8c3758beea4b30b3c1688b52a4af222c3e952558dbe21fe445887f0d9520c644388308ec722343b151ef8dc61a4427d84f90ace0e7439191ef0c09494e42987dea4a30ce45f751d98dd2137c8ec86048eb3223c3ac524f81be0192926c33d24970d0457c524981c20192923c759111e1df2922c03f0efa047a921d16f0fa1490606b80648e3b1bf42b0871ca47f487c29a86610936126413a923d84e2009a8c2c14f230948ee16c82d723e1209637c82d1028245fc28d878f8fc61f9c41e44e38f1e10f42e685d309c60734412888b0f191e3e406880f111621e4412878f09c617440e652398dfe1a74394521d8dda48728e7c701239d48de37e85610e2948d64458824a2af12348ab52338d1a118c3218865087148c64218810a45f038c032522d8fce1f8a915c7d510a721e442951d58c8647543ef52298df60b4419d82faa44f0b2c36a5225a3162242911c4830ad21462910c6fb028215bc28e4809914220228edc5d723b5487e32b86cf0a69487608d82f2a4370e9c302521987ca108290bc3e9091a154429a51f58e06456c18a915d05ae0b648fa4785911a1e1290ac79b0ea31d4402f515b8e06197c13b827922b521964328895101547ce24184e090d321a432148938e061b4c16b82d923e614da3a1c7431125484e1c98420a41f1a0c907521184e60ca4907c097053920ce45088328e33158438c520d865a1c0c33f85630e35482e0518f1aa41303dc09652078a061382247c48f0922009a902c70306a61cb2901c70302ca47aa900c3b908ba114c06b80b08c13175c30448638bbe1a7c1dc8614849f177c2f1824e8e931d244318642a3ff190c1588865112a1ee28fec6431122228443151fba2ce465a41dc83b22be465a3a2c745107547e604b829ea3ef225441a51f587e647ce1f88026a3e30fac1f38026a313462441a51efa3c222928f6c5e10bc6009a8f5c4930b2614da402c879100946be34191aea3d311fc2a08518a3cf177433c85f6a3cb087412a47c18bba19f48d747478e8e1f028f1c7bb23c3222c42851df84d60ac28eec265057a0ac28b2d1650c85476e1d38608a3b3214c43c8826a38b1c8c8e282b0a3af190c41c91d590f221a2151c2a30875474e13582d10605474623e84dea39f154c38a51cd906622843ff51cb8d661ab48815009817202dc03a80d301aa40fc7dc81a32011472641988a111211ef643c87bca38f1bdc1358341056e1c8c8e2c7bd10f2229a093c0b90036049a8e1c0ef02251d464378750a3830dc41de51bf806e0854119424d809209328dec771111e1e5a8ddc4930a6146e60628206a36f03d407986d4a36b139c36a51b3806a01928d8c5dd0bc20e5a832d06520de0f0c834506587920f3c83251af8e0609cc33051ad809201928d5c52d0cc113ce27986d4a353110c23b51a7809601928d2c6290465468e35786b320ed46862ef919f8dfe1b523d0c88f0f41094e02482528feb22343fa41cf8606073c3edc7db112a1e2a8cec6f50fb2147417e88330d7a1d2444887108fb31bd43ec87e10e921d14448883b0a36147435d86310e21466e19f80a30395466637e86790e2d465e37b86e706921c8a8cac62d0e2222443a487d910f60bec31e86ca8c5b18b431986cb05f6464e43f888b0fb946461a69186a31f201c321874510d5463623e850309bd462e45087d8a3131d0c451515988c20f642035107a2b214da882c3b3004d3a3e8828e8f07fa441a8c3c703230b09cc1918312a2d7175436f867122d545f637e8681066a1c5a8b4d1690e92461467486fd066645f22fac5dd0be946163988ceaa2e71c041f48534a2d333ac8b9833319d620cc8b49180a3071bf433f871aa3031bf438c51698dee156c668856d22d145f638b867919ba19fc63586630e3220543ff85390ac2156c6558cd10dba11fc1c083dd080a173425551698ac245a48be517f82820c0a8bec5390ab6158c6688c6b07ba14628bdc13b023607228bcc7010926163c1f6852ea2ef1c04249858f07da14da8bac5dd072617ea8b9c73119d145c6451916f912a1f6a8b6c2cf05f545ae11485eea2d311fc65551678c86228c8b2c89510c9094616b8250a2c71be423f85430a31458637c814105fd227e450889ea2bf1d14454515d8a6a1b4c18a515b8a6a456624c849b004d455e2a9852ea2ab15c41ec83a70871) (ReplayFast.packedGroup 6 0x4bfe39c8764a5fb20d45d952138cf6484a97dc07501654be633c9236a5ef14f41ee886ca5eb1544979c48d0a5d4bc629e92d0a5df0b3c18152ed8aa64bae1999180a5d317ac973c4ab103a2132972c55b0e294b8e1999198a5c319ec1c985f4a5bf19fc2ab8714a5bb118444051c78ace15ec2bc91c6a5b7035c05b52cf87be4b3c8b152d9901e20e296bc67f0aba1c528c1c56323054b5633f85630e294b4e241854525a30f7428c52cf9072203c21d52c98b3616445e48bd9014614ec9668839101e4a445e1867f25921c52966c47f25970f7c28c52c98a72166c2c88bc917b2028c23f83df0a324b1e41c880f2522158c5e152c5858e0192961c4ab2583206441b52bf892614dc36a84ff01fa049295cc5d308794a5e19b834f17664a5618e8711244a21da945c0f702494a0e1ee851ca4bf1d34162c7c5058948fe27e84f7092e0492919c4930a5d488e1c085eaa43719b4388520184d60c0a8e3d1c717d947e63508726a3df203491a84dea3d3035405b51dd84ca218222ac65308a947661b883bea3a721fc41b851aa38f1c9c3508bc8a38b1cdc3a0519586661c5a423c3dd108d45fe36f928289c715e4271516d8dee47ba8aec69f24014556380923ea20f0f6491950098dee4712450c1a12011073e37d81ce912b1bd48ca488f84ce4ae203cc04500f122362ee92949117175c8ec482586762092317c701220d18b6317862c91131ba490d48878d32471a442c70322b9220e37d917e91031a4c8aa487b8dee4a5a43cc701251521de37d916c90df00fc92f486d8df2488a435c68f23b9049e023812690d31a0c8fc485d8672474a423c6f923d10bfe37d82fe8bd717542f54109805a0422302c5d70c0908b6017822c845700bc115438980620e221c2c03107090e0e0188382870f00c41c340878056021a041c02b010502160158084811300ac0444121807e048208fc03f023d047601f811c821b00b408640a5807a0292054c03d0151029e01e80a6815700f405542478082091a124c0410491043e016810e871700c41c5424b8082092a085c02d02150eae02183aa875b010c1d643a980860ea21d8c04307610ebe02183ae8c0f175c3034801912a200240bc895102d210e44a88468fd322843f4475591421d523a9c8a10ea5208645088208e7b21bc39e47a390de1e8a3aec86f0eb91da643787688ff721bc3fd473b910e1cea3fcc88710b91fc644387f08f57221c3d5477f910e1dfa3b9c8870ee51f9e44387f884271f9c10947d78fce1f5a3e7c7e70f9d1ed63f387b48f271f9c3c94829908620a240ec8431039201e42188068f23210c3c8486190f221a2424c87910ed0dbe445836e8f93222c3e44819911620623f2c88b10911bbe3f286ee907f1f9441f47f38fca1fca42fc7e510c11ff63f287fc9083210442f47c590821f123d6c8410f591e9642087a48e73223c39c47ef911e1fba39bc88d0e6d1e9e44687a68ddf222437746cb910a1b2a433c8830d951fae44086ca8fd321ec365464390da190a3cfc86b0c851e76433864286df1fac1b747558fd20dba109c79f04251d4e3ce821280bf1d5402f474d8ea6017a3a5c74d00bd1d063a5805e80131d04004473d8e7a002239fc73f00111cee39d80088e731ce400452bd870219bc36e840901020a7c11185ee8fc71f8c3f392bb91561c8a41ac5870686050417e86c90dee0bfc32086c30c721c8c4518895106a148217dc6fb05f50c0e37d830285fb1bec17e43018df60c02388c6f50e211c8e37b87228a3b1be428e45218df2148228cc6f90a31146e37c851a8a3f1be428f45ed8baa17b22f7c5d50bdd11060258440a53f011494f52118d0648428c2c7032309479602491e48e331bf438c51c3806a470a8e0c04b238148260239208a3d71c048f551bb8e0246ea12ac04904a90efe02583be877b012c1de43bb80960eea1e0c04b07811cae37f872a8e531bfc39447278dfe1c9a396c6ff0e59094602482508a671c0429945318e0214c218bc703062d14de38085368a5f1c0429745358e0214d28abc70122ad08862f1822086f317841bc40b5808a02d205cc045017118562ef86148253011c094412d808e04b2095c047025502de02280b68163011405840b3808a02ca04cc0330131044e01a8112824b011c09245f78bba17da2fcc5dd0bf1184e2ef86128c23177c308460f8bbe183a118c037046108de01b8236846700dc1194235806e08d21cbc039072d0e5601c8394873300e41cc439b80720e6a187c703061d0c46381831086271c0c18943158e060c522fdc5dd0bf51c6e37e871a8e2f1bf438b47158dfa1c5294ec6f525394a6637a9298a42f1c0490b5289806e4a2290fc701243d093e024824ea36300e48d852b9863e4ada432c8650c854ade0a087d922c14ad61a78bb2a52f0d2c2c692968e6f1cdc00452b38e622fb2958d271056d4abe593811b13ad01e6058807700f21982956c05f02121dc43a650d58d5e1acc86a52ab877e17841bb86d4a5531b5408092a0a54f196413c82770daa4a9624a8497004d4a8e951904f0b9a4142951c5d30ba24432950c6590cae01fc8f6515f833e0664039809890231bdc34b843b0e46457c408444188820dd41de529f80f202ca94ec6f90df630b294dc67104520a2a94cc6f90dee336a947d28f009613f294bc6950dc61c8a94ac5e30cb2)) (q (ReplayFast.packedGroup 6 0x1b7423e84ab1036205493488210bd6137c30b839d0c1d4cb637e85df0cf24c9c38a85230da94b264fa856717da4b545e1823d060a1a7c5ec85a7108e0ee441c883d0c1e49a491686170c524bf45f092c90e2d4c0e5e68af717d6159c2cd859517a62f64241850325aa2f0c97b8837246a4c0c35b86dd09be2f84995c39d261b18a495a530397862f345ec8f29261a2f843149302a6531d1428d4af78ace1cc45f692390b3616541a7833717a62f6457b8bb3090614fc0a0826b0a3620f49169161063a2d42991c48d09854c3e31486f309da4c1430952c782b647d2182d32317d64b1c96f8bc3047a2f241828bed0d2e1c042b385df13ea16ac24986d5264e2f849768bcd0a164c3a976c66f08c20f642a38381080a1ffc40492ed25214c9e3148679233217dc1989325843208c2991c30525654c860ad832523e94c7631486f30a02137c1ce92b58c1e184c3228f0d849a08542fb44d786e20eea182d2c70b222f4c11e92391792177c98e8be1060a135c5f54305866e4b7c5e1846107b24a5c5e691cf0aa621e4340918105962a0418c83051766099c17d918b1e194a5e33785030dba11f42a384dd870212ac20288051035135e11e92c70b224c745f085d517a648e419b85670bbe1b5c94b92b515ee09ac4fa8bc901461a6c24688790aaa137416593230606073c3ef87e109ae203c3c89320a52f4b1c57b823d0b224c745f086d70cda48e45e68549252e2d4226ecaf704d627d45e480a30d361bd424688790596155426e93238276485c29a8bc308e20fcc2a5846101723cb226ec303039e1f7c3ee87e1101e21fc3c884dd26434ae40e5531f9052219a98ec69d263718a4307861126330eec012824ca62f122c2615315a45a2f8497e9198a58f16a49638bc8a6274c1430a530fa6220edc98952c7847a48e45ec856713ea4c3c9638beaa6274b5c1cb856109854b2636e92c8a6231b5427d80f902494b1e1ef834f06ae2bdc5d991810d36028c0a08539258e1472987c33707be14fc57b834f0d36028c5d98141244220e441e880f0f2610ec2e981caa60b087412652f987061fcc02f52ed81462bda972c6790e294b26331867f0bd60e045e1523f8666156c8c0522790fa228a857c74510cd41b68cc871717c219fc36e8bc31e530e04986487b80ea02c2121d28f024a48fc01183bc847b27d48e3823d04862f4c7948bed0e622fac5a8887b17b24b9432586790d02455c5f08a81046e2f3428682290a0642ba43dcbe717a64c143a288a910f53ca61218bd313ea471c11e8be723f22f241e08af7074e028c79480b701a6035c83685d32279090e4fa91c7047a489c5f6873117d6090c5ec849325ca192c2ad852ea44f27d48e391f90e4e1cac5e48af70c8a028c9138beb06ae1c5a913c8fb11ee01941ab835f069e2d445d9831d1e26415406b85d3222142861398314a0d7137c91a8836a07718c43885039a612147211ec23d17ce40e45e986e920762fac83592270b4e4b7c9728b510cf21a045f0862b150208dc11492ed17862f341cd850326064282913c6a10e521bcc3158357233141ae5e9903b17d61434835913ba5da169a835c6a10e520d5c38c503b8e622fb457b85950d422f643948b51090614fc19b834f0db62ecc94b82cf063a18b281cc5670b36163c5f68bd90e622fac121cb51232a19e433f8bc30486220631586f284871404378850b179a11fc370930e847b159c11e85a50b562f9c5e48bd3074e1ba434985d704862fac96f8bc308c222044068809246a478444486170de6140428684df239e154c97c86c90d0246045f08f2795020c64786cb51055708a48bf424397ce2f245e983a707821a4c2eb88fb11ee27d457b80650146094c121820d055610f440691e111123b6e30b86f28557174c2e6906a84872d4436d89f517922bdc05186f50de214341218be10cda3b6c2388bc308c2152c1ec9291219a4a5c405911f0556459276dd2170aa223e479385cb0e1e3b6c1b28f0c91f301d405c42438db62f249708471178611842a5867322764a5c25d87290c8a17d211ecbe717921a4c11e8beb04861bcc31591990cf21c5447c92e517b123e65e4856713ea0f7c29c832715ee2ecc05192c72441090e5e486930de2142c5e6824317b24b7c2388bc308c24c0c9728b510cf21a045f0839b150208dc114909e8487142c5e6856713ea143c2d492c915ed08f65f38bc90d26159c47d88f713ea1cc45f68af70b2201940518bd916a2094c12188f917861bcc1298b5111ee23ec0328af717ce18ac2f2823d179a23d624588f491f31b6c29f83df014619cc948929710161ca48fb87430caa488428e8711176604ec18c831291eb0e4c2af84c2847b1b6c29f83df01761a4c47a88f908fe4b349678839106e174c2e6846108ce203c40c843f095a12ac1d28107070a1fbc106874b047a40e2121cb510db61cc45f6859117b214fc5e483df017627d457b80a30dfe1bd434985670bae23d447c85010de2142c2738bcd08fe4b349678839106e174c233880f103210fc25683a5020e041410682430bfe180c43f8d87244d090e772903b017208f412180672389488e3379222a61f4c0c986c5412586211a985c8a323ee211a97ec319064e4bf2984d1c90e214c1e33a871090f721ec57b53058e622fac97b91950cfe2f0a981c37b07022f84980c6790be9) (ReplayFast.packedGroup 6 0x1bb49ae8894a6bf08f419b834f140a275c13582d10b362864966883d245a0bec9aec31d13d14d6623f82d126ab175c3758245257321f43e882ee9f631d3c3b342dd85ba3ec495c533585a2487295cccd7047a48e46688729165e195434386a1068a091464180a3257230ac13582b726a21ee48b79228a5730c9495c4fb185ba4abc7d852b986260c3c47c91e51de54abe91c86ff0e52195432786a10b4a122c28586d526220ef48e08023004a131c16d819102f20c4a7d8c2dd247214e411e8fb1255e2d04957814105a2474e37c8b2116761b6423f85d70dd6474a957c6f926693ec616e92af187e2d0419292390e5219543508fb0a55f14e49578b05064a48e411e8b2116761b642eb86eb0e5211fc37c86550d420c3c58c82cb215e4b32957c6f90a7208f41a292b9064a4aba95cd2390a7208f439486550d423ec437c8c151872302436c847f259a175c3758837269621fa7d8c23d068a14e4189830f027605cc0a988f923ca049495c8c8b048a40d47d881ab1de54ae61ef932f0a3a20e42e9880f26710b7629c823d069e0b7466b8c2b165e09ac95c855f26b24d5436d8b94a6b7028c34d9290a6b30d3c6158b2f04d60b4419b9359196e046c9ad87dd26a248a29adc6ed0fa54d661a78c2b0b36142c238835f26a24a8a95cc34f18562cbc1358cd7253a14e465085650db24d5495c5357a63e13829aac319065e48a4564922d0cea227438852b98db20d3c61582d1165e1c9419b92b902764d542d28cb702361bb423e8503112a138418f882310562b2440b887d0fae4d242eb82f30886334411c8614a6ab09ac2cd8c8301461a6c9a892290fbe48b43de889d056e1c4411c82450cda334466593538c5218429a8c31d17294d3e1068064a57321743ef87dd0fc21ef440792350f224ae4641859b196e4cde08d86ed240f11f490352b984d6028c34d919b056e08e41228cd10c2a0e7495c42dd869e4a7429c82dd0abe4cda9a1c78f0a394cde1a7823d266e2d049a18c3ea66f0cdc11e933702824d0c587867307ba46749a6c31d15d54d0e0a0826b10ba20943f084830e8a48841ef83dd188e166c62b533786ae0d3c5fd83dd066e08f499b813b2686308408d86ed25a620dc92b82f126970b345b15343869e2fec582891b122e08f42cd848b0a1611c4604835d06be4a8c379806508c22d8c30b93390642203454891e101264a1c0ca80e51872044405c932d23414cde1a78b05066e4cdc28e42dd869e4a7419b8539047a159481d92af05b94cf6412851b0c7a42ba99ac14104d64d1c412859b26894abe18c832f255e0b440a09332a55f30545b18a910db211fc16686750e2222444199163259a18ec60487e90b361bb4610503b968230fc658826b08fe209216ec34f066e14e411e82dd255e04ec0a08c15160a1b6499a8c090b36308408d86ed0a0647cc41191f70e8640ec8b1533588fe1b6496680a30d3620dc3a292cf1032226c22f87110b9a4d32957c5390fb24cd429c934285bb0d3c19b8539047a4abc09d813d027e050460a86d908fe4cf4610811b0dda140c8f9882323ee205c8b184ad0c7621f416e8b62a67b11fc1a78b050b3630241ef92cd01461a6c41c8837107a1d14967880f103248d43c9843f267a4d2a9a6d3490cea2a429a5c45f0db2245448c8337039a045c2e684ad09564d24386836b15220c8413281090f3e1dbc2ed8736a6931a0c04b84ad0956040c1bd8195084a0d8499fc65f05394abe29c823d26860c74957853926914abe9a2851b104a20dc135923516424abc99f8b26a693166c575934784d6217441287e108fe1d1497e8c76a68b120c23f8c98a6873054582847f0a364cde41c8837107a203c91a8793267a4cda9a0c11b267f1bb428191f2a67b17442e993391812166c610933b82361bb48f9533987be028c34d843aa66f4cbc0e48c090236166c610533585a20bf2999c7d905f94cc61a2833b16094cbe1ef80a30a3a072c3c9883ca5fb0f7c91052ed87ca169296fc6450e514b2624584c4a57f0e3426150a186524282798cfe903563cc28e7c67b0731471e1f48f26a2af1a04836c3350e3527d6139830e90430fa42ac853480ef01dc05c43058c524b8211ec9f5238e08f4182913b17da177c3988beb0dfa473c34f906d17b20fb496f915717862f342a392bf17a61b942818821265d4afe1f685df07724afa836c23d060a44ec5f6873117d61bf44fa906d179a4b5c9818bc317a64bdc41e922d25fa1c62836c73117d6471c23f853b25aa2f0c1ee8847107220f4402922d25fa466438b906d17c2198c2e683810809473e89d8bed0e622fac5e4869725922f6496f92ed22ae192c8e752ed97861bf48e385df179a4bb4997cbe10cf218a499385f50daa4c561b98394a5932f2489d8bed0e622fac8e392c9179a4b5c5e1847108c214f42b09148a5931a5c3988beb238e14ec96a92cd178620f49769314a2771a743934f278d06025c2134af78dc221fa182c9f5047a0c1457b8beb0dfa4b24793930322754cb600e82daa607177c1dc848b0a164c42793caf717d64b5c5e1859b0b2a2f4c5ec92f710664c0c5f08f270ac246041968b51059e2eca793c719066a3c9a981c6790c521c5437984bb0be94b264fa823d060a2bdc5f5869f0ace2f349818bed25aa2f0c2a392c90b1e2f4c3728503265a2f84410c3810cde))) (q (q (ReplayFast.packedGroup 6 0x2ae465583b90c1e2e0c30b937384521b7c2f6536d8df2489c57553498dba2e72981ccb318e6339423f86dd1e520e042808edb0bd527d6361872290ef0c7443b42638342143c13142dd864627d2162d3490a1e14e40d082dd26e24dcc162859b26da0504981851b0aba4d129b6cc2125ee4db2162c5390ac20b129b9c1a10a1e0b7437c883d245a4dcc19d82d10282217417e88830632099c52c93758d021c5a9b9c83724ae068428782dd26e24dcc2cd86a11842046c376872926960cdc17853738342143c16e9371181220e44078b0526b64db29b8c34f064e4b7c38b536d8ac62fea9b4c33f04d6220a9b1c6330e214d860628088a6bf050418042c5858a050460a92cd18114d660a08bfaa6a308a41715349834208f29a3c67326e54cbe23f851aa6230e042f75303a6c614742cd935ea5fb1d0c38852af873a13ea81dc3df0d3610fa708c69d0c290b1628d851d08fe0f7c63b426384c6290c66b82c5047a30fc0a086f90a722d0481d885d0abe1f8463887450c6b0f7491042c584c60b7466b8325047a0b5467786e70df226844ce8a430a722e9416692271962157c1628c7119864bdc24188370e8a18d491a88a90dbe465c6718691263a33a2131c26326d20b741318817047a28c47088c2aa54f091490e520b81460f6415b91f38e8e190a708cb2f04d644ec66882450d2a0b4419d91f91906028c15b87b922de4d4417d481784c60b741929369146208f41a78b2f068a1cb45978a310caa1a8418988f92416320a162c7030916142c27c812501ee0b64953831484c71cc416e823d04c62914162913b147e275c16a8a0505a20ce4135855f26c22842162c6f514421b6416a8a05227628fc4eb833926b1098e37a8539047a0b141318c410282205c659855f18e60f74910883d245a21745a1481788fe4db2131c263058a2e9c36d823d059a1bd416e85390abe31cc40b8cc50dda120c9698837246a4df443f931d0baa339240bc7030916142c9bb84f926ea049412182d90bbe1b52131c2c519662e9c36d823d059a1bd416e85390aca47cc662931119224b3441c83df064a1bd45a18345102e028c34d91091c223c6c386886111f2098c18951f388fe046c376850323e6208c8fb887d253318ec28c481796860c9423f86db1922028c34d92cd259e20dc3a2845f1032226c40b813b23a62b7c2e69348a3a71b6c33a9370902f174c99743a5902e208a162c2dd074a1cac89d91f90e4e0cdc34386f50a7208f4162824325fa20dc41e9235245a4a6424193028487142c12142c5a702474c61c8c150dd611fc16243a585ba0b561a7872a85a701c401342c58dea4abc48c8915187230545828c09048a0f7c96680a3107220dc96787bd101e214c9b582b7056a10fc94382d305aa09b413280cf074a0984162873ea5fb14e49a3848318fa4bf461053478a7214642af935ea3a71bd41688141268e474a9c0c6db0db22e0a9bfc67318e54de68cb93790d322c629becba719d64dee16686db26d54de634b9196a6970b449a5530398422c9c0a0885ca5331bd494c86db26054a668b692af1812308494c8c38a6df19cc9845303a2da2de45c58ba12533046c1d384e4a2db1bac3768cbe85bb0b748b68a430e6229128b6c2dd0b524a642d3936f19ae08f467783490a724de4658855f18e20f748b68c3f05a2488441e8745245a22a44418639232d45b667787030a16122c37993030c2e45b467453798a72489c5d2483b8282209428d86391075489e23f86e7059a1b8431a92270a314dbe16e936f26d31cc466c5311a6d208f28b6c62b0bae45b42ee84f52621489e31b863b244e465a31ac6e7106e1d1443f88a90c6a465a9b9c67515454dbe9b782dd0b4e16a494c8539047a4dcc2b2873126ef142c11e89a3134a2e9c032820d26ee0cbc1928adf18820cec447537786d20b1c0718adf06424a8a9b9c73126d3157c29c8cb308fe4da4620936d904a09ac5a153698abe32cc23f86d90a724db45d391630a360b3432086310c6e18ec5a19369068a4dcc8b4536f85ba169c2d492990a724dbc2b28731066e31cc5d3867307ba4dd46208141063a46729bac23d174e0b3428586f30c2e0cdc3819303168645a4915c6eb048a4a1c91582eea6df1cc42af83370a7208f465986d908fe4dbc0a08c4126da2d0c5d39163059a190431886370c764dcc9b48ceaa6e71bac122936b0d961eec3eb82b7036e0bca9b4c3e50bbe1a7c9b491af0fca2b7c44b937186421c429b7c55f196611fc29c823d0a360d549b6c83924d220dc2af8cb30db22e9c166936b26d233aa9b5c5d70dd621fa9b4c3e50bbe1a7c1dc91af0c1e4c3456f861719ca19d411485eca3bb1a6c8ee536784f20c4a9b2c6170c214d8e28e851b07ba120c62b535f87be0f74623532f868a4cba9aec2650e914cf6051869b05654abe0a082d126793f460d181a71fa10b7611e82dd26ba4abc91c8a3f0dd6175c52186f5146214e451086d908fe1ca43508a19259a20dc43f82cd13d1485690a8206a6bb0b7411e8a4314620d3c50289d704d60b4419b86f526be157c5089361147e4d7451486ed09064b4c41b9235263a28e42ea86d710fd4d761a78a050b36142c238835706be4d74951536187ba19cc37a85d70dd61a5412286430fae0bba9afc23d05ba0d3c50282d1066e290c518853914421b6423f935f1452) (ReplayFast.packedGroup 6 0x51caa43c6410a3d52162ee85e304654ba6337838125d1520ea3d8d92a903112c9d0547f8ad2120c28d547d8bba17841cc92d7236151ee2e98e16a8f3174c71954778ba636c2a3ac5dd0bc212ec1cc54739b3217346cd547190821d32a37c5df0bc213b41df546d8ba2174c716546b8eb2020aa34c411072d0e2e02f87f30715519e06e841508f151962ee85df0c554f8e06e93e2a8c738cc3598de882c721d435a415f82c6057c8f653f5826a096c9fa5461907a48b417e545f81c611daa2ec15902aa009aa2dc21d05b5516633e85f4a8af0dc41cc54558c1a1bcaa29c2150461514616b8277061d513e1268614961711b42348b0aa89b1a0c14f5091a122420c1758fa6a89703840718368a12f3a4c84b828321c5512606d80e3084947d60ad855923e9511e069887a8403011c0228200a88b0594449816528860c5a449c6d31125510e32f827704f218baa20c4830a4150fe1c0941ea87b0fa4297543b804208caa1cc1ed0b5150de24586d4a6df4b4c2a2936e9113175c444543583823b5aa19c34f0e5150c616686ed0fd150be08d8f9e912714dc1f98892a85b124c27b542b8cfa0a72a14c3d90871509e90181650cbe0c5a2aec55d0e35509606382c101061d643e1542390c21faaa10d2691071507e2f584050fa7201c42646bd901e10e235bc6bd0d6e1f4a445c3a711150b1640287b3080a0b14145541d84ce0beaa0dc61725c150662f984c6a82f19ec2108429282b0374032541387261322a08c4931041503e943824510ae1f5c179540d81f60492a05d40b156614fc55d540b8a761524565540988e211e406b845ca80f04a407dc0fb01f21b52a02c3a90edb1ff43b6410d894e03a4086442b8c8a194c21244238856192c211540385ae09dc18a53d787860dac08593d7070550063018246a7ff08bc9fec67d0bed4fee2238472a7f30bac3018248a7ef17c42098396a7eb0314015803f01d24fce9d8874aa7e3193432f8426a7df034c9cc53ed844e0e1a22dc7fd0f05115622a845aa7d71a7439653e987061fcc3b053e789621b529f2c0e308f14f8e20c8478a7c3037423b53df881a11e29eed3d702154bd61f492f4a7b719143298426a7b3157c26253d78fe61de29eac61907094f4e1e4874ea7a3192c32f8298881b103420d8660a79f04dc07484d502414f3625986d4a79304bc07481c302164f2405353cb888e02d29cbc0d1272d4f263b98766a78f17cc1cc53c581fa1b529e1c0e902154f0610c8232a77f083c39e53bd89e204a29ddc4cd0a191e963d2875ea77303ac08553b7888613d41dd53b590de4ece3be93b18ee2042a9d7c5130f0d4eb600180848eef1e943bb53a580d24e929d5c7590ec94ea6084832b023d4e9e03480a8a74b029c9d287648f0f03b40a3811f0efe1e1a9d2c75901094e8e0358083028e1e143ab53a180e20344059539f87da165c29b539da54a4de427b812322094e6e0d58131271203b43b3877f023d4e6601c8064a72f01c404c4c9f8a9214fc64f5395892613e2651c48308fa328a88bd117221a16f4828538b818202fc822538980de029a9c2c0cd01863b527a8c02d006200bc7a846278e9a21043135379a54a13e2987c6d309f11a8e13582b2845708441154525852608d21d2c33f04d6466c3ed82fe84c70684131823d0aaa156c1d285250e621b9c6588b4119864e3c08d88a5246a481a292c1a104c608f41d285590ab6163c9bc88a7101e4e2a1d2c1a104c6149c11e85590aaa156c29283a50a7233bc6598c7316860d145d382cd0d4633149c2882b82361bb43e0c82b0fae0bc2351c6731686163c648935b2712202c1c0874319ca474c56f90a10f824c3c351538b8e624e2c647539388fa12b240bc0d3016d0cae3b8877c84c7098c1d28cd90342205c11e86e70656211444f938f165d0cae2b18c5f0ac23284192919919960e0433786dd0bde0c948cc8ccb06564e465ca822915914e3e1a593878d321c8a1d2d3870ab60e92270c1b71db10b963e482e4874b098c9c3856318be1584650832d0a7206848cc823d165e332c33786dd07024e24641859b196e140c23e811b0dda13841d284aaa71311841ec935b271210129c6c2cd26d54e2e638935b16814e1e9c3852727054e2640487fea70f098c40bc1a1102d4e16659933719894e0e1a783252701205e40b8cd6a60f1b6498353818626195439453118cde4c429bec75d0ee94db61ee840886571a041958716a6b3099499e534982360bc2981cc0908c22fea8b0c26b22c120ee2e68404906b140476d42c584460dec2fd4263858a098c2b0883486630cc438b4835a6da14e441a85631076305431a8c4e907711fc42393590a3520d69b68539107249a42b1833323324c0c41e922d0e2e1a0441d8c1517062ae418d88349077068441d823ca44f1b849a4483b88fe1be441d922716c54c0e6398ce50cde4c0a804c69920114d269a48b82a6db4db42b081a1047a0c9c8cc853926fa1b9c2b19381232e228c38b83270df21934331868127061b1423f8c4f15720f748b2826516414e0e37c851b0a3204ec31d83dd062a313c63382cb0dba21f29c0c6370d32146423f8b20a6fb32cc423856318e54dde34f83b90c1d4db60d0823d0ac20c9c8cc883924d2068428785a90b4e1c5c32286630cfe1a0498187451152465c3488699107249a429c936d194e)) (q (ReplayFast.packedGroup 6 0xf6c1dd842d023a3edc07b9007090a3bec01e952f1f624e2208ec0cd21b600b402a80e7004637446e6803f0e821d449f9877b0eea042437085bd21c6534477d952f023e047423e86ed09be0b3498f43db89da0f6a242d03d08a20f6e2de90e285430a2486d801b05420dbe06b93ca85433d5c13f903d0512436c11f8015001a3bec0328dd31b9e03ec7db80dd1d0201a405f952f004653ec87180e7054210b41dd84cd29f21df43ac808507ea11c2150c0a727921d9c24f877f0a1a1334437428984fe40f411f814921ca3d5c016805501ce010c1e482a121ba0a247db80f7200e542405d80d727a64fcc77d8767093e54bc9c4843729e6438a144c015001a54ec13f903d0542437414482c58342006c0d7952f21c63bec22580d701650a8613f95208513010c02a814921ca0f2411f8f57005a09fc90a903c84ff0054006934e847f3d5c097882c829350640a480150ba2538481e41499eae373c6e98149025e54420a4c015001a54ec74082a101ce3d5c08587750eba1dbc3c2877b276208fc843802d00aa006c00a800d0042008c6e68dcf1ba64fcca9883f528321404a7483cd078e436486d8395072e123c26285f10a7203ec36a8fb701fa401caa0806b2166020c108828904fe1cf41ed8405058a200c3ef836f090a121c08f812124520522a98c0e702161dd43ae8dcf1ba60214035953685434ec47ab802d00aa0054011849f0de2437c09b84a7094a4364870839507ea104486e80c907a21d2c3ac808500d23bec9f79530852f0a5c32682a0a7630084021804121b65504859423f847e20b6a9a8fb686ff373c6e986d4847f3d5c11f90db105a4364a9983cd21be0034073802307964374a7d90e3276240f41bf91a6aa6f401c9e2c0ff27890dfe0d783cb21ba015c09780d701ba3bec740806906fe1d943be80a70ae253e21bfc0570eb21dc4042837f021554ce378823f21b620b486c8f5721be129c097803f00aa039c9f9800d0176469a11fcf57004254dc37890df047e1354097803f005a0154073801b00420dac25382330bca0e1c3f687ef0fea1dec3a583a929ae02ec216809f034254caa9fc015001a54ee05d8064aa6f0f0c41690d8a8331bc486f53c788b60eb2416c021021908fe86c810d8be608ca02ac021105a005400680210036015424781111eae043486d95412166095c84386f1283208ca086d5351f6e1bc486f84d50de2437c02a849f00ba0164073882e80ab0154010953700aa436ca9a8fb700ba00840118dcf1ba61bc486f84d5021a179498682552166095c84393c721b20dac8db8f57094e0e1c3f687f50ef60eb411f93ce821b54d47db80210046373c6e98233210e095c85982550bfa46dc7ab953b06d6017426a83ad0fee1dc43f7810ca34b0eb4a6e838680ab008402a882da1ca096c12690b280ab003401080231b9e374c3789541236e437c8598f5704ae421c9e390d9094e469486f95351f6e017402c80550036005400680210046373c6e983bd077e10b426692a509f2142436a8451105a03f477d87632a7d55063068254aa7f53ac803553d88860eea9f6c5cf21b9043602e8059021a129c9f6553b87324362a9cc23128b208caa9bd0e504be096c84390b304664c3412a53b1802a0034924482f8a124ec441755359b9e374c07d553381663beaa98c5cf207954be0d581a51f6e03dc803552d893e129c1ca90d8aa570dc41ca5529882a11caa93c0c907fa0212a92c06b0109536e2cd94daaa470f141d455218ba640f2a8fc5552a3b123429a551b81a652d622580b6a76704bc9d994b4aa3301a405e80a6aa2f112ca8ac0d708ed544e3cb8206aa2303ec7db550f89b60ea2a86c0ef0251542e2468530a7a7010c9e95509801a0054032550784320b6aa82c00b00260192a7ac1e729e9540e2008084aa0300fc0d19214a9ff038423954fd90fa213c30454fb888613b41dd52f980860dac97c54f9835e5242a7bc69f0c214ee609a93b8a9eb13bc90454f389de1432a78c5f3072d53be15680a4a9db10c405354eb836e4e229f9c02d27e553a6016813707a24fcaa73c36b0c060eaaa72c1e910f5538e03483fd010d538601980d900c9537e1e1836b07520e0ca6ec7ef0fed536e350872c98a3166c8fc4c4da9b631442a4854b1899536e29f8c50a9b3165c29754d789aa047aa6ac4ef0259534e02083c90c061d343d68248a53f00941cc444f889e4a7aa68c4510775533e00e80b0845b095c108822ca99b114497d54cb8916142c26354c9825e03a40dd93b4a98f10442608394a98b01bc05254c39a8a180c6a654c18bda210e421884ea97f01d48f6539b817e4e6aa5cc659297152f602380f723da053409254bb817e34c2a5cd485053d52de3019168a96b03a408e54a5820247b2a51d4a31c3e0f2c719526fa94a49bc6dc422b85be08aaa59c775021552c60688071016152be01b8033053d52b606294ab80d6020aa54c0cf018234c2a53c2df16fd529612f825b1b49528e1e983cf1c2d528606280cd1a19527e020803d1a41527603880b4a937526c6f482591b95526e130825b1b7552666a684d51a79525e1538d3aa92b462c3e354938bd2364aa48c131023d523e065925e9ad7010c01f8d6aa91b1b3c2ef85e109f613e422183bca91712a45bf5489815a1162716ce2d0b9e172471a4e2d9c5e17147165473a8da) (q (ReplayFast.packedGroup 6 0x57a2af9c69d0c1d57c61ec869b231f463c9a752458e7204bc92255ef807200dc2fd55ed829e0c42af5c353230957a62b592ccabcf185c9bb4f2988fe3ca2af2c3a729f9578e0308026abc30fa421355df8a9a150c63155dd8cae1b52ae8c2d10db25742aedc47d2b55574623e95d089a3134443f55d98a864cbaab7c5432add4d263769348abaf2b5430c8adaab830e04ae055d581460adaae9c69b10c157463768894ab9f01240258614ab9b150cae5c5852599567e23f959eab93091443555c7805a00c425755ab8bae56aaae2c023004a49e23e6c81d0f99570e231934eab8312bc9b6810301020652353c3810dba17541ee85410cd249a4402886124461a9c20253f1812e4fc490755bf8fa64db2433c4ab103a219aadec5d70d262182addc78f05fd56e624986d4ab6f1a4c3a4536d8a824db2adac025071e559aad9c64105fd56c63208300aa6b54d4abe55af8fba147cad6c63b10fd56ae374887ea3c70ac48f18606ab5311fc347826b0df619a4abe95910d7e1b1cad155a78d3a1842ad2c0f10225568e37d8837107a21fc916863d060556868e18196aafb1504abe559f87be147aac8c54107ba5642aced07f1dca070c7d0559b806e00cc14b559982d603c40cf5597804605aaacad3c502d555ee2a0957aab27036c04c5591a3ae55f2ac6d58d2599563e8238ff103763e4aac6d1f70f71562e33b88609dbf3e6c0e18edeab133b5c7ca81c320a9561eac38fcb03663ac2ac3c1af03563c4aac2c585108d560e0d98eaeab0319ac8ee5443a886224c18a441f948227dc12289d8881f103c20f8660aaf71b741c0957b2afb11fcabe557f81463c0a95ed269100a4af2abec3dd0a3d55eea1085eea2bf067c06d915eaaf30e54ab355778c524c34abac5f70bf20dc433d8394876f012c1db8026aae7186467655719e1210dc87c556f88fe147aab6c047008a07faab5c12509fd55a637c847f10f9559e11885faaacb214c304556384d60b44ab0c2452abf0bbc158955d8f7a1f52aadc0ef0259556633686d70bd9555e24c83f10a5d55561f480972a8f1a0c21451f387be47cc99e5285848a4a14aa3555384ca4a6aaa8c233289940e61ee85452071553e34786991965553637b869904d60d0443087df10720c0c364851eaa97054429b554996fa0f745b554c18cca1864a6095478c324a1aa0ec2cf06365072905c69b241553f62eb94fcaa0304c4a8053df81ba4f7a9cec59d273901f632d807caa8b07d405b482f826e20ba97cc3c325f1534e12d94d2aa87177ca0352ab80964aaa883c669220d228602288a08be3030c2f853f984b64fe2a07c6eb281d3ca636e8f28911b191c446553b8d3a513a924c047249103d606180f4a9cf0f3ca7354d78266535aa71c0c329c508ae12b822aaa6304d408553a5817a4e92a00c25b2801489e24f922684c7159c131535b8af24d6a3aac5d90ea91d4e2ed87528427176c109506d8cf641b2a6cc44b2a6153361f694d8a973191ca5c549d83d65332444c69311114e9e05e93a6a717030c9c55385819e4e129a3c667268d21be097886e90bb1bec42e523d81a252722aec67f0ab901f69e2807d02d548ee8f8923b02a60c52836c56320d9455604b85dd07d24554214866102aa05641c7923ca673161499c553787d2156429955358f1e0c029f5c59f27d505261ca8149073154ce22183c0aa6307c496d552f807e04cc3a7552d8bea08d2a94c59d09f9548e06b844b2a4307ac97d551181aa21eaa87c44b25b553160d294c4a9f300641cb54ed81ba54a2a74c07d00f61982a63c411097654aaa40c0e3059150660708478a82b182c22283bc842b085412653ed86e2531a9e5c0d708e54f2633983dd0a8a10129e1c6410c72203c42984390d5a18129d9c15702a647b29d8c0d500f14d3e1ec8404a46717842ef86cf077a13da8bac3330e31437e34782b2a1b719e438d50d98a6614d424985aaa16708bc11050078bc217741cc4fb181a64bea7abc4930b2214ba740c593246537462cc872a992f03a49d9482d87960dac217950e8f0b04bc9e144858bd2325a1bfd3cd0a190b161dd94f7077d08fe034823e84ff19ec8ba423f817a02120a4c67b0bed0476217952281eb01bca76405580aa03d4079837e80ab0b1402a803d1df6034ca8440559eae09fc07b9007058a047486f84852a7e052487283d5047e00b402a80230e961d64a8480d92a5a3a041fa95248be306f4a764485858a54fc0a490e5023a437c1ea823f1eae01540738015001a4fcc01e8efb01a60192162c11d21be40f49f6827f01ee065400a800d28290a260f8948084ff0524872811d21be0f5411f8f5700aa039c0118fb7007e0a2486c84a727e60b1426684d309aa438c13f90da87b711440ef93a0858b0f5441742899f6e0524872811d21be0f5411f8f5701ce0f6c144903d090a042c2e7876f21ba1dec162886e890b129487080232a5a10449f643db807e01540738023099a134c26a90e321b609fc28193f285130524872811d21be0f5411f8f5701ce0a24740818921c2129441742899f6e00fc0a490e5023a437c1ea823f1eae00b402a80e70046542405d80d30e964fcc77d875905110a863fe805e851354b403483f5010909fe1dd844329a243740618efa823b052487282a121ba0f4c13f903d019a0a2486d8501047e3d5c01680550046) (ReplayFast.packedGroup 6 0x1bec2ea87bd101e5bdcb7e933d056e4ce4332825908ce523ab82c14107be466c3c591f722de572e29086c9240130e605195cb0b0a30e2b7ec5d52df9566e33792230a8e566ab81c42103261092b80c283291d477e32f84209f631ef48ef41d383a63ec2b7fc28f018e0a2a804c34120115bf633891dca01309ac80456fb8d161a64590559b8fa6566a9c9c50327253a061f485591d015be62b7883aadef09acae955a3ab4614828c7c3810cde151c8c7562b8dda58aab7ac6e70e455bc623e96f0ade711fc1c08541095d5bc628184aa93eb1bdc34b83d910c21f7c45389f505f5463e230918eab7f0e04adf9310aacb559427256ef827645cab6dc6650a760e041ee884708da49b29a0c56f26815b4e23e850326ad5a4e30c8888a6af1bec168811b0dda4d5aac2c11b039d30a66149584ab8311fcae043b5876a513aa38c38124461ab49e44dd186a2374261dc68f01464d642349692943f050450f4c399072203c81d4c31848a2f92614d2d92671304e4ec82bd1389280eb6d92eb0ac6156c5014bf988c20f6494b4a0397f214e45018c3b182630a441d92e3186120ee4238839100a0f741c0866f10763ca260fd4710c49301e42394212621280e61c8a030af215d42bd8c072da6307ab76c55922f15bae1f685950a5d5b661c69554889311243304c3badb230eab74c4c3030a131a61dd17518755b9e04a819aab2b142c2d254e9a9d25652b71d37d0f0930f603a816a98735b8c3228c390e6630f4b72c3510e515b8e8ca96daadc316848fc56df891a4e7e0a8939eadbb054490b56db98765b6639a8c38adaf087c16d56d5859a1b8443e56d398a230f2b68c48b0a1613e2b67c59f0e4d5b3610d824c887f203c21f56cb80d20292b64d1b702255b1e01c804501aa0192896c5d122595b1616c8316a2b71be497b8483215d2216442855b22b55b0e8e983210452594eb298896ad83056c8bb56bf890615f496554cd891a53329f9c0e927e55af61ee8860ad77479ca298610ad0f158486d55b58cf656d2a8dc1df2a3517c603785f08b131b942c451c78ab2471a988c6dd262157b61a695eca4471b7491153738ce24dca9f7c04527dd22162ad832d02b65a1c44256b987ba14f420351578ac2455ab5bc13527e55ad65948b3d074e2c6ab59c66f2b35592e168964b24ed5ac613591d524ed276e19d89daad5f02e479756ada4621f82b55c26714e55aa6249962cad4f0c6c5705575842a55d2b52d1f710d95a8e19d8302ad430ce44eb569f8cf257baacdc3812d394556acd87010ab245528c7c3d9231d5a76230934ead37151c63a5699865e08bc9e8569786722bbab4ac3d910c95a4e21e92310f7d4fae1a893eaad231d1c15b568f8dfe503427f568d86a25802ad7c33b2b5d49de1689276ad17460c5ba53a981d24ea2b44c26b05f55a1e325871aac37156cb0d56858ada335ab41c371072d5a063b98784acff11a4638542988c250a2b3ec53f0a962a72b3dc5552a1559e6020803f05e559de15e8b36ace717543379672aceb194c21456738df61a641358860ace3594c3ee566f8df6099c3358860acc311a42368c44a31311b45b44583acc2160c8c4566d82362b0ab35ca33023632e2b34c37b0991599e2aa961aaccb15b49785663899a1e1ab30c6970b061c8ab2fc26b14a9162634b85890e455976429928690cf17541c08866a6b30af49ac542b84e650aab0bd6172bf9596e1359640acb3177cadc565785a20c0ab05c13b0d3e500cb055655802a044aad7c2d10df20504b1f95af290d590617d92250e2158ae2c09640a2ab58ac8aa56538f920b8a902c3130caa4812905c3450bae482ab28c15b2705593e1d98378ac9b011c02281f685cb0b9444b52b58bea54ac95a564b848a1f74b24d25705dd4a6644b889110fe20cc94c40fb81f604b2ab2d565104d4d8e8b7874326c60bea929c85d24a64a1ab23c1512c29590e0a89642a41709149055487a90e0c0ab22c32d029e0c4aac5c3d92b15590e1dc928b09fd590619d82d10df611fc0a0963f0a42464e320863b2326220aa13c1650b26224ca13563f86760b440a095a2ac7b19c43cf52758cca0af49b99275253558ee42582e88aaf19fc2ab5495859e099c1148301292a0ba2985c58726164e3ab1cc8370a314b0625692c10a3158de8c58844ab5b050437d93692b461f74ad68520ac6b1a6c1ec8748aba70f7cae956338e521cac35085a4ac6345e40b99176ac5f195414e562d8ab250f21f9c38f06f105660ac83f30a6d56de2eb95b6ac571954907535d87ba4d72af6c3252bd958a6167826b06013d5e1f48f56ac4f470c0ca55558ab2555278bc33f01463c5a8b0c1410fb24582b12c66510c1588e8c5935eac4306640cf807302d5587e06980b2ac3b099c19f82bd2679458619f9160ac3705448dd5619abfa0544b0bc6532c2158561f685970a6546ee2c991baa3fb175c34991fcac2714bc0bf8536ac23124c2c88536ac1f3d5c32995fcac1b0ee434f944eac170ee4a274fb9a07e3ee40d58efca3ff175c34a824523fd58263a288468c13091430456078b064b322abc5570e3546268c492ca810f01a405e8086ac0b164439556038b2a47e2b00c59f0e5557fe0a785a4a2b7056c8ad55fd8b221c9a902c59f240957ee0a89536abf33c647e981ab20bd57de1f28424abeb0edca2755e98a76))))) (q (q (q (ReplayFast.packedGroup 6 0xd8ca3292752bae372c6f48e13054a2d0cba3c7351689575e93a824f06ca5194bb686d10d9a17742ef85e32ef6142c11992ab2bae1cd46758ce517da5dd412285cb0ba65d4c6e494691b89575ebb58ceea4eb093c1b1976d0da21b342ee86470bbe1c148be8715290a12f4a3a927525565d1cbbd97692bae5dfe6758ce517da5df61229752abaf0af4aeb57698bba177cbad8dbb2ed23762bbdc5dd0bbe2cfc5a1861916715d1e127835706c651946e58de91c260a94ba38aeeaef3174470c54c3a986355a719ce331c415dd6bba8d94aeef0f241e38e36a8d317742f094689c6738cc3018dc4aeeb361c3018da2aee70f3c1ea8e18aee338542f48daeaedf342468784a719e95db6a3286f2aed717742ef9572aed3180c6705493a926368aba0d7411bc156066729581174d5d7632c86d12eb95a5eb4b8b66aecf2fbc5aa831d176d1ed63da828eac6f4dccb1b941caecb17742f18234aec736c467e83fd1b590ffe68483ff1c2d5d866c482811b1d4d863ac9360ae8b498cba28ba8a4c7498c190831f16cd5d7e67d8d8905063612af1c5e30bc2018caf14d5b9ab6346c0d58d76aebb4ecc18a571d87be5c72badcda70bd2375abacc415072d5d5e71285c91c415d562ef85e109e20efaba9cda50bd23702ba8c5490a96314aba7c4bf200d524ea498d84ae9b06040b692a0ae9714f466d5573aae6339aba4c2bd16895d1ea428db90bba0cccba2cce704522b82ba1c53f0a96318ab8dc6570c8e5c6ab93c5e30bc25c9aa6ac1f129a90b8e167831d05c55d066a384a71bad5ce6323818703121c6ab98c18908415c9ea2e921eabaf17742ef95d6ac3705dc088818d25410a462ee85e3052208d2ac0c22915bd52fe16786df04ce08a494d927fa4fe0b8aa4bcdb50bd2386a001c0032a6151f607b94bea87b525c6e55275a8fa532a901c26524e945068a085d30ba245128a0d0790b9a41ca491c0c5122304d410342e585ca1c42487c50b0de5241e2b7851c918b45247998431228122d62a980610096011445a845508f2012c022888b118922d64628907121e154c0308045123611dc2348f2f0e560d4446980a31169243e2b585771222243c4914913892650f2487c55300c2012c02291051406246c481890708ee11a4485890f0ae20e9c89e490b89265cfa481c3ed2e4d222e35083e508b9154eb98888b120e01840258019008a244c48189110b1e0fb42869203091a154c1cb8479099214d422b81770c8a1c72481c91b1116241c2b385011216243c901890325ee20dc91a87331246168445a933b11dd480e96b850c9217246c445890b120d244e48d92e50ac2222c483850d1217166c39989229117222c462d2031245222e489961b12424b942b391051406175cb9c86171116246c286890b0b2224448be86f907be57a446988c52b0220e2b9cc9132c3624849728019260212ec2b18394922710b4030847712265cc6490961b8e6a246a489c9130096005400b86fd2406248c8828a03123618ac23486191c6644fc1d3890f05b646d2445c6930a02142c2a9890f1222120c44552038e66246a882c69d2b9d39fe3998c2e9127120c427885523ee20a4b5f85c309bd22161268e7e82d315cc2b68cb682cf5ce4b0d973102ce05a4442857319852216196815b0ace15cc4b189652885059e0b3816999de26944d1888482cf159c449857b07da480c8bb8167117605a445e91ed09261c0488286d49127159cba0857702ca124c4a1894511255d062bd857714315cfe023804b09fd5cee4a28943004d4416ab5804b22095cc6b9c961b0e625cc2882c2d7220a55aab98c567134a268cb9852ffa5fe029ab0dd7391882586c3988c3eac375ce462085730af63084b0d8a04ae735ce41a8973a9e1b4d4c33e86291e1955d63149574ae775cec50285750af230846288c08acb3124c38086d52cb25cf62f083bc9127224caee573b869e5ce62b3872aae6f16740fd573581de04928fac32523e95cce2e69124ae63056c1929442ad67151cb59572f885a15c42308471228d557690e955d056d56161689584ae5b079494556438926590aad9c8f91e5d56ae24195aaa33b56cc8ce572b8abe067a15ac1a51f210abe15a8639055d49c634a9270a59720cc36292caa66b0cec99a5729891a1554b7557278d421172b92c33905a20bba372c6e50b1a1c8a8edc6e923b55c8e8c59276abbb1c04aee8536ae431b8c391571f8a561c9ab25c6eb2c952bde23f8af6ae3b161428e56258baa5892b8dc08f0851225636286b90d7e1b1c44a571981260a5ab8bc89924d24dcab8ac68f250e091435782b0ac7b175437d82672c795c4e2ea866f07b21e7a1bac61506ea0eea938c33924ee091493882b0ad531644b545671859e21dc18e86db2ce109de16b8277062d5c46785904b03563f12b87cfb703563beaa40d48106d15c363608722a3b71a4c8ed570b829e4e0ab84c3912acd5c1e1a69184ae0b01cc0134ef9848a3be2adcc7012b7152262379488a44b489418055758d3a57ccaba8610adfb16943935695a47233a2ae5c5690ae232128c7c5d5231d4cf637d933ca6bf05049af86c90a35148624181410a414cf62c2814107be5bdc3ef8839267a4da2233c57908cd523e2ea866f2d2a4a42233c33f02820f7cb8284670fbe20e4ae5533d8d921482233c20501461a6c1ef833f04d6) (ReplayFast.packedGroup 6 0x1e03580c7010500160028759000e0a541e88dd707fe364c09a80a70f320b0c70f86f12ef1029e06580a7040e4f3c70487a11a1205f43e153cf836a06c470e95231a554aae337941e8f87172c70d4721885a0ea2161c3d11bae09841ff8d93019604d4161802d0efe1d3cbb98720814f037406b8d091a56029c3d4c06901051e8606580a7010601a4a728d2a87ff0f446eb8295000e00143ac81030cae1b3c323817102de05cc6f78d090852386c264871b050a031c04180691a56548c2978c4c87a30a5400287710bba178c1e88d09006601cc292817b1b5a37bc16f816f1b2604d408480e701d247b40238d6887a30f44002875907fe34ac034808304fa5d946d6828725550ffe1ff8295000a1dc41b38d93026a042407380e91ad2078c09243d1818a0f421ffd4851b5a0b7c955429587fe364c00287591afa0a5468487a106ce375a3d0c0c7014e52aa1ffcd7d052a34240028759026a52b43d480a707fe37ba14acd7d05861e84a428dad0f860a5412f978a8f87001c2ef85e100ae1f0c3788e1f2ee60f246b487211c2a1e041de8769085a111ca758d2a8f8703740198e19078e469c70a42c380820b0a3d0c7a12f0a1ea607580050ee2042416f94851b591e860038033025e49246b442959afa03ac00287711b2604d408494851b5a0b7c6f7829507ff0d8c6eb42959b2604d46be802d01961d3c3b382951a56531415382c3849e370214ac02d1b2604d40658d7d0066001c08186cf0da2178c2f0804500e2009c08082891c3a06a490a4007a906001c6eb824f1b820d7c70482a51bae385c327864706ca1ca438b86b3168604863988b40814f17742f1827d050608d46d64007800a1e841278dc10f521d640908d2b052a342403480071b26020c13e976507fe36b2003c1211a560a546848069000a1e841278dc10f5201041618e170eb200b409a97811b5a08fc12b874f0ece029c0d88006814f1184053429586c6178c2ee85251b5a093c6e080050f421dc46f782df045609f414a80731afa03ac084813507a10a5632b86472b2610840be81891afa364c0759782824300143b88045290a36b40908d93026a1f0c019807123da039c14a8def05be042214ac6570c8e0a540c98421272d1f0e1278dc1000a1e84a428dad1a121f0c955c3631bdd048600287a1049e37046d681211a120ffe1ff8def0f870a1c11543ff9a1200143d0824f1b821ea43ac8171031635f470d83ff2a4904860c39731024237ba3d4ce170bba178c06780c3019203346eb8d2b1a12364c0c385252e6237bc6d6812184fa08aa002c24f0efa00b46e08041000a35a4097978d0e421d2c09087c31c2d04866e080051ad204bcbc6802d00821df4390874b0242342406380c50f511f0e06780cd0f53375c1e8c3671b2504860198dc1000a35a4097978d005a01043be87210e96040c36786d10d9a177c0908e19291a4aac70a93cf05d638241ae8dd7019603046c98d2b008a01c40b794a4824337040028d69025e5e3401680410efa1c843a581030d9e0484266850d27c61322090c0e9025e04841758e0906ba0f446eb47219ad2177c2f082c30e421bc470f83c91c2a0ef41df8443088e133470e8d2b038621ba390c6d10d9a177c70c83c7291a5dfa161c2c31c2d00160028e090e420d746eb43d181960f42390c0051c121c8405d80c7019603046848d931a5601c40ec80b08e43370412c80051c12010401687a90e421d2a3d4c5dd0bbe5dccbc34721826a0f461af8d9285870f44a5186f11c31001e1ae8e08800b370432c86d1066e0014bb482a51a56375c0038adb068e0d2c1a08363061e1c844f781f11c39001e3278728800b37043e1947b1bae09640028e17019e1acc16140059b8251ec6eb864f066e17742ef872915b61c8470e97872ee61ea43b287f70bc24edca6c8e151a56180ca0080c1000a001ca7783ad03425e46266812aa8f70cdc327947b2f1f1ca456d547b866e37043d486590da2177c2f087211c3a0d9c1b18d93061e5e34a3d9465276e387c70a860304960cf4501578d84b65e2ea328e1eaf13010412d874aaf0f18ac70f5773aee60f24baa8e14a55b03a49565785830e37bab98c6570c8e5cc49cb5783826a0422bc0d76504fa020abbfd2ab1c295dee0a691ecaed71cb43908adaaed3177c2f182ad2ed153be2ef85e329de5da612a8dc0aeb702fc0658d22ae9b00d4ba655d7abae068c0d28d18ae8b08a454a56a78e6a2fbaaebcd5d036e3472ab1c0350bc6178403a80f1004d53ce333866d19c94cce0a0856f0a7e4ccaa57c2672c8149d68c5917ea4c702fc709c0a50ec636ee3ca82069b4b498c62196a7175130c6621873518812b6e12794650cb21b442ee864718621c5c6d28dcb1c0a2b6c1ae830f1c265214bb38db905d65d146ba94af008e4b1256dd4651b4a37a46188e05049e372c32386590bbe52146dc829905022b6c542824514b93696618824f0cb2177432385df1b765dec93a8ceb17da0914a428da50532560293ad77b1b7630c432c86d10bbe0ae41ae830f19d62fb46208e3f8dd61a5419c95629b77191c61887170e6a5daa618c24f0bba177c2f1836324ea401c71f977b046653cc357975b1b7630c467054f38bba177cbbf4e3faeda49d4127835706ca0d8ca328dcb1bd2368c70982a515f60bac6ba94f30b7e38fa93ac24f06ae)) (q (ReplayFast.packedGroup 6 0x111c8e0441d8c8e51d48d88657084e036480380390c9e177c285841d23b2115c6c9c04500c92d66399816883c300140f0946927de2d626b4c35f0e51078632b86cf0bba191c2f09007072e4f642af81e096b334d42e18d36883b191ca3a91b10cae109c91e8d310b8e34da0f0c181084d02a600280a9083a0014803800516b2371436785dd0bc207846b484c49a9b193c1b087289a97096414283ff854e50920f0c5df085a47040f083ff0cae177432385e128ea0e5c213816f0d9e195c29a820b085a56525acc42d1063038423b477f867a2b6a3b9c12f2751142668584371a2510762ef842d2382365421884371b3236842ee85e1072e0fd42a98cfb047e1d6c3b99007093e51a4367841d1a8213140cb878529ea357220ec8310aa6401c24f80392e9e366c1e3841d1aba13540998508883b044404d8047297a4a82054c0050bba177c2f0877f015236548e0839707ea1074a3485530886367467d8da1274a070c6ae97550b5a366a20ec5dd0bc20e5ca2b85df23b2470404d864f0cae366422c946f09ea366c6ae8b59083a17046ce4b5987ea127c32b864719f6109c11f84c10eb65a046a040a9800a17742f08b590aa60e5c1fa8d4b1a1602f4034823f0eae1d8c05493a51bde0d7c7054d4ba00e154ca34809b0072177c8ec8d4b00961b3c36886cd2542044426297552551352e367816d0a161312695c14b2ef52d6604d80050c9e195c36785dd0bbe17841cc839716b247046e28d4b08b12d66002809b0cae193c22b85dd0bc20e5c32c86d10bc6364c6e28f271a56353411a816f030e5ce46d78df3062a2d626a5d46f27b11dfe0028d4b0efe36b26e2c181030a34aa3bfd4650efe195c1ce864f0136115c2ef835f1c1e093c7198dc5055a2c5a3bfc5dd0bc20e5c1fa877f047e4e943ab8763274e371c6ea8def8c9e0cdc1a5978e9bab0d9c1af8dd49b8f1dfc2ee85e1072e0fd411f87570ec64e9c9d281a10eb202f4015803d0136177c2f182a71b8e0954a1e4dc7a00e127c2a994690bbe178c1e482610e96371c0818dc106ca067494582551ac1371e2a980390bbe178c70a8dc7008e4a840778dee9b8f401c2a980391c125d3c08892a10092371c0998d609c2b05b4704c5df0bc637be12a8d448eff154c01e8d1507920d9c68080c104c21dfc6f781d181ee07440924defa00e127c2a98cf702da33d46e0c12f27e51dfe0609007093e154c01c8cf9249233dc0db94eb0ece1dcc3bf8dc08ed71eb43b547878a26136c3c34dd7837a0d846834dc18f0a03b467a94d72e9e343a6d6c5dd0bbe17846cc94690aa6401c1cb8cfb07ea00ac03480bd010a4e943ad81a10c561dcc3f3849f1b4636b46cd974f1a821e146ae824f1b460f241ce97752f220eba6d6c3c90d9e140426294851b0a097ca9797351ab9352e002845f0b8e352c6ce947528e5364e2ee85e1073235a62af83969a97171c0028657073a193c04d845f08ae17742f08d4b1ad20e5a6bec25524dd35a6695855f200d352e32b86590da205bc0c49739030e060418a8dff1aa646c479385dd0bc608d46da8b5985be2d645bd831f14c934ae32b85dd0c8e178421383969a131c3c6c745538bba1784bac43ff9c6210c471340a7808e03dc05341e1886610dc7104005800a352c1ff8e1903c206142e88d9283c300146a581e101de0ffc36784c3022507866b483ff1c32154c70d80051a9607846958d7d0d9e130c64f8d089a571b3c3e1c047009613ea1ffcd2b1b2607841ff84ef1ad2154c3e14d2b83c20ffc2778d690aa6386c0028d4b0cae1b3c0b685350a16327e32b86471bad0a5664f8cad0a76334a0f0c295000a352c0f0955b1ad2154c70d8e191a56487c0b68d098b8a364a14ac0051a960784aad8d690aa600d46e09727243e05dc0ba816d1bde34246c982951b5a52e44574dc187fe51bc70a824f1b8200146a581e12ab635a42a98e1b0c8e177c2868e090e2a385c301978a9c2f25bc29f89969c1300146a58111000a352c0f0955b1ad2154c70d83ff0b96171c6c98e172a365d32695c0051a960784aad8d690aa6386c32b86cf0c8e130c6958d931baf06040c184290e363132695c0051a960784aad8d690aa634ac70c4553800a352c0bc85529afb00146a580350bc61784b93945d0aa706146be8d931b5a387a0f0c0051a9654346b4855303c235f2695c5c51c35154e1ff80051a9600d407883d1029a07b48f68d2b1c1201246e0976905d623420f0cdd707fe00146a580350cae1b3c32c86d10c8e04ec9d181850302060c0ef81e11c3610a46f783150e36382462682f702225ba42a992a085a7011416953a39b2606843e18e1f826200146a58191031e37bc68480c5052a52b470ec7592a25375e0d080051a96143c0a88d7d243e03b40c88185031e37bc6c98d09018a0a549d14dad800a352c0d181ab1afa0f4469547a181de53521ffce1d07fe386c0028d4b0c8e36b43d0871a9b5b195c32383ff1c3e10a46848e1d1c36375c6be85130d9e14bc0028d4b0bba178c9e782351b5a16cc6c981831bde0a1cb3e8acaa79f0ffc0028d4b1c36387c70e94b90f43060c3d04e1f9c3a0ffc70d80051a9606043d04dd7800a352c1ff8e1b1c3a05b43d0c5b31b250ffe70e80051a9606142df8d9287a30114ab142c38bbe17841df429584fa0a1cbb28dac814f178c2f080332e09) (q (ReplayFast.packedGroup 6 0x51bc263976f19ea33dc26680e9000a33ec029800306f6195c36886470f0a1dbc3bd811f016e33e40b981710852344438d8c4d22f2596205bc0bb036e33cc22880b6815f33d40268d0b19ee001467d8053000617742ef85e30bc2159c16184cd077a47e456d80af095234440b9818b19f234140dd94b9275208d416f8cfc815f33d407487850ede1dec2bd811e809b33dc00186cf073a0dac0268cf501d202bc2b384db09fe07840f781f519e6070c21b803a83eb0014a238cfa83df078426d856700060dac36786d119f257740dd803b0ad6289a0f0c4db0ace000c1b5839d000a33ec32781a10076142467981dd0e5a15dc56d40af815e34340678d01000a0d9c67d40af9a26001467d80af19e6077c05d94b4815f001467d80c106ce3402026ccf70176000c1bd86570c8e013426684db09aa344c68780af19e6030c686850d097a10a423c40af899a001467d80bb0cae1b3c1e881e103be34340c280cf0a6a34046a685a6809b0134686800519f606142e38d10809b001467d800306d633dc0298057009a33cc0608d0128ca34540b68cf901da375c08f87810ff60eb4301824f19fd01360028cfb00060dac67b80bb07a233e4076804d007610b40c2800306f6195c323842929fd01361e88cf9034206eca5a8d12800b015c05d8003018a02fc05794a119e651941278d1519fe34c4685836b0c06001467b804d19f203b40d181e1075a116ca4841e19a62342c26d8d13028f112c23b404d800634c4685836b07a2548c67a8d13035e136c9e3886e800b031405794a128ca345405f8cf3049e33fc6988d0b0c060134022947d0009013600185dd0bbe00dc026897e800b02bc06280bf19e652840228005006a4902026c5e919f9001606280af19f2001405f8cf3049e33fca5094651a2a34c468586030176000c32786590da217742ef81e1052233f42f4804d03ea341c18b81a7140628dc0f8872d0efe2f7a026c0af018a02fc679824f19fe33f410880032942519468a85e919ea03ac6988d0b0c060dac0268057006217742ef801b00ce07bc68381a700121cf451b87fd0f1207c4a7383ad028e15f468941ef83de04920f0c203032901c60388033234e07824c0c04700c902be01980af0bc600142ee8525017e347c69c80bf1a5a02fca328d3b017e000c2f480bb0bba177c1278d210c062604032403b80a6015c01d4d398176012c01980649a63111c14448e985be4ea22a9c00306f65dc430197528513177cb9e41f583de02c2057c071008a00cca9f91ec807700ec08f40a986d60ea201dc7810ff60ea2002c0cb019a1b3c368975b1c1637740228071006647b400281150076378c0be818f020100ee0658e0b2eb603346ee80bb00e216cc6f2844b016900166b182890b7e3792001c005015200ec0018e0b0aa634e2001cd31000a02bca3a80a9200e127c8d883f503ea353c68888e91b02191c32b8427000604d48dc85bf1c72548ca7a8d37035635c26a7c0050aa602a405794751a62174c71740a78bba178c12e82331b69000e3cb8005015e401c24f81f501521dc49dc947523620fd400187851a9e154c6b780a71ada17246b84d6f800a02bca3a80a91afe17246c04d4f800a02bca3a80a91a2233e467b85b329ea344a001c7590ee2000c0424d39807602a406680cb1bb9095e696946f1a7100ee01d8005015e51d48d883f5200e127c05481f51a6234440628d6f1c4a353c12b8d809adf001405794750076344432391b10cae109c1fa85df238236b4a379755085a34dc71c8d7103864e926a7c0a9000a02bca3a803b1a62344406291b128ca38f40fa8135005a0fd41e48d4f1a6e08fc3ac9789049e37226a7c005015e51d401d94651a6238f468881f5200e127c0548039008a093ca3e8dc927ea35c2698c5cb015123a60628257a7724df4a9241f5800a02bca3a974f0152172c6a9403b800a02bca3a974f0152154c6a7803b02f600142a980af200e127ca3a80a903ea371c2e485bd1a6e360471c93b928de1dbcbab87631add07d606d80050072364a01dc0db0bc6177429280050aa600e46e296c700ca195c327804b08ae012401d8047015207d409a8005015e51d42ef975704ae36c46fb8d311ada0b7c0d593a911d20e9c4714257800a02bc803849f28ea02a42e483c51b6a35c46e482571b81371e0548005015e154ca3a85cb1c5d371600280af2e9e154ca3a80a91a9f354c2e48d4e9b870354a7240af800a02bca34946d015135f61278dc29adf069407a40afa8ca001401c86cf1b8e154c80384c5022235bc2f085e3008e009ca5e812502524a8405781f1246535be0028dc7200e1b3c26285dd0bc20e5c2a980390cb2178c6ea809b1ade08d4944961b2aa135be05485df000a52348ec8def1ade35ac2a98e09000a154c6e280a9017e17742f0839707ea177c2f1823f0eb635f43a74dd59b8e02a46ea8005007201149204e0b819603146804e099a1e17146884defaeee388c1ea8e289adf04e40988d6e9bab34d42e28d369b87010c0208dc29b8f38b40544dc5805e00ac67e41f5819a52ea0f0c64f0cae48f405881f508a502a6054800503c234740228dc501ae4e626e2cd9928e651d42e38d9c883b1ab4a3141e1800a00e42ef81e1200e1bc420e80e10a1647648d6864f0bbe01941b3835f008a348c3948d3b1a5a348435794b69b5b) (ReplayFast.packedGroup 6 0x49ea4b5c0a3291d2576135927092971b7c9a8493780c600dc13e82bd04520b24847420392ae080c8ba895c8407255c101923f12f1080e4ab820325aa24da101c47f12ae14ecb4f898b0dba19bc1c083dd19e64bc4101861725d216d4a0f420392ae14ec1ee969f131633cc436896b193e252c23f86dd26ee1bcc280820325d133ce1c0847f0a761b7441c883724d220649118835906a12aa64fd6b3239a57a264dc24523b501c60388f211e4610bc78f49578e62255c399899c92af1ccc4ab4c9587be475caf4495792ae45f44654957992a5a7c4c1917512ae0e04199918300c600dc01c92eb11d611e42ad8229213e25c42dd8c06992b0ccc8c1892c8f6b00cc01b8273064651321fbc3f708021ed43214bdf859a254251bc437274915361c0854d146d2e6e108892c946f474c933916a93530c941b449998e6a26a2284c50913511216242842892a3175492a48e989064c7c99d48e5850a4232417d2210c824d7a3d7c673207106fe0df81b71f3d1e2677181bb1d591dfe1fe823e8eef1b4c26444c78da6131a270cff509c23e5a396c575285d1c860bf91768a4b518428d4513893a49e2284c735134512161f28476875311dc21543618a76209218bc3a723a10b4e33a94ae858317543a487af25350a460a891ea84af1b74974422d8cde08a4abd42118cf657ba101c9a30c3226620fac38122d507be1b5805f25f21ff424f93bb0751078606b93fa83bb035416440b78c1a18aa057c2a70581023e337943e80e301c489a8431226501c621b843322610136002800306f61b3c36885dd0bc601340388d5d031206040b781871ae234f426481011ace12a40f08d19018251946b18d750a4a357c2f494a680e3013400280bb00060dec32b86590da2191c047818102ea063c0c68d771b3a1c6c6c78315015e366421080c307f634746848bfd05ee01c46c840af800a013404781810bc61774057852502ea35dc0c68d8f0c8e063c38d8d9d00060deca329493016e3474aeb806f03ba1c3c2ee85df0bc6337c12a977483bb001402982c30512110c26693af1b4102de2f185dd0a4a000c1bd818128ca524c36881750cb2063418a8d8f0c8e063c38d85df049e34c4bba8a0317360c7466f40af809a023c0ba8005030206343678657031e14d46c480c11a3a078408894850c8e1c6c6ce865905323614bb0940a811f0134019800500a6015c001837b0d9e023c0b7817b02fa35046ce84c901d212a4085876f0fea02bc6c480c1019e34746cc80451a62548c6958d951b424e841b584db0e4102be0028d8f1a820134001837b0bba178c29281ef1b09023e026800500a6000c1bd86cf0da217742f1810103c2023c6a08d1d01d203046c4852528ca093c6c294931b0e02bc0c98d8f05be04243bb822c815f02ec0268033000a3504001837b0d9e17746ce84c909522544032408f8d9e1b44080808f009a00cc029800306f6195c2ee85e30312061cb9c84c90a6a02bc060850d099a02dc2929465049e07746a98d811bfe36d40db88e883bb000c1bd86cf0992177c14a8c4d07ea5c6c8f6804b2986012c00180e909524f5c4728df305be36ba05bc0031af2378c6a380ed036e12a49da40af8d9e195c0c4853500060dec264973903c2014c68b8d371a3603a42548c4d0a1a0fd426693d72992095a047c04d0066000c1bd86570d9e196436885dd0bc6178426380af0a4a07740fa8101040606240c397390a6a0c5405b8d351a2e34dc6948d1f094e0b7c4728b5b16fa2e14013831f0a8a02340478a98816f013405781dd03ea080c0c386cf0312178c2ee85252e72000c1bd84c701860844a3280b71c6e35446d98dfb1c6a17a416f948a84231b3c32b853500060dec3238421189a38ba05bc5e3009a177429286cf00060dec263948d0586519405b8d531a8652646ab84a3090902de001837b0bba129c05b8e291be636bcbb894a6816f03a405b4203800a014c0018d9b1a8234746bb84a701d2030caeb810b1b321dbca4682c30ef6535c6ca41f58bc6177429286cf00060dec263800502de05ec6cd8d411b0a363c25381ef85be2dfca32949283bb013401980bb0d9e1b4402281e1020234ac43d40af800a02bc6c48d9b1a82030406780e91a3a36646988d95016f135405b40af809a195c36786d1031205bcb9c85350202078405781ef1a6a13540ee41ef899a03046f082c309aa3762057c1ef03ba030c0608ddd291a02ba0eecd231a5a0774a5441ef8d9e0e7427d80af0182345c07480b71a69078601985e30bc20b4a05bc0570006129c41740af8d9e000c1bd84c72e82378c64d853f19290136bb6804d018e032400280af1b320d9c6ee40af817611dc00180af009a031c05e8d231a6237641b58d6300ae1b3c216844b09fe379428684db093e0ea4a6f87f708021dc46f18785097a351a057c367009a02f400280bb00060dec2ee85df1a3a01146989465049e5dd40328037292625fa026c04d1a16001467d80af016e51bc0ef8cf3018634340eed48d058502de057800519f6077467980c11a020d84689864f016d0776689800519f6193c0ee80b7aed6341a057c04d1a16012c67b800519f6014c001837b0cae1b3c2ef85e1015e00d40c2816d1a2214d467c8c9f09860444a3791ed1a260efc03385130376598a057c04d1a160b0c367800306f6013468580af1a26)))) (q (q (ReplayFast.packedGroup 6 0x5bda4b8c6db2d8520ee29d883a8f6b5d3c3da440388c6100a4b3c31b297d0b8e36d82e2883b117c20e43758ca60dd24b0c58f2c85256e1f2948892af1b74b7949558cde56fa4a7c5812675253619c964a92030c6c48049478cde55ea084c12f021121ce06b887281530f0c05449438b224e5249bc0bf2989125624a964e920716544814931817a5b2a496c591121524ae37c91f290cf1b74433491d867e56b248bc67b22a9243637c929892131be4ac849058d124a12480c6df292923f637c95d28d4f1be4353407d8cae01f247bc03125f123b633495c291c3002c927410981d20422048c00b0726124424791f1012210a246ac80f104d18f6320863d0df211fc57b96388aaf23542ab48cf834a3aea232c48b08c92316462853f0a76256a462c94f0a9225da2abc9a51186011402585570d021c52461c73513591a06322864b08ad155e03088d5118625342ab893b08c223144d689a50e2a1a0416480450d02233c47082bd2afd231646a894d0aae24ec23088c3008a152c79680a311c1155e46a88c507d243642ab89ad0e6a26922abc67f0aae05ecaf048eb836207047cc44658096011c28584fa813f0f64232809f087523760d881ad1d7923662e09074918b16a446a897b129a15ac462853d0a7e24ec96a89ac91ab1cc439992eb134123160258045118923364e089b7074e26ea465c8472842488a45fd2f725b24b722c1c4ef0255137e34b857709060f7c2c184df0b8210e2365c47f0dce1a2c19e95690d96508c451922d0e46145c18148bb8346047a456d43b0225221601580bd0e8121ce22380b290a312fc08947b5897e5b22389c71325451d0e245926a8c0b1814284c851087111d6062952488070f64346843887530aa415390c886473c1477b82a51e310b863358265057a0a2a108c31b195208a45e882cf22fe5c8c592420380161b4cb9f964f004d01c6099811e80cb0a5c14e82170465018e00580648073002c9174037830605dc0fb403580162602019c0c3086202aa014c6d90a864c24ab740118016457c1b4400f8c8a195414f400d9e1243a415690bc801700d4005800d11a9002e014800a801b003428488ed05c1002e47680110a12003491c83bd001e095403880350016018c05a88eb0406251c49889950422261c3158619126e23343da891d006622fcb008967074e433c79582ad224100ce051833f1e3900a639a8070801b01c4101803700e200d4101800d0e6a24c2006c00d00c623b423b8509069e0d440388203006600a401c8211085657f439a88ad128e22fc48e897508ce261a160c6db0581003603188ed08ee1424191800d06a204941a7833700e200cc007801100720eeca9d84030752108c2a8842b2df90ea601a88eb040624c449583a91201100e4768011077a23ac16680350406100c5018955125626544b086fb10ee11f410886ed0fba25444bf44038016018c47680b50406100c4a388bf12ce028c1d3811b1d69100e12286eb0d1e23ac16688ed0dea1b6c1d489051212243423e95e487530c7443b895d0fbe1abcb2e432380e2080c39a88fc85c3018c019803907521ca2038c203133a01c44c1866d11d61b6c47688d9006a24b42848063006600e423b8423085614e43949433066e4a5448b42c1863a596a038cb9b006b00d4476894304061cd44a34035806a236410180378e6a237201ac2030646232c01a806306460b2447683f508ea142400580b5002200e4132913b077a01c416080370146221445d90fd086e43ca01bc033006e392477682831e050b0633b83d911d6080c23183fb133a263c37a86db064247f4388403588c2159c031832305921a6c1ec88ed07ea11d401b80390e86028c44288f704ca22ec6ef90891bb6562c44c90ed050e00dc03188ed07ea11d484488eb006a3d741708ddb1bbe080c01c840308020b048b288730e2226744c386b50c2e17e245dc509006e0aa415e828311760d4484d48f78406232e465873511992216019800f1d0e0a9c442474380c60c8c164869b07b223b41fa8475001602d44758203006a00cc01b80391e4239247768ea712ae3c0c21d840305060b7c170880b25fa2332191c69b07b2018c47683f508ea002c05a88eb040600d401980370072118447b8d331e4239247768ea71a5e255c20182df05c23c3c4b885670876202c3a191650e2209ac191891c92e314244b1c3570e5523de230806311da0fd423a85090406003c00880a311ee258c89d8255077a1cd44ca89a311f9258e10189630e6a22fa4b1c5090406167c2cc873512ce25d497b883906a2203c91c92dd132923de051846100c623b41fa84750a1223ac101899d11761b6c47b85670b3e16644b1897126de0c74af5891691ef1424476800f002244ec12688f7077a263c4d1c245219a10dc8694957806600e479084011c91142610189570a11266615e955291db255c47689a304062662476c8eb11da327c19b8cf306a20d3c45d88f7122e4d2c18e93332c0625c2679c73511d9327e3508728931706c40e08f9291db1a8439482032dc222fc46e88eb066e0d3c47e891d059a47e4135960318a2159c4ba89670906220c376811b2b5a1adc3ee48eb91d6080c39a88ec92f3507411492748407080c19987170c8a1ca41af820326e2003400583330e2e191439483510e4e460432386fd001e0b6c36a852302d6) (ReplayFast.packedGroup 6 0x220c09d961115891e3638f87b715a61cd4568478b8236120c2ba81c90f1a1e2c91a91f726824bdc28d8ab5153e14fc96b8ad297bb2b04562848314ae15d4135882514fd27b630c93728f6f0c9c9b887b72d164dc43db923f064e46648c087170c9a35e41fa856113d92f4672b81ab1c85057616c815d0621182634a860893db2e644f68b87173e2e9c5f28b748f6f0c9c8cc87b6967344447ba82df2155209e56f846d154d1ede91f9371064e45f48c091830e2e193459c8827159a318c11487b728a20c3c1899175046a0b641cd8ca5070242646bc8173146a049481381ad1f551ede59c917d247e4dc44138acd064e0cdc1a68a350f6e45d465247b78e2e191466c8b330dbe08a45ee94c119aa338440d918318c6460429c8381262221143db93591aee5bc464388631975209e59c85d5064e1c5c331918322fa4dc437c8827150a2fb45e3822907ba2bec132868f0e922114988917517a1209e8ba8b39064e1c5c3318645230645f49b88827157a314c1ee822919661be436f85d5164a35b4132954f298221148b28caf26e61ee46544d7f8e2e19346bc482796720c9c38b864d0cc619148c08539230645f49b88d79138e1b7c1148c07104d35d63478748904f08a436f85d518e62c4c50a8265057a1a3ca608c6f19c2209c41c8d749af30d34b224d7596260d142b7892b18964d04997960b18b5338693487bd26e632a66bb9364938f2b7c55389c717cb15bcb6d4b39864e1c5c32686630c8a460c8be923f26e22b545f28ce5059a45d465486e1199e32a423f86f918d211b46ba88390f7a2ce43478d77057a33826bbc239049a21ac19b94509aeb55f4423813b0ade0c4c1a68a3c99c320e441b884926d61ad49b28ce0980f11fc1ee83812622301c6ba884d0b6a201c2024d7587024b9c9884d6f8a7615bc28d4d6d8df2314c592954f26b92f969b88be484070b5c16c839b04050fbe1978194811b023413a83ee97c31cd45d34b3586720b02572ca6b063e2d7a4c9c27121650dce1b98398931b5a5c19e834715c925f65cc8ae9068e2d324b6c5d7074e441a4b0c96122ed2556a9383fd27d1254e2ee86d4925304842b69328915304842b69608905319145d08735232a2e8a40fc4bf0a1910ce07684d3117502ae21980aa8cff0d049c344df824220a491883a709bd18de37381210e8a15b437b853b08fe146431b863b0e465b544514121824219fc2b688a90e66207a473cb6315224dcc61948c99d2a0a1c84e481fa2ea2f3437396fb0e45048609087330e622faa090c56d11521ccc37387230d32048233fc731119222a433f856d0e66207a464c8e706660c9446448e78e620bd419987330fc223241978ba5283a2b72464c7310e6630fa33fd1990e6615b438b867f11921b9c3918699166a20ec58748c9978620ec5f0481f96821a6439186e717d51f368cc87330ada1c5c619867f10762fea348c6912e411e8eadd959e87df05341f74453a812114a38ec6f92d79157606d82c886631bd423f90af24f90cb6196896d0f4648fc4c9432d866214e43d189932302239c19885390f46264c19686df0e390cb618c87a3132600bc016855d05d20b3c1968a028abb0cc429c87a313261f2c934855d0e3b4b944be455d8f46264c018916b066a2322198c7a3132600bc018802d12aa280c47382cf066224a438e897d0dbe1f344a991570aba232418c87cfac7645aa3e6c8e70e3a25f436f87a313260cc449485630cfe255450182cf005e00b423f95c7103e1f3c17483190e351c763d18993066224a42b189551406239c167802f005a436c18c871d0726254c23f86e12b8e1f34174471d805600c40168e97031a3db2198c9551406239c16787a3132600ac01883dd0662102440187e510321f244c68d6712fa19e438e86e1246e254a38ec7a3132600bc01695c705d2254c18c871c9acf00bc01886df0bdd2636015803107ba0cc420488030f921f944aa8a0311ce0b3c3d18993005e00b435d847f0bde0ba44a9897d06325a1a198c7a31326198c33b8331119125563d18993131a455c139832d005600c44aa8929012e158c8368e97253e55424aac7a3132626348ab8953065a00ac0178955233225f24c6c7a313260cb401580311192239c4c6895308fe1b84ae3881b100a460c49483dd0cee10224c6c7a3132600ac01885610e3a157486d8663125225f41ee84090fa71f4c8b547a38e6a2632084c22b05be1e8c3ba81089ac7095401283bc8afb1ba41d386930afa0f7c24191ef0871002e005961a9a57002c6954d5f801649026aec00b27653546005975c9a9f002cb934d4d801647d26a0c00b258d34ee00595f49a73002ca224d358016510a699c00b284d0ede00583b69a5b002c8af4d2980164922691c00b2475348600593209a3f002ca2e415f8016057a68ec00b282d346e005939c9a1f002c9bc4d0b80164a92446c00b1119342600592a89a0f002c9504cff80164b1267cc00b23e1123e005848e99e7002c8f6462f801618ba61dc00b23592e6e00591a6804f002c0134af787fa397a4ddc285050239ea0f7c3c303dd26de3679669000526b636b921a86a7053c1a992049347175436f82cd10f9267619d9584932b0fd4b97498f8aea5b4a4c3c5791875260e37c8af693030d1495340af818202ba160c2cf058125fe369956a92f714ecb7c49758df2)) (q (ReplayFast.packedGroup 6 0xff428684ed274a10c481449ef9cd2174c73d49db806200bc0158e7889430cdc39484a104160b24a25839b13b65b247a849db81aa036c05d833725461bc428696c9032a4f14932860f04a627348da84ef05b6083c4f785d31f2a3d1c8199057209a04bc4ed49ef9eca444c7e390bf209e442c09a89db85d6534a4e6c9cd222216fc82749cd8b76174c82a497b8ab62edc1a589ee894325ec2508987047a1ccc57d44b7866e1ca41b4820b041a05cc0c4940d062630ec33c84b712f6272c4c38ae3149608a457a49cb961227341a48af0936b26d44c38b09069227324dacae314960c6c5784987867a276a4bdc55b0f7f1efc1a3834514111efe11e8733176d156e1a08339067e27e225bc4b7066e421c8028fa7210642440dc82a5139512de25b855b05ee25ec3df8a0292f70bdc7d18e77210206e414289b28f7f0a941228fa5037227ba33cd5cf00c5156e80182a50552400476194cf049912de25082f7200640047318f7f05d60a1452544a195fa2c0c5808aff12f62732193c2ab064e0cf43998bc2864f12dc19384a0896f35fc250c73317f50aae8be87bf114645bc155941d0ab50aae3df88a705560b342508bab24d20c9c38b919917862bcc3228bbf19c227b45e044a1a2fa29da155d17d055626d455142ab8f7e0aac25084b7123a280a25bc7bf0556128448e87bf114e0aac25087bd175657244c344a191462fec63587b7064e1b8c37b91991786319c4d188a724d24664633916b04521b7c45287c905ce1c642508c4e85571efc4529257114e49a425b82ab17f6319c3db832726e61c5c5e186170c8a184411c89f0896f177c37e867925ca18a49939301096e4ad2155c2ab123a2fda155c7bf114e1ef4934889f05564dcc18c86170e2e1914308823910d6261e399898693e31b9c17749878f6e2bf23dfd17d149e1efc54b87b715321a7c543898717fe2fdc8fc96e12c0631442ea86df0ace27ec5fa8bf30df2120c5478bab0dda23a43f5850124d23b6c9b94987a2fa1a7c54382cf063650748c582ab18ce31a48fc856718a2580cb70941d0fc21e443a287dd246a462c18d82cf055627c462e8b0d141e315408d894f0d1e261c0a085cf03912a6654b8a4f15360b3c54c4a9b8f6e2fec5018afd057a09949718bab120a2fda54cca4f063650748c58a9905564b8c6324a99949e50743ee9257152e1efc54c8c732dc231445878a1118ae26045e14a99949e50743f087450fba495c8c5831b152e1efc54d8a9913e12a6e54d86192c6d2a66b708c5105564b8c62a8a0f13022c324f8c31b178e47e4b70960318a20aac2b389f1177a2eec5df814109064b9429c851a952f48fc3998c5f178618dc54e47bf949e1efc167831b283a462c54b82ab25c6311254bca4f0f7e2a5ca0e87e10e8a2a645f2923f18bd2f96af48a9da2ea313a54cd41d23160c6c16782ab15322a6e9718c6895330b3c18d941d23160aac234868d130e4b8c5864a878c525aea4c3c66b283a1f7c42488530f7a1ecc133831b057a21ac17089990d6a08e411186172b4e479c6329715177d1efe5438a970f6e2fec5ff8afd0f7e2fcc2b88a8f1756261c4fd83511ba248e45fa87b91405261e132868d130e028c1ce83a72aba280c11c8e108f7f2bf45fd84692d1a27ec9ac89870f7e0e74918933917ea124cafe85910c9e5a3a54bc6970aee1ccc39186e717852a1e623891d17e1293e8be855b9546156c4daca87123b1ccc3db455ba2fa2a8c167891d0632460438b91990cc60adc2ad87190baa1b7c54e8a99149e2a5c3998aa72dc231444da8a9b2c5629da527d5e9107225d4527491da2fa2a8c48e8a9722fa293cb4487e10e8a2f9491f8a9c97cb45f4af49175153124763998aa723f25b84b018c51149e159c4da8a9d15365a2424187dd14ee046c37686b712392f762df85b720b92ade1678978955349a437d866f24462aa45288ab707b209acade4ad5802e0b6a569cc8118f52b4625d839a959f49cc2e885d322452b1686385d120692b06011802505b5285e2bb856d0af6285a556cac714aa253453e496f87865402479cf8d03563b3a46bc8d711e625344b74a9f976209145814a8f97560b345ab4a8596be0b345d74a7f96b60b345d64a57950a0ce452e489386820cf4525478d87ba14f428e478b87ba59ca15bc2b715aa1ccc56842b794ae29fc15b889314fe26fc1a282b715a62b3c34e878b158a580c2c88aad15821a6c05186ed0236138c1ce861504721e34547826b05a255723c5cad3159e26fc3c58c51155a1a6c051878d14fe0d145478a9f04d60b44441823925611e2e2878a7f068a2b043c6878b151d2b4e53f89bf068a0adc375824515a62b0408d8bdd155a1654562878d151e09ac168888324864cd25eec69501460e9c2714ad3937e29fc15b8c510b222ab456280a3156a1e345474ab5848a1a541a2826b05a24ac44414a9f951e2a7c4df8a7f05a20ce413582b70ace1a7430a839d156a2b046288591155a2b1405188832d5a40ea55aca7f06720adc26686ed02362ad45568595158a1e2e5ee81410b961e2a55ac69b0146138a54fca7f056e224e2b3859f0b3216845608ac5155a1ee4567835124711ee63768245074e224c8ed42b794fe44ec5678a570d2a091439591f90e4e0cdc1a8834f155a194c4df8a8f014609ac16882b72aba1ee4560916f10ba) (q (ReplayFast.packedGroup 6 0x4f141a885a502d64cb48da41e58f6e12848c182ab233245f4108882703ca0c6c133941d0fbe49a4167953503ea333a0f2cc37045a30ba05bd175016e159c8be918102fa12848cc81e50f9a1c4c5598c9d14ae1f4c6074713894245f48c0817d016e159c0f287cd02761c5c323864523321bf438987d30a2627bc37986170e662b2466596371855144e394835118a24f140b5801f003a144a4f7c4a1233229dc41349d383da169a3e9c7170c9a46043db8d790e660772389c4a1230645f48c0817d016e159c0f287cd055646643898c831592332cb5983810fa51c4e8c0918302e61c5c2388713094205f405b856703ca1f3415591990e6645f43db89d30df60c6c15b8aab0d1a597c8c749d39806309c76d959a8f9b46648be82370e2e19148c18a6b16de2d345c88b9516fa11b41c087330f9a239c394847107360d744e990ec91cf46645c886dd0baa2e5438b864523061edc3e68b5f0e520d4462889e5131e2e220f2c0b70ace04ec8cc917d03ca239c15b89091192299cb6d8a6e9193460429c890907ba14743a2917d23320adc25086df0242460429c890907ba14748be9199056e1c5c32287b7104e1ca41a88c51107623244dc8a7915622a24376963e91cf079405b856702763b6c8c0853911ce0f7428e8745094204848c0853911ce0f7428e883d245a20dc91a883924d2128438b864523321edc4f79373283a30445d88c370e520d446288a01149f4d0460e49ef93de19e45ad883b16c127be5a788cb1695239e25091810a72460c1558b4916d611fc9978929107a1edc9168b570cf3099cb2b41e5a302460c05b8567027612840f2867907ba0f7c1558b688cf314e428e86398e8a048228dc733157107968c18471230205cc05b8567233245f411b817d0276128438b86630c8a14e43db81e50e520d4447c86f32e5a0d742d2861701ca2e6c33c84fb08f6146c41c883d24d22124916863911ce0adc48488cb15522a22484c4a1230645f41558a6291cf11c44738a4f13de099ca0e890906060b445a54a4f8d6a274e4dd89d29213099ca0e83030d8e0b444848b4891cf08f49a588e704ce0c0a31cc639149a08f49a5830311cd2936347868d0d122c5a0f2c7b72302460c0b980b70ace04ec25087170cc614e48cc917d042250e4413932f06d220e441e82b90de649a4424922d0c2e114c3e681e526e650743468c0488a723946398ce52b02301a0f2c7cd0d6a50744f741dd84c628c205bd17d233207740f287170c8a1c9c09d864b23061c6405b8453104e15b42b98abf09f213da413d17d23320adc38b8663230214e48c187b70422209c5538acd070255f41ee926c88a745f48cc82b70e2e1914393918308a61edc1088adf154e5b6c56644538e2e192c322918308a612848c08539233245f427c80ff12522326241847f156103fe3998ac8816f03fc3798453016e0ddc315886309390776250919922fa08dc8c0817d0442079438b86450e4e04ec38c817303ba0da4b9688c916b212848cc918322fa1edc10888e5149a0aac5278a77999e295c6174a4f8ad2309466295a9165529365cc8569171d239636e86e1173d232627e84f98de60ee431541dd8e2e1914325918322fa0d740ee89d0844308841ae88c92211088684b822105020a1c745422191ca39f20f2d18102e6460c2388a4f149a460c23887170c8a1c9c8cc917d046e128432686f3044207942df927284432b4c27e84f9009602dc369814d044129368c184710e2e1914393919922fa08dc250864d0c8e460437e940d149a012c53b8ad30b7e49cc947835d02fa13e4031945501ca1b4c03a82218442343a53bd18308e2293e5258a4e949b1c5c32287270e2e191c37e940d09fa460c5698a4d149d295e18d8ab6949f11c483a85cd20f5293627e8ad3230611c4525c5d30ba2451a51ad5490a3a2df2516c7331995289e376915a9097252c425916a941f0a1c4fdc5e9056d27be98189dd88da11a45f849d593aa1acc357901e93ab402c356900e93a7424c1418e9093a311644e7d44b08f1272635790fc894346648be823709411f365cf8b992db62dd2193c7170c9a35e491f91810cc614e48cc918322fa26d41938b6116ae5b6c5af43278e2e19346bc923f0c8a1ca48cc9183064e27243e64327864e2ffa3e6cc270f9a30da4e4d6db1cfd26d66198c2b244e2a445b18bfb0452301a4d7c733182908465c38abd042230624bec97d0af615d42b78cba92fb25f451a8569145925f62b9856d144d1efe2368c40894345f48c191990e2e193438c923f066e12843db8d79062604ec25b87bf068e0d244d789cf13a6275411689d08f7f1ccc11e44b7896e2b8c1a589dc896f0d1c1a489c889431c5c32283370e52460437e917d23064664323864d0e3248fc25b84a112fa27ec50789ef0f7e26d24fdc31b112525f64c68b5112fa2d3c5a58b4913f62d52507ca0f186e5d145b34a0f93f2283c1a3898d04522c0a507cbab175e2ecc5d68bb113f715b4b6d49f9949a0d1c53a48939126295a4f7c6fd22fa46048c191990e2e1914323864d0e3248fc25b833704160b2406d839b13b60354a2589ef00c20684325864713f240ac776909f0ba216fc01e8069214e42ac28684ef09da139cb6484cd03ee3eb485283791ea64f140a680e910de0dac01393bf0f0127e62dd85d30b9a409c8178ed3205a) (ReplayFast.packedGroup 6 0xaae8be8a7d137a263c8ba8ab28443080c8be8ac90e2e19142b387270e662b32101c2030f6e15b48be82030f6e088407f84a10e320aaa110c2210baa1c5c10187b701fe128433191810a720ac441d83770e321ccc590437787ba1a64132871d1072229cb8685188563080c2b687b68443080c3db80ff0942466438c87331152329a101c0ff0e2e19148cc82b10406088461b8c330e521c9c1a88b031762159c5008719182211b44238c29106e301491a8c51149d088611084a103ea50743f087450fbe201410182b101fe0f7405b87170cc6191c32291810a72466437e871906ee3394910846d147a101c10580812d9206521bbc3dd0e521c9c1a88567108e287c28e4203844207d42508a5703ea1b7c2ea82b1044203fc25087170cc619148cc917d06ee1c641018c150e520d4457f8bad14fe27f415e868f04ca289c4958c0d18a230021bbc22103ea08a436f80ff0e2e198c8c08539180d0ac611087170cc646048cc918322fa0ac48ba8733064f14e44da8c14856345d425081f501fe466416788a90e6609446534221894203fc110856d22fa45d4155c639108e146a110d17d23320adc07f87170c8a088454a87270ace20ec8ba8a88844303fc1ee81f50e2e19148c0853922fa0b3c1108adf0e521c9c1a88a590ace270c9b48141268508868ba80ff03ea45f48cc82b70dbe088415585d507ba1be405b87170cc6460429c9183157a271c52e826b2c4a1e7c40d880704165702155d17d0d1e2972110d17d23320adc07f83dd03ea1c5c32287290e4e0d442b3883b04421a3c8ba8a5084430b3c8be9199056e175438b866322ea1be452889b904d60ac20fac0ff0e2e198c322919922fa07d415b8a6b14de17541ee822114c20aac53987290df20d445248a5f136209ac34782d1056347549b442aba2fa12848ba88a914cd08868be81f5123a29ba0fac0ff016e128438b86630c9a19148cc81f517222e542ea917516fa08843db831328060d3437b868b169a2ba44f2824d057a09944828b930c22185c9118845113e58d43728b772c1a2e22110c22103ea1ccc5ca422183ea2d7c13386fb22ea2df45ca9199172203fc38b864517321c9c5748b4d0ace1a3c473918f16ed07d607f80b709421c5c331864d23321be41ee917504421edc189834d05561a2c4548b7f16962b9c0fa89e285572e0c5a88aeb13d21b9c9854221a2ea03fc25087170cc619148c085392332460c8be822117062e7445484530e4e159c41d4221a2ea03fc25087170c8a46641108b6116b622a4b6d8b670ace1c9a110c73304ce45d438b8645230214e48cc8221173e2dfc394872706a211fc5a78567104a279a110d175230203fc23683dd0df2128438b86630c8a14e41108aef15ce1c9c2b396da8443175413382bd0d1e58f43218749100e1d1c438840505621ad41c082390c2e18645c395a7170107d62ea82650b0e47ea07fc4a1230603fc1558909169207d48ba8b6a83eb46648c18b710baa2dcc37c87170cc619148c0853908fe1b7448e8b5704ce0b443658b750e521c9c1a88567104a278207fc4a123060aac5b740b7844203fc05b813b0942460429c918303ea15b409089290e8a120c23f851d146a0f742858b6c83eb03fc8c187b703ea2e9c1938b7483eb02dc38b86470c8a1bf48ba81f4864f1edc11080ff016e1c5c3238645233245f437e9175027607d45cf821116ce55f441c96ab0d4d088607f87170cc6191c32291810a7246648c1917d0dfa29ac5b78b91172a11b439987b717322d7c133917515d22d7c37d85d516fa0e0428995f116ed080e3db821081ff46648be80ff0441079610c823481ff1c5c0f2856d040612848cc864d22fa35e41938a2d01fe1ccc61540ff84a203fa193c2cf1509080e0f2871f0dee12848c182ab016e140438b8647230214e48cc86fd04060c9c18583770ada15ec4be8a2f13e6142c16686e70daa287423d886686ef45f48cc8220864f0794250919922fa0c9c110c23704410c9e2b6857b137a27fc52b8a2e84a30c6c4bc4221a30205cc38c832703ca45f48c1817d02761284128873304422732128d18102e61c6419381e5016e05e48cc918315a245f40be813b0942094481787330ba62ce4110c22108e22324564425185be394c7b786f1141e3dea101c32703ca12848c182ab230202dc0bc919915a245f40be87170c96191c32286fd040605cc11b8369278a05ac0098075007227447478a1704a23da2101c32703ca1c7c2509183055646040bc919922fa514411a820312fa3da4884825185be4272101d17d2332514411a87170c9a0c3c16c86d3016e4a2c8c0817923062b440be84a10c96142c27f89cf02ae3a3c10183b704a2285c7ea8f69213a088408490ca864f079438f91832332460405b8ad10e2e192c32386fd064e35fc2d485a709da12548da93c506160b5c0ab89cf004e01143404327a2ea46040b981e50e3e02dc38b864b0c8e191437e93c5064e46d436a85a70b4612740f681eb00320ddc1b4803908ad0c9e8c0918302e6159c0f284a10556466405b8ad122fa05f409d87170cc614e411681ed05b60da400b80391d1e1c4c15b85d5064e1f345598a5107ba55323e6c8a907022b24236911c864f45f41938a888e270c6c19389ae845b4cb40b541e5816e04ec38b86470c8a1bf43db871903ca07d639487270a26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17c25dec3e52a8d2eee3238659053d192e325933e94db1914b174a6ba79a108a213c683084d29965348a6d14d615f45324bb9aa1254140b54ab3a0162acc7814bb788d22f2a5d8cb012a0e254a5d7c46908da2ee25d6c46911e12dbea2c93fd045e4f34a8482da896712d40888b6e83eb12cc0fa49b393660c744e24bab879e0f248984ba3aae2440a5cfc911237a4ee25ccd677056d2e4e2af84290842025423b4b9196f62e8c5cb857d17192e3e58d8b29167a15f45984aff9406308c605857d18592aa600e8aa8956300b4018802b1c9d2076a9c93c115fd033e55880ce889f06b40d58f1480eb1bfc05d8aab00ea5baca9040758176013455586d5278a01140f58075293a294c16b844f1039293e0218a4e828f02ec0a38a84971311a48c44b81943e3cd25bec59f0b2205aa5bbd02b209e283c8334b73a78a2ba2558c0cb1561033e55880cf018e39c25b8c01f2b2d2dbead3945b23412db65b681a303523fba5b6cf8f035e40825b5d4932ebe0ada5b4c003052e34046e78de9141e369a3ccc7970ee21e64016878527a63f725b3c5dd033e4f9c2ee819f032a15545b0d3c504592d6e7728b5b1f412d7e1f2845696b707048314b599e723d240e08ea0936b52c42d0923c89c326d42704aa9804205aa54dcaa9153606ac0d98fe295532aa476e449189221234b104b578a7a152c5194b4f8c9a477a080c10119e52d362f095c4969706e47f94b2d965a068c0d48fe2969306cc7554b399d6e23ac7e74b2da03a06bc7c349af81962a620eec1dd0da9103e0ee840e89c313844d78ec103823df2533ca6715312c5e7c081a91f81299e0678a66961f3e647a5904f2056042481b4b0d80d206ac8dc8e130f2e0af4a354b09961243c41e190f896130f3c1e490ea960702ec23c8ab09603079411a8aff8bc61b5257ec281056d0e2e01785e9079e0e2a57ac4832b5d2bce822900b03463eea4bcc9791df5249623684691249292e2df8a4a84bf097c12d908495e33e240d6901695d301d40f4816a821f1e1408781351f252b9e5e88e6a95c70f2c1c34ad3808a0882568d50501312b3673886ad1ce926d64d789b5036206b475542eb85d6325a55fc98715f51e1e0dd8786956f1ab47e14ab3836e3eea558cab1018a03347434ab19cd603248224a85950a3b5405e8e6a95572aac5598ab0941711b42348a0a95472a8c76e4ab38192030c7204ab19ce202f476e4aab818a033405f8e4895533e640e19074954723ac82d4a9d835606bc7834a9b9e5a16cc7974a99a7164e147814a97a08a1ab48244a2f9ec61ab47ae49ff945e27fc74f4a8f9ec23a8c21b8f5a95133b547c981c3208d2a1e7a28a2f1d452a1606280bf1c8529fe03194f9099129f61fa823e911f14fc4474a7b89064d5a53cc3712d0618a41de4a7784160d7cb194485890a11e2324c6490cb6109a533c0c11db9298e20a94f094c33b2c52cc1ab1f0d29567288f3f1ed63d9c015803f02620f3c0d6921494a707ac61e4a5185060222527c03d1d6927ee14189fa938318644e04a498182031c720490980d2242251ac1b303563fba517c1ab03623cf2516c1ad1d7d287e0d581b11fad285e07b812893ff06b475249fd8552384a4fcc0dd08f127ce27a812c93df1acc7bb432b90de0cac3c249e7841a018a4f2ca470e6a29124f1c6470cae109207ac43101ea1db405442938526564a4aac06912a914b6330852d29d1278626a94d708b60eba4e8c36b007527369b38026925311fc49449c78d5e3e3a4dec6af1da126e676b8ff3036e3e524dacf851fea06ac76449af935e06f40d381b91d5926be27081a503463aca0dfc789037e068c0d48ebc8f1326bc0df8788935f3b047be81c31ff925e61438ee692d7311c62795e918bd2476a8e959492135b8c04148e79fbe170c7f048c98ece546231ac53d0c69227e1358d7491270e34013443f848a162c1d3843e909b0914779482799f220761bc80268fa7120c83596be8f9b33e48d7471381c2018a372c5dd0cfa1982365c5432bb24724983443f81461a6c90e955d0faa190421f46a7808a357a1b9d3c10daa4f341b9437fa36a0dfa321c36b0fce1fc49ea83aa842f085c11845f18cae193c22b451d886217c43b683aa8a3717cc9e086d509160dca289c7fd0ec1114e2298a90894312341f685550a5d06fe0d281be892b3b147f881ab1f01114e52c8a81129a2b5a07fc01d01fd0aae44982aa880f04547fd81a303563b321dbcc7316262a9c5ba920318d10dde16782d116a90c9e529833914f50ac680d85d31ff10aae4fc8a948443035403142038b4e327c2d240b7866602da0fac37b072e000cae241dd843e09ec07fc01b05b502de91f8203233202dc66580ff08da08840fa84a10e2e198c32281dd184e50743ef87bd10922cb45eb868f057a21acae486b504724d9466441dd8406466405b891d199502de110820303ea03fc05b84a10e2e19348cc9183230245f436f82290e320ac415587b7280635e411a839b0e6607746508a31070215ec85142b184520c6c133941d2c6e1f7c93487b326224a6c3578ca085571c5c33191810a7246648c18327181e0e04988884d100e2074b5996f11806306c6288e7e844308840fa917d23320adc36f85d504062b2407f87170c8a1ccc3db8acd151a1ca41a886fb14aa26f4135868f05562afc628896b1555) (ReplayFast.packedGroup 6 0x1cd44604475887e00dc00881f50e320d7454b817d08e91c6637f96330e5214ac293864f02f60da406d855d02b62dbc53f443f887e00dc0fa8527033e0d8c613443f802207d4084442b868a10fa084c0370dfe1694b1986a1069e0d74084841d16e60392084c07d1736115c6e18ae9083a4f12008c1f5006e07b4394801102120a4e0bd80970aba0da2084d3db085612ec2864011806e1c640be80370e3201cc0f685a1247207d4a7a825302f60da45ab8011052609f44928b0f0b964344854910f1fc204247b947198e3214323ccc32f033d1c6601b81eb03ea2aac0f687290c9e168491c83c10b320684a7a86ff0a02127c45a84b109761e8436a93c1029e05fc38c800f06d20ae412988d70f32277439a8b9106362bfa4eec73515962b645528aaf117e2b0a3ccd04f1eca444c488813504be1e6246bcb0b13ba59845c4826b12ce2ebc2368aa10672241245ac03703da1ca4322923903d616640fa8715029e067c18c8363123a03940318af3116a14fc46b41f5806e07540b781f506be58cc394852727b507d61af850d006e0754b1985950e52195432285270a561bfc264836717ea05c40b7829d03ea26d6327864517ad05265d88148936339ac9d28ed4806f00dc28648b787d24bb2458c9eb13620c7c4ef48af8ab245cc21195e10932473a23ac5cb1239082670e847483bb1abc4584037806e2b5404a80970abe485c10485a507ca1a8437f9633270626d40958b9b08ae0d5c4578c0d0332299c25a81dd27bd22c639a929314e22e6415e8b072c6e2bb2457d4670dfe02549c192172c660cdc04b855f181a066425a86f100c61e8445888b5116e295c4574c0da42e29da56ac0370abe485c10485a50dfe58cc60684bf096a04442118bf10daa11bc9c18ad494f7280c5838bb51846046ca074a71856e2a0c5388a9315962b0c36f8a7a98231cd450389c51476295c4f54c0d8abe2f060cb835b03392a6636886cf1a11299eaeb8d5a94b31cd44ec4147828e29260658a488413168401b855f14b2082423b8a67097e108c0c08c4494cf00dc2af8a5904160662104c0950412066a52cc55f0b42296423b8a67097e06342114a678abe26dc1a8855f0dfe1ca49ed8187136a303252cc55f012a08240cb84bf2dca26be32296748d6326bc53343a997820ea40d28a5887533b2c0d18eb6806f00dc28641bd837a3e1c76581c1202906f60de83a91d6d06f60de81b71f9d096e7728fff036e3e8201bc25b0aaa12f424f8037182206549f189b5188a58cc1ae8c3d0de2275454b89af0ba62e7c3588a98988b0d44b268b56987b04ac5094a99953241148058b9f1eb9306632794069823096c2aa8a7696af28bc1b44a4d923a233c506425b806e30442ca921f08e221e4526825b03360664088938318312936608921f10f2165401b825b03360664088938305b6005c517847116ad096e526835f04b5304652680370dfe16946088a77033606644fc84b502224e0ca5885f10daa306616d8017145e3072608ca4d0b4a00dc38c86ff141a29dc0cd819913f212d4aad8111270652c450985f101b61b5456acad500c52bce499853d12ed2ade552853d159529361a887290c9e00dc37f820b033606644da91b7025207da3d0c7a112a528be06d8062919f2a5c4ea81a3119e27be3598ab6919f2a5c57986af119d1e86a2c93250bf10d663578fe484b71ca4b1986532a39088651786af13dd00de286825b032229340c880372a3a194c1ac8728806f00dc1ac9632806f060c37f83510e5200dc32787a1181900de0c1964d044200da526ca4d183230442384c2f8e6a304a613c91d184b172c54b4c1998323076378891c9833096c0c18b578b962982526ca4d0a19247660c891c949b096c25e8183149a5b842388a610b961bc448e4a618de22a5a526c6ff04b612d4b708471184a1b54a86825b06a20b2cb708b0b063248e401b809b270627745d783391499284e24a8c1d14262d5c53043338666159260cc6b31831233e46789d4984b177c2ee862b08393076359849484b7096c2864c1b816e159260cc6ad2201247687d86af2295096e12d891d1823580c1ab963296af06940d186b31d6d284e3598bc0892b125460881a503463aba506cb57142614fc5064c119daa06dc7c94c0f84525d8a526ca4d16162774b4487df0f7a1acc351491d84b616942aa891d0ca62f961ab872897833e6476e81b71fed233e0d18fe4880f2f0420388cf1ff51ac63578f76875306e478a425b86a25b84238825b0752011403143a98e52193c37f820b1819096e394864f24725b840d0849f0dfe02ec1048253280e07dc91e80d5032e1bc425d8a9713aa2e7c51790d513de096c358432387520c8c5f290e6981b501c0fb441da8c610743578ddc952f468c54b4c05835a06c47584a6b94d612c425d89e30da9300e2ac94e89787152429d8a3294ab3e740e08ee08d631ac452a42c5842a0b1251aca3517863afa600c07301312fde293856497eb056caff43eb8842063c4f1407f87d601fa5f9c6152a7608748d044218c8e195c2104bf18c8e195c2144a6b936e29aa4e6d45102ba27325f2c2ad21712f5e2fa85f7264a4f32080c6d10d9e04025e8cfa120fe06ec7ff4a4f807e293a5e1c1af1e6d2f062038f8a96e3555c5b84bbfabe64c64ad34b17962e06bc0d1900c87530ea419145f1a8de)) (q (ReplayFast.packedGroup 6 0x116225dcf4d1ce63b8425d8f9c8a5b3a247df8f051ebe08fc923886e85570aac15e852b8a5615dc2b68b148a572ccc2b58b1c897712ec43744c99daa411c8218437136112ee3be87810eb21da404382bd126112ce03489fc88eb3a2487f8f05146e43d221fc53b0a922cc220dd0ff0d5e454a207d12f0d5e439a1c6c73311850c2e8e589c922990b8639a8733148d08b62d385ab07da547210fc0bf018a3912008d50705b6087c14c400f801e47e400841ff84460b82087c0d710f5004600781ff002100de1d485c7080d004601b810f031e003c39386450dfe00dc327810f031a1c5c00881812ab6194c8db88510de2044c0ba92f327c22e4c526410f801e1c9c32780370dfe043c25e96c8821f00dc008800f021e03c408987270dfe193c078872b0ca612d497986d5061608b2087c50d001e1c9c3298533071a191438a80370022556c25f89af08e2103c0878b2d14c1103e2388a0d18390e3601b816d001e1c9c329853314ed00de01b800f0dfe306439342518976094201bc00f006e07fe1ae872a806f00dc00791f927c2003c8fc8037247a0e340ff8a1302fa07ac3598a9a83ff003c01b87270c9e194c39581ff0dfe103c039817d069e4f140b592f30a19103e1c6800f23f200dc91e86b10de2088454b89d5173e127c28643d1883211c21c6c00f06be1caa0ffc03703fe5b8491e41ff8416003c1a881fe86ff41fc772843720dd0d660f586af146a5672193cb6d17a10c364e38f80852732341ef8cd283d307a447c42878822067a0f5c1eb1511097e5248a8484a34c545a6839483d72a74ac18fc0806f1434007872b006e1c9c32786ff002207ac1a78251033e12c42aa80fd0da90946007896283d7003c39380370ca605cc9798a76806f003c395803706ae065201bc037001e1c9c32984b10a6e29da087ca0b0d6601d658b958e806f003c5e0872a8023003c1a8872a801f00dc00881750a1a1bfc01b8011001e05e425f84b517e226bc36a8729061607b403a859501f901d6378807482135c3c81e4075806e00440bc800f097e108ca2f9523135e1ca40f688b708521bfc5f884b50daa0c2c34193250b4a143c33d8337059605dc0b6849f00ea0fd4a7a84b318220424087873514f62e640f582bd04a22bb20f5ca8314b648ac56c410fa0923f0c0d58f0882131abc5738735021225e411f8761107e153c870908b141e43ba084c2b70c322b62007c037002205d42868037002203c437f84b5001e0f4436a81090d421654394830b14a5042601b800f03d623e203ac17902ee4602007c6f100ea0d74008803702da003c37f84bf096a1e8411b80750e4a07b419b817902ee460434285670a02097c2ca810908f2110c03095f3050e354408742878daa0c2ca7441098b2a00dc0f6810884bf004401b872503da03c437f84710b4a2fd420e88792dae14b203ac037002205e40bb91810dfe12fc25a87a1001e53d491c87290c9e1a8436a847107824f040b68bf500ea293c18682b923ca235c1ac825f2252444c89f90ad1fca41dc74c81ad050e233212fc9db149e097c5d5832706fe04c4149921486ff3eb472e8fd9141e3f1a1acc6a108e248e446b81a10b3227741ac9113215a0a1c74c43598d4211c44ed825f17560c9c90a81310b963f82193cb7715990c362388c26801f004401b86f1096a12fc37f945902ee003c39494b9096a1b549e0835d052d003e327800f27821b52183c2170cc10bae1ac8fba8527172c89288eb1e59077635686b321c9022671e86ad1c5d004601b86ff002202244fc93e108325b8435085950e5214344db89f908364f7c18694e8811314343788088828f152c29e8b3081130a4c01b85670dfe140405b814701120cdc392835f06ba0d5c1a7819f2e562d9c29384b10d0a08dc07e94e92342043e5b481dd185d02260a380b70526127c01b80112a4653d437f92392c661ca4a9982530a1e14ac2ca85270c9e26d4580847108ee517c4d786d507ea018405d80e128960dec1c682cb06320c1c68f820f05d6022408786af16b6287c72582831ddd043e5438ae7064e212c087876f0eea1e9c3ae823f1e023c2477e8ef127f23aba193c3270e6a2cda193c475068a124485a8a9f1405022604481f58d5e2d6c50f85cb1e69022657381f501121d8441f87350a9d0bae52c8c2f001a0bac193884b0992277a193c49114010bae4e089be828f02dc149849f006e0044a91845f29ea04ec2b386ff0a0206842d081ed03aa1664238945f177e1ca41b4814725c20dfc12986450ca60c6418382cb02fe2e4c1bd843f05d61abc3558327057a2232193c2b714ca2ab436f85eb108a20cc8c582fd06020c9c320944085d70bac20784c90922223639a8b8e8923124419144c992ce1864414449188ea0ce42e5903e88eb1cd45f1443f8e6a2bfa207c2b703ea186420742eb9f8642f47b182eb21d1103e563853f15b10dfe327837f0daa12c44d74293802200dc37f840f05260d7c1ae8357069e223414b93c52a0e1b542588490881f16840f68477065e512a149c6ff2c661ca429585950a4e191432a864f0daa1324238945f05360e4c9e040118de2004207ec0fd045907d67af8fbf1d12242478240118a1a00dc21f8073002207d437f847505261c941a7835d06ae10749e2817d02d6124443c91c7081e1322149c293006d22d604b855c8e33) (ReplayFast.packedGroup 6 0x10749f1818b0d9e1b341978b0116d608243538a6684b71b3c36895dd04b6159215fd46500f1097ea8b8a9884b7195c36786cd0c8e13fc0c881932e0634c454c41f580f2193c277872703e9081e1e2851c83df035c23c41bf86d60f0c1d641499d5a0a9c7c840cf837e1e2447981af169101e63788078810f4c94adc4079801a062c285800d099a01e427784f1019e2a5c0f78a9727c60fd420890650292021c7359049208e410c8208ed5086e190c3ad823e810f0c34357906f20d23b941bf80a90fee1f9c3ac8767010e0af49d341498d4e2a5a067c50b001a033c0a481ef88e202dc1854149801a033c9f1807909de06441fa84170822081c0d081490d4e0d64a06414983422ac42fa84f109de1334357814904b61a9c12f82bf03de0b8412c825d0af242c48df90d685c30afc1e1804301961d3c3ad823f0af23cda0f7c0cb03dd0afe74e81b31c95097e89c81b31e49096e09a8d59281905260d08e2b228606cc0a48f2a840f0fd400680cf27c601e427884ef03220afc1038e8d0d4e2e8c9d28f08840f00340c8807909de13c406793e307ea0afc170841116121334353825f040e04d47268f59151e3a8c32188c8840f0c9c10387950f2e1fd43ac87ef047e096c77f43278b7e3a2a170c5bf21ed0afe20883f527c613c427784cd0d5e0c9c35382bf00b604d472a8f711d523dec1b58437280a546215fc6af15620afc2df8e9c857f010c357844d092a0f0c15f8ea9086e3dea15fc92305c20afc3cb4495a27210dc792444d8d5e032c22681ef815207bc3fb82bf857e4d820f7c04303dd11362df9138864f16fc8a1430b8e4215920a4c1492a290b86065921484b70dac9ea83ac819f01e427785bf061501e6006817f001a06442668079152e033c170825b0d5e1254a8b807484b70c9ca8b825a85c32a5c9f182e11cd63fc47a2886f0efa1e043ac87690ff6113405d825f160611dc208842d088e41040549042889b54941fa847908e2035c21694eb1da90b8617086af1ffd0b8618680c705c10c363578e7485c31abc73a8f4f10de1df43c087590ed25494a5583f5057a11e449880d71dc9033e7d086af1f2501e60068191019e08240d0860505c2068c0d781ab137a545406b9517089a11e46c1841700f10b86302830d034a1abc1704605892a545c58b42e1864e545c75f4209801a064406793e3099a082405d80c50196097c23b84790cb639942168447082203b474289d11d0508260068191019e4f8c26682e104120fd411042098d62082409882070f2a1e5c3bd8759275a047a110c47908e2035c2ce81f8819f003411086050326033a302c2eb099a1814437877b0dfb1e54098820685c3133417086b084130c343b082088d63196c09886b10dfa3992358c75d0d5e399a32dce570d5e3982170c00d099a1dd409882e10eba3d0c358886e85c304c4266875d161a0b8432d89bc85c31d740988b0d137a035c23c856305c11dd6285800d061a1d8410483f508e245dc60d4761826a3cec3578f4085d727bc175475d82621bf6076811f0d631dec6dd44b381da12ca342c00306f64f845f884708cb73144a8a4651892645ca006c6f100191926399873518e90036006891d06ca3092302ca9713aa233c0d484ef061517c6ac395888a5b031c52844c98a7624a20dfc13b037d12ee19c89868157030c0554433827210ca259c1311175116601e8884815f096405743f38be211621f3c3e707e50fde33b83f689230d14aae44758d3624aa172c6930c090aae2b7882e843b1b6c17241ed8cbe348a006c50b001a07b462881f58e662b6a0f6c47127c21a12006c6a70019052606b821c801b00340a481ed09e213bc328940c83db1a9c1b2800d016e052462882e103da1bc41ab82aa83db142c05b814922f2313423791790a1607b20a4c4712a2a20c40a48f570dfa13bc05b800d0de20d5c17081f5081d10fe39a8c4288371cccb53440f9f72262c75781ad1da90c8e1a583431395052641893e10292258c37f850b001a5b241928197052b2d848da4149aa2a20c405b850b001a16a4191840f052a0cbc0a48358881f16a46cf8e3a8293502c15e814886b3362c69281b31bcd0c8e00685a92a2a20c405b86f1281a0d6417042ab881e0aac357898b1e090aae5c08b5a852b2f0c50e853f14450876226807882972d6c50f8a2c801b00340c6818302ee46ec378850b2caa052c1ab806301ae07f20a5c41d123a5b2432d8649189900361b2800d008a1bc403180d7184d003628583650296065c00680e50de224740a881ed816e05364628062801b00340a5c17b06ae07f2006c0b70de206840cb8151029e00341ab96012ada49940a5840f08361e64031814d08e24ddc12983230a9d05361fa846f055611d20a5cc4d07ea05243cc940b057a13220a4c43f0ec100360cb825f0de2068426694f50b3a07b423883f5001a14b420786af09763a6c7bc8f35026a12ca006c197029605342ce84772bc611c40f6859f029e054405b86f10f32502c35882bd0eba502c15e84ed09ce46d45d8814905b617e44d7821d0c1e003414a8619092230d43988c368ec32c8c29f8b1e8dfb45e4489847082932d340a4465b8dfa5b22328c6510cb611723aec5cb1b151ac621f8b250e5e2c8a342d00717e1153e399974683fb07dc27781fc8a6718346b144c98b96132222cc6570c9e))) (q (q (ReplayFast.packedGroup 6 0x1feca8e91730332126c08947fb8c721fec07191b3116a067a3fdc1511a420d541b4463988e2591c31c47a393f2066a3c4c113033d1e0655f89ca8eeb26345aa4769aea25a6c65a476197aa140c5e7475d81ba3002390c9f9033d1ac636c86d70db62dfa31ccd2106aa4f941b444cba8ce05d426545c98ada448c2e4905c8b5f024c072456da25644942e7905e82e305c462645478a8e15b2150c2a10c7114d614190228a6314d429883ed0b550e2e2d7914086b30d641c54639a22a414c2e7910e8adb15b431c85b90b7a45122b6d07920fa16d483945478ada151a342c2610c4d0a8615085c50b92443232dcfc903563c421c5c38b0b6e16fc83c464384e2009a31cd1490b9e453a116c48d045a14c2309c5cb0b8641722d7c5c70b96170c83843598b620d622a3c54711b241ea2b6c5ad0b6616bc83845478b8a17248a3438ba29e174483e43598b86172c83d43338c724bda150d0510b82413a12fc5c30b96414212dd1150ba2414a0e0cee303823e7a104c2090a92152c627420998e2151c65841fd80060e2c47b8dae830f2d149288c428307000c20083fb1a1905c6001837b012e2fc20afc15f035a06ac78c415f9fa606c475d40a980060f3c1e18e28814f195c0af91ea80f302dc03c40879c5e174c6ce407f8a4e242a03cc079010e195c10485910b26163c03f86850aae353a03fc08700f2195c104859115b615640fe4079865e0d8c043864f17ca021c36785dd0d9a2c0403f850b200e00342668adb0616061c27784ed0b5210b41ac8d6b000600c403c80a902ee05ec0b88bf1189a378c6da8d711c4a354c6ce8d11014e0f0c09797008153013400180310152060c0c68bf1189a378c6b88e251b023674053896e815335ac026800300620404b8d8c4d1bc635c47128d53014e0f0c054812f054101e632b86cd0c8e06440bf819304be01e20c3c50b010e401c12d8e39189a2fc40c385cb1b41096e04386cf2e7e142c803800d0322062c0bf819304b65d54199430b8af60c2a199c003006237946db8d551c4e3684689825d026a010c1e1970080ff5a34043800d15b60d64043850b200e195c3238d2b00fe13bc2ce83332e0607f2199c6cd2a2e1a149f08191153101fe04386cf0bba1b34580850b001a01fc1998c4d1b6a38e42b69391199501fe0438d2b0416142c803864f0cae196432385e32e0601fc4ad806280ff4f84a8a807e89d701140258454824711fc960407f80fe07e402384eb09e2048c41346058c0a15bc2bc8c828c0b28c42b58a188a9b0e7461c451d935a19b44ba889888a719b459a429588fe4b0caf441f58c525162043c08703ea0a52226c0a315690a5605b850b001a0c641978325052a583c0bf9616852b5a346288c4d052a4d1c2268453164231dc5108c15267a0cfc44a4453a68e5a3462886d90e221534448872b1066159c423896a889b30ac5188b95165e0cfc1604295889a32c20fac51d010e5a34628850b001a0cbc19281f5052a30545908c7714422ae4650833f0af2223a14ac08703ea0c94197851d2d1a314437f800d063215242a692390e521cac32284ef06ca1bc48da8453052a0b2c07f9325260e02e42fb889709c21f244f4894b147115362a486d9066e08f49a5854d0c260b4c3028b628c272a449998ac88c0b1b648e982d31122302461588332b99153650282d31385147605b850b001a32c4043968d18a202dc0068319064a07d4226cb41148630fc6478cd704d60cfc29d81410f4507d62c881f484430b4cb20866d056d021e110808703fb142c006873103f90c2e2b68a3085c328442308a1883fb0c9419780b7063230fc5d28cb115ba31c405688a919ae0c2c6478577092902b605b844c810f0884192832f016e142c0068319174e33bc62089a519662b7c3028c730db60b3c2a693470a92099c09d8ce523a60b4c44c8891066e20140438c910616196c10580ad03f9021e41980b719de152437a83d92d3a57a4adb837b19b245a431480870bf1088611086b10e621ac4192850b001a0b84b76864285c302dc00689a10d62323c2bb80630d620c9419780b70a16003418c80950c863a040fa8559115e578428e84ed027619ec309861705c11ac6192832f016e142c0068319174e33bc62089a519662b7c30286db059e1524983813b05a6224419b88332822336432d95e9041607f464880ad815a018a24ac6970cee099ca0e89f5245a1afc95d4221892a0882185c30b22f10886192832f016e142c0068471283227e4185917904421cc4321c0b7089a190a110c471061645e400683190c0a196c09d95a10441196e66c8c41148a050430244958de20c9419780b70a16003418c849509263a04b7681f51042159c276813b0c0a1cc4309cc3f15ba14745218c8f04ce0bfc34b87df245a1ef4455869122d2184c11c95d5168118165d38cef188232cc56f8267059e15249129306892b0c9419780b70a1600343028495001a142c19786050e62190e05b8ba51962335c31b8bea8c0b02dc66c8ba719de26946598adf0a7e474c44888332bd2018c2378c908a3b30fc1a18a42892b1cc4226cc3f06822d021bfc9a506b31cc44d043278a76335a186c53f19410b8661f8ce3174a58dc56e42bf847e4eac49842098926584a006c363001907d624983e92c2501e6b818564801b00340bf81f5001a01e4a3a85dd057e) (ReplayFast.packedGroup 6 0x1784a42808b029a08ac28583bf0b9625aa115d65500c50536005976d0de207bca42808b0c8e021c001837b08422fc406e871b136e4f842869179029907be043855f2eda07bc286808708321bc400586590c8e0a744b789630bba2da44c3824f293625ec0018031045605e48e19655129620bc353828914ce02a490a81311ac233dc4288d188457021c0f784192eda1bc400586590c8e0a744b789630bba2da44c3824f29361c5c4bd83f50bbe065409d822b0d5e0da4b96894b05020a14674832115ad0a162df8003079e002c32387172eda00c432782850e4e5b3ca19946f107e154c1028626850b2b6c1bf87310dc63544475428180060dec2ee85df173a2e845a8977d15d508ae68a8d571b72372c29682850f4a08aa0f7d4852eda1bc420e8087064e177404a806307fe2612045c6590c8e0a64001837b0bba37fc6f18e3d1b6a525c57e407f8aca002c15b807f0329021e00586590bba191ca329485053207bc04389f912c62da44c385cb0006177471e8db5141e3442043c1ef0cb2191c005808b28ca521414c87170502487c04385cb0f125d846c24281a90a05d404385cb12c507be32c86470016022ca32948505321c5cbb685dd097a05e40c7856512c62da44c385d303de11c48bb850c83df000c2ee8d0d28ee283ca3c408b8016022c39094652eda022c127949b0c8e002c38b800300620dec32b86590bba177c2f0847103de24a44fc949f12f60a744b7896316d2261c15b849f29960efc16180a90536149c6958d5d0b4e20fc007820524be0a041428cfc856f178c2f085651a3e0652045c00b0c8e1c5ca32841d011626dc080c209010d022ea3286470016000c1bd86590bba022c14e896f16d62da42e9898713760ffc15b408baeda519420e864f0c8e002c38b86cf0da2177c2f185e1117e142c36685651a3e45dcaee95fd077a13bc8b4810112ce022c61d48bfa90a25642ef976d28ca1074323800b0cb2177414c939707e615541ff8c89197a337463388bf19952566286976c831b000c1e183cb1c4105fe09a81311a79002ebb6895902fe01e4001837b0a1a26dc0c681ef1252002a0c6c18d17e125660bf80870b96171c6cc46cd800617744ac892f070226120bfc19102fd064e001837b0bba1cc43998c7115ba2e946078ce282ff05fc0c943ff80060deca4994770bd251e20c9d76d0de21b342ef85e11316093c03c850d077e127c6be80a90326157c1b1829ba4de000c1bd86590bba191c4bd829b16d624a40f78d0701ce5adc67a8d431a7e351c6a28d1700d60a0c1ff498baeda1bc436685df0bc201e41df819306c65db4378864700060dec32c85dd0bbe0a6c20e8b6b28ee51e42f48cdd049e259a4b1cbbb000617744b146cd80060dec36786cd0bba20724c3c0030bba34146d589fb1c0925ee0028d89018e33ea4bcc4f5025525be001837b0c8e178ca96496b80060dec2ee85df1b3a363cbba94930e1e337a4b3ce330ba65dd24b1cd851b1e33ec5078da292b7492c46b925c9297010401f8d609253018423c48b7a3d21382442c885266208f2442c23d2d422812328c701235516ae2d486510b55115e45b8456834f24a40d38b4b1f290ac644282b092573c7450f9062835b3e0c0d58ec6834f06b40d38f829253412c7e281a320212496006800e9247275c51f894d1409197632e829c83bb077488986af21b91d0e01a96d082c327340b08026882b532c53c8742871b1054a95437f871a0dfa486c4fb2d06130a2fac48b09f50c1e88b8307121913f627e804b1a1d14d631485f4802346dc00844d19cda14d481e43078b7216d482740658d06019211bc2370cf60c1a267c4cf09a124761148671051d244e5db8bea862f1ba418b490da222173c82a47d388c259fa35ec3df2d7e1f4c41c85cd0d79242e39989098e62330a479c731174923ae61f8b41059e0d020b2c34d02c923663768bde8ceb19d48ee48d7a49a061a156c2ad2075233e11c8374919b32ac97a8c6a919318a4464930c81231a0c048451d8baa1472100c67b04011ebe36d87ae84030e4cab3416582ca080469c4639874e0b921c8c3910c71232626b945891871bb4168887e91770e4c68e43418cfe45c41a047e38dce1a643f192768587193c161845c916b1b6c48691d291633fcc0dd8f9490a301a46a5432780060dec4f1430d861a1524193430d861a32c2170ca0b05c106e64288ff920ba06e47cd488f911e22c2442c5d11109223e525888e9163292c83d85bb20e120fe41f88b0915f170cb9948a9868a25ea206d0e31e260a9c860427b8026005c04b827b0819224e14b867d2781223e2e685b720e922362e68f98910b17347fb487b834a068c75848519fa22bc241fc9b306360c84503448f891e4afc01347a39e363f540d590608ebb54340fc44cb82be2954afc44498826112224dc3590716126c2d1882f0f460d6424d84cb071620bc2d144cb86b2132c24d838b13a61d740cf836901c646ca3c4d67d156d132e1c584cb107e025c078c19f01e21e22265c38b0996067c078883f109733fc138483f89360d644e989ce86830d0490042718d06192c907842904ea09c4449482f88de018a12dc25f04b5004600886d4904f1234262449b89360e2a3fdca9106422d8a2e4c5d50dba263a2e0d66d150515b62e4856d0b82171482d46398c9a559a24dc63907d2)) (q (ReplayFast.packedGroup 6 0x11422b85a4917f082c0a8964c91630114023820b069a053c0fb47c389161f0a454cef3218610c4862488b80960114234846d12922d7c499487d865e4fc243cc965125a25ca434c5a910c6169a304c6eb0c112136249870112a503c6078819a9097304c521423787ca1ee411b48299876218a413c045009613ac4458928846f08dc13f47db87724c320b3c1670ad230aa3e6cc3f174a0c6c56e46398dc2576a2cbc49b02da209a250c5972bf5118e2aa85990c71106634683d908c610ea13ac3ed09421c04aaa91c704ea10623dcc0970abe0e4c5de42ad84d60ab23d2ca5f063e2d4a26ec47f07ba1372366d1c7012e517c48b806486830b4437383408a4b050424182d106761b343848524889f2a8c2278b388307050431a878f0cf105360c1814c8f131e3c31a4715a5be1c523c3c48b12191e067e581a320a91dce285800e888b157c24744258abe044a210d40527110fae22d84b287cf01ac3c3438f8886135a10cc2cd281d07b619481ed04e621a410c921104e610820f6d2110652025c341876b04e655440f683eb0ee6055c013838f084a1084369945f088a0f9a3b9d21106ba461a3b5c2d902a642823a4c5551a411c862af884a8e3719cc35887108dc71bac36a41b183620aa493146d58d2a09148f146d18ba63e6a367c5d5131d1b363768af48d9302dc5da41238db2048a35bc6b715ca0c8418e8a8c8d6f30b4565831b172d19d637a867482470f7c2a181228cc3162c4ce42ad8dd20ab22d5d5370ab216aa32cc26b067e466c3ed92ee8caf18a498684ed0de5194637d96b08c9f028c1a2884c8c8f0d3c10182d48c5b02dc62c873518ad0ab61d385d70df6120c1ef887d29fa508c40582ad0c59190e3b589308c730544a8546278d1a1d2213ad21702aa5b6413a86428bc732cc620851b174d156e18e8b8a829b1e042ad814d141117861dd86148bbf19cc3368c668bbb1b6436b8ca683f7589c0fd4495863612522abc6290cfa4ad22a9c14f064a57b41a6919106d20b642ae8113032914b61978a6c8a37050436c82cf063a1c4401488910c82588a279c6b7106d13a634c938f04ca459a26fc26b26d21b1c38e44bd8dd218e222ec6290de5112606b92fa88430d741b1830e8007000c3284237800608da20ec00309d10046001801084f7000c13d40fb800603ea20cc00308910ffe0018c0287e7000ca0343eb80061f321b9c00306e50cc6001851a864f000cb6443238006467a18ac0032b710b8600193b085a7000c9e242c3800650da15bc00328190a7600193cc8537000c43c4299800646da14ac00309e50a2600191b4850b000c330428180061b52127c0030e065034b68422b84d64bba0fec36b075907be15e82b283530f6447684630ffe202421d419d94f213ea044c6c901110586a2881608327040c10e418d831a3b7c0d981af1d710636798907a83071c7c191417f916206a40d78f8282e30bd446b415f8a760a52045c53b011505360d088a882030b44b5140f58aea4cda054c6ed11d1029e2b887b881331b64198408b8dba301a044c6e92ac901fe1e389e0809b1ba426f400b8d3a20a2002c44b2a89000e03f800306f60224323800b00c21214bb68005009a002c323871500fe011402385dd030205bc4db921f0a1a23142668dff1b0235c469b8d53036e1dcc16f92891b690226026800b0c8e1c5403f800500060dec210808b013205b490f8089093e029c579853f0306249a053c07f0096063400580450006389469b8e2f1a220dac4aa40898016487cbb6807f0096011402380030a1a2314044409980165db403f80150026001432786cf136e0674286973f03aa155ca198b7c8117002c001837b08425db403f80610096004c0228047000a06040b78099136e487c0b8850d011336047128d711a6e38bc26681b701e9021e18f82d28017002c323871700fe00143278d6906fd01fe4f38004809b0d94002400b83160016005976d0de20134002948500fe093c3238717010e038c5cd896b007200d4044813124de595405383f50115029e03f93e5010d02262e58d7080ff193c323800b0e2e021c03f837f06ba1ca203fd76d010e1bc400586470e2e0014026807f15a60fcc285864f00060dec21094851a9e28bc5dd819b1a561694393819315b501fe001837b08420404b2a8d4f189a0222026c0052eda021c25e804d2caa00e2026c00500060dec1f5800b000a5214bb684bd0c8e1c5c0c78bbb0aca19643688179062a021c8e1965515a614341f98a67014e20fc1708df6800b002c323976d0e2e021c378800300620dec32b9485000a01fca2484211736093c3538d7d015200d4937896b009a05fc1ae92150b96057a03fc005010e002c0f78d2c800b001403f808700060dec32b864728920b2203fc005290a002c04b8bba800b021ca42976d0de2002c001803106f6193c32b85df0bc207bc03f94cb077e2b4c6be80a903fa258c0a6800501c6093c239803524de11741ae8555040606840bf9214829b021cbb686f10c9e093c1ae814c83fb036c568407f83de021c00586472eda1c5c2ae807f0a1907be04393e52eda021c1ae86f1049e002ca428bbb01b62e6c327814d8e522b6c2ef873312ce45a2045c04d0006177c2f0849f0a1623dc1df8e291ad607f2043d76d0de2021c001837b03de10841278bf101ba002c323871b0bbe) (q (ReplayFast.packedGroup 6 0x154e30f8c72846b0c6c03583e30c5d07962f2808f0422005c36f85bb0aa5023e00b86df0bca143c04787b7064a14f42b28553045216ec65a8321212a08d40f294032bda04ec2b187ae8b7708a4337808a8aa714f455e82578aa616ec41d408f802e17946298aa704521edc63a83210a860c943db850f0aca425411a81e5280657b409d85630d9501860478257002e01844229373154e0ede8be864880c3023c00b82570da22ffc36683df18960f5c4198c5308fe1b7c2ea86f9178e0b34a1887e918b61bac63783b722fa0ca463a960d003a500c09d814f2bb2159c03043b78bca2a9c1db83210e251b4636683e307c219048c58c5308fe24d449c86650dbe175437c82cf0fd202dc63a8543063a1c441808899028649a4aac822500121b443768bc68da31b443758bc68da31bbc59a8b128d9b314c3668c5b0da22ffc36a8713816e31d236ac83308fe1b7c2ea86f90a8618f4ab79163154e04ec85082cb0fd22f1c3758c6f0652500cb838a152c1a161462546d18cca175437c889f16251b3641986cc8a43160429046cd8a7621b2047c257002e1b7c1ee86cd0a8211b404746cd84ae1a0605b87351969095e659825718e518f6b8b91d284af11fc00b86df07ba150446582570b6a023a2dbc47f0a820e044ab81370955005e5c385b716ea179447285411e5216ec00b45b78b6e2e1c41d8b748c5f11fc13382cf12020c043ef87e124d21d148b584a90a3d059e0b38c208b43588416981988b2f2c1439a80b7160d0ed634f83b48ac715bc5128a15128e28f22b0d5990335154e41d85b7002d06362e8818c853f218c41482152d9a024c14f416982d233642b48cc489d7082c2a940138026165a13ac01304e9137600986cc83db004c0f6449d80261d22222c0130889126e009872082c3004c0b0448f80261c4a242c013117511e6009848e88cb004c41744578026126a138c01304e10246009809088ab004c470440b802635321d4c0131a810dfe009891686b7004c69a4335802634ca184c01329c10b6e0098d20857f004c68f4039802600e213dc013273108de0098d1a8407004c68541bd802633fa031c01319f10186009915c8097004c3174049802646ca013c013004d011e009806280330064022c5d1111900663688fde802b06bc76c401380261c7c02440138026005400c804500c206f423c40458a02004c03080450a1e1f0c1014019802a00640258045220a004c22f853d0a7e0b6c96b8997008e25242be8308808f441496b8997008e314411b89a12dc225a44c4862b001e186446088d702363faa025c019002a012c29e827a8097011400a4019802a0064022c01300c211e423b92d706fe5ca415f4019802a004c0258019008a09ea00cc013066a24a400980610abe11dc350835b0cf60e4c00c848486b71cd44c243358026018416d92d7131211dc11bc6ff0d4208da16dc9290025012e00a8013009609ec16d83091252133488285e50abe4b5c4cb862b1342003c30c91508613119431692d512d10b6e16d84650e6a259216dc4cd0a1e004c030820388f211dc41396e10abe1a84101864700320d5c1af8bb9033509ee49d81bda5ae0dfa025c013008b0fd449440178cde137200ac0131252005c96a837f002601840258015008a11dcb7086a118a2240cb19943300322ee40898bc080331bfc009943304f5005e024801300c20b6c0de850f0aca102c20b84770a1e441437f801500321a8462882850a1a127400b888085b7004c96a8928837b012c02281bd12060afe4bb873512e506f6009806108ed005e37f8015002e254c394830905b5062e0d082be8027004c024c0b706fd004e0258045066a115c00984550091004e22b80130e6a01242d0863c8027115c00980498e6a02dc4a440138096011434086a10b2a166c0078013034201845dc8045008e1cd427583a9009206f41ad835d1566158446b82bd0236231c9ba89688093011c0d08061177201141d488e70092062c38b897689d702dc4454049a20a01240238f871f6605042b144578026012c022891b128a1a0427586a10b2a166c2d0856712e6115c4b288bd11f624bc29e8525232a268219ac3350ac2004c88280a30daa264448d88fb05a22ad421588788dab028c8828049008a11a439a8ef5016e234c4cb43358daa0cd4882804b008a1c544c888bd06a25a3445f905912ca25cc2e985d10af91c5639a80b7220a23044cb88df11fe0d4412288a88dab082c38a88bc8c7b02dc46042c982363f32009c01311620b2439a937111bd0b26009834f066a441402282c91172327c4a080a308d23c52164c013069e1c6419a806100921bac12290c511521ab435990b50daa0b2439580b72ca21ca410182dd0ace1a8423282cb127e238c49e88c50c79004e1a78719066a441400a8013002e00644c888db048a22a464f973a8e330d3c47d83350e52234402286a1116223c445980a3175a3c5219ac3350ac21c6447d8345116222f238cc561066a1c641a280b70e6a23fa38cc8b10e2b02dc38c456191b61cd405b88de866b0cd448d88db067223ea19ac735066a02dc490433591d20cd446f833911fd0cd619b91050e521c5432285610e2e0cd4492888091d302dc4d048d7816e23fa454c04b0092011445448d3848a23fa2b1ca0311de09144694335802e00648cc92e5066a158cabc44578096) (ReplayFast.packedGroup 6 0x108200dcd7b00a635240978d65026e37e40758051009e176c2ec81331a06036402c88590e6e01bc69381d7003501663788e0300b601642eb85d50c4504ce6bd80531a9204dc6fc86f11c0603ac028804f00b601642ed85d90bae1754035873910b6188a029c05300a2013c67885db0bb206140c08dfd1a0601ac0fd8d65026603b46fc87370eae540c3da8dec83f7082cb9a41ef8302340a058c16d1af5006e058801b024905c61a7960482c31a2c3468c92811310ac08d858b074e0222064d317238217d204dc493285a13ec2c982b6810b12943c2406d867e0f7c2c28141267a1b1435c86bf0d8e568a014c15d02c1005e05b806d0052005c0f68c3080db021405b806d01365d24677409b810a026c03681710c7a25c416686af17d901b60b8809b010a01b423f86f90a1e0324190863d23a6185c44c889711221ecc419929b0c82099428c8b430c322cfc57d88d916564ddc29540c982e202dc04d8085045200a42f2806d11ca005c1fa8c4319de2d140648ced29822fba064c0b70baa19c4677868f04ca07e464980c903de2fba064c0b708fe1be40648bee83f31be464a41ef84ca33bc34789ab134e08a433885d50df21ec43dd88370f3a0a342758a470ade0d14997886b03de04f4120823f01161d5a0b8c53b00d902160148a9515be005c906808481931f9446c93732bce331a04dcba70e6a019605b8ba8805301b400b802900ca2e9c96a8a730cca0bd423f85e511ca175437c8da51752150c388889701360ddc43f409b8bca23942a182f50d861dd4043408f8df20f7c3134065805201b4167806515be02dc677854312e1019601482f500da02dc6d28065010b1cd457040658a760b3c2dd82cf133225c45a24029802e45f4341806d08fe175437c808f010a00a45d48cef059e19941978b4504d614ec06487bd12ea324c032813b01361f743f089830e8a51fc663925b053e33b204dd17d168a2ea417a962910ba5d9a032d17d19de082c1978ba9012e179447285d5032a040c032859d198e4e4c40a943117dd019604b820b065e06548e1917d168a1a3c2f281fb03f20cdc04d82b305720192064c06d22fa14ec105832f002e2ea416780970d0611fc2f288e50fbe206c41c95e91926023406481950206470c9c984af095a331c1bd85010b3a57dca94836f03f103268be813b02e2521a014cbe100da150c3368017011e021404b85e511ca1754167831d0e22226444b88911032462c014813b0e6a0cbc1058b43032a25d416081032386324419b93932e6e3312014d5b10051023e8be82f500da023c0368cef0cda150c2f1408f828245f423f873517522d1416793690fc21d146b74085a2fa2792036c6811965018629f863c802f005c6598681002f005c36f808f0a8211fc1c08061010a01b441a832904e645f42a083810cde0f7423f827d0c2e1b7c2ea86f9103620549348805257a20cc988936d080a1914abe822700d6032409d80832142500c3ad82cb0ff21fa41268611042218643758bec842319bc1ee8541070210141e98ced28e21892036c08522fa023c0368c430422206c934880528e23102108c08f002e11fc2a0808522fa01b46218225108e0e0436f85e5095e12ac11a8803100a1f9444c8211262108d62a083810cde0f742da8404844b0e0436f85e5107220dc3a292691032226c98884af04230b7c38d408f810a0edc639408b87c20f8c39b406d810a018400b86df0a1e022c2f38211112201b4629917d18ea577c18e871080db084444888150ffe018404585e9002e089c2f3802f059e021413e86df0bca0f74047810708fe15049b689570b6e12ac20280c905be0f54112874b0eb252ac041806d2a6908968be89aa8423018404585e9002e08942f3802f010a09f42f2883304220f7411a895f0496041c2a2831d011e1ebc968889902860514243828e849708d44af801700c202140458211231617a411285e7005e0b3c13e86df0bca175437c825704961fa424384890a2a144408383dd059e0c740478301113209bc147c8050e761014204875b0192020a125c95f07ba20cc36081070a8a023c28f889902860514402840508120f4c064824b2955095e11a895f002e0184042808b04220f7441985e9044a179c01782cf04fa1b7c2f285d50df2120c08387e90a8a023c26c851f11321d540a18145100a1cec20284090eb60324a55424b8eb61f9c39d8755085e17fc1d74235802e0184045808504221b7c2a08256842345f416786df0baa314c23f918b0bd2179c2f2850f18ea577c18e851b0e22285444b88190956084432083df0602312c28b96f118a631d4aef8c5b0b3a0e6c2b2913684230b3c37c847f0a1e577c18e8711112e20cc30b9163099e316c37c8bc7271a31bc9bb856b1895079639e94b2811f151418e871a8117005c04286df0a1e022c629917d18ea0c7433695df0e22225c3e482e2811719bc047808b020f02dc65a408f802e0b3c36f85e50a8a0c74b29871a810b018400b86df0bca175437c808f042211fc0f28939126a2a9c5ff867104520b3c18d82670aa6180494d96ff051e09842b18235010a041c3ad82e912021eac3e587c7028649a48c587e90bde50741be873b0ea60bb4152824a8c030c6c16785bb84521b7c93f456384ce0c6c16782290ce21b7c3a7875b0ac649fc147424b8c02092a2b1c2350109))))) (q (q (q (ReplayFast.packedGroup 6 0x241e68387094637f40fd8d49000235942eb81791af603b40c28d8d008600c40038df08063535c22d8032800f016c004803d1bf207ec6a485d90baa0f341c283f5070e128c6fe81851b1a010c0008d6502f235ec0768031007e006c2ed81e107a2349c2398d03043e01bc07187390e6e37343b2874b0eae001c15d893080b7002401e8df903f635242ec85d5079a0e141fa8387094637f40c28d8d008600046b281791af603b42eb842d00fe37c40f084431a4e3804269939a807b00f46fa805b091e3632021c0010086359202dc03d1bea00c40008d65007e006c2ea80391b9a1bc40658e030d5e0f3c342403d807a352400485d90baa0f2c571838509520ff46fe8d030312174c6c6403d801200c42ec85d50de2380c1e78385007a363402780011aca00fc00d85d70baa00e46e682610196017c42f80538d5e188201ec5d50bb200243788e03079e0e140c08d03080200f2028c1791af5013e6fa83fd07f6340c0c78dfc804700046b280230087068c0d581af1af6349ca918e008047008c69380d723520432011c0391b9a01242ed85d701ba340c0118dbf054e190c12340238a66110c0864009806200046b287ed0fde1d8c3cb80091b1a008c02b83cb079e0f0c6fa8e031be2010c6e6804f1a92012406b80dd1a4e340c0d589312a320a9c21685331b7d013e0008d65007e176c2ec80e912221cdc0d081ab00ce21cc693404380460f2c02140238012363406680310fe6008c6fc80011aca00fc00d805f009e00d46e6404f807237d40278ad31a4d013e3f8875b0fda1fd40278df11736036c3bf8d02809f17642eb84310755010e01c8df4806b09843788e02804700246c687f30ef200046b280231a9203a42539530806713540df402380621fb40048d8d004635ec0048d8d02f217146fe40238ef600046b2803f0bb6176425980ed0866135439b8e011be2019c037806b1a4e340c22880d10169002601187f10eb61fcc01880011aca00fc00d848f1bea002405d80df01a6036402f8dcd1a4e340c02d825d29c636fc6d4827d28a500262478df500461fb43fa8031000235942ec85d7173637c441683ab1c0210b42188009102e349a011c3cb091e37d2004c0011aca00fc2ed85d903aa077c6bd8d2701da00d2000c023006638040048d4901de00046f893bd1bf216b401ec1851bf9000601180091a925cd40eb8d272a1a13340d080331c0207446bd80011bda17641e1804f017a07ba004c02303a235ec0008ded0062176c2ec80eb0086075c693803d00de1cdc3f681fb1bf2014c24f850d000237b42ec8031004607446bd80eb0086075c693803d0bb601bc39b87ed03f637e400487fd0bae133427881bf1be1010e01181d11af603ac0008ded0036175c09584cd00861fdc0df8df109e237e425393dd03f5010e01181d11af603ac0008ded0062176c2ec87ef03f637e427880531be212a40218dfd0e7201ac0c48d028067008c0008ded0bae076c4bc97350256160c6f88d49099a37e41e381fd29ba04da011c0011bda00c42ed85d91b1a008c0d080511a9200cc70081f103ce349c6bd803d017e01bc07587370f2a2442028c0011bda17642eb85d52a1a13340198e0109de13d46fc8df1079a07f43fb87ef070e127c8e140338b7e3632011cd8d2e6a35240008ded0bae008c6fc83cd0b72129c09b8e010fda1fcc3fa8779277254c46bd80e7241227cc26681fd1be1008e2c1810c80030004095812501f233c424b82808003008c6fc80011bea00cc70081db026500ce0008df5004616d46fc4023804601446bd4023834200046fa80231b9a1764a7a80f72e5a285c0f18e01277a37ac2668d271be20aa408e876d006501460558d8d000237d409a806f00a104d60558d8d000237d409a80519a4e07c40284135800237d40118dcd003616f40d88e0103e637aa055c1a1000237d40118dcd0bb617642eb81d103b2076c0eb8d7b1bd638046938207055200f40378df101564ef43b280e701de1ce40168d48800300046948d8c800333c415b80231b9a032c0008df9034204d4a868a170a1a35246bd849f173d04d60008df909de04362df8e00800334a406a80012e6a011c94580dd0329035601580a59a0600be06e80468003000470183d5004637341308d291b1a086c05240019a5236340118dcd19e203540008dbf026a37c4017821b04ba36a419883f2805f00bc1088da9004a043210dc0430342032c00d85d90bae1d443a0879b0fea0eb4266950d12223522108c02f005636a45318d02826b0dc4a0a93f70269000612c800081ab34a406a8d8c826b5504306821b08820a1206ac3c7014b37c41b893b7014900060d080cb0036000469381f1014b16e470040018082176c2eb82a7048e1e9c3d587410ece0004052403580de1cda011c211006a37d406f80d51b1a349c01181351bf1008e67885d90bae16f4700858329ea13bc0f98d7b025237ac10380231be2550c1df421181c600d20fdc3cd026d04e62e28d8c826f17642ea84a7070d04d66fa80df0267173c6c640cd819a032c6fa813180723732097c5d31be9016e12c805988aa3732029c5d90baa0e2457183f5283237d2028c5bd1c01006e00d8d8d0262359409a8d4901de04e46fc805b0bb2175c2ea950d23864ef4266849f097e37c48d28dec8037006c0e88d65025e05b46a4404f886e) (ReplayFast.packedGroup 6 0xb440a4416f8dd201ac2e1857c82d70cbc26e4149930202d412281490fa90536b49884313d905263578fb0818b155406241398b021bb437a85250e0e04ca09bc097065e066c09ac20d008d04ce168833b0906464c29084832c7d04c60b98b70825f28140518c0882531ecc93485d504ce0c6c8b593732536247435483f92cdd047e18d80012cdd0476598856b1635043e189815d0caa09e469d8128821b0994371403f807e00b4956410b89160c8a07cd735259103de23e92dd074e140c8f740ef99b2005c67240ed968a028c64940e99df61acc78740e7829e066a071c9091989037e10b831281b75d0cba58c7481b30364641856918f903662b8856b196d0356153893724c202ba001c15502b65b5c00140d39c8e396c0d58e6e81a33f1c3598fb6819b0e4c33d921327c210a2065c8710d69031e1d38509193503161f484848097148c02540c382923e4a05fcac5102e3bca05ec57b232d02d6168826b0d2a09149439253281e215c0db969081670f6437d826b26b61a6c43240b192b6061a04dc701013502ae37d88c281531a745f940a58676060a042c68d0351001606b800480bb025c02e407f83420532038c025076901be33385de80d715ac35e405f8df202a202ec55f04e1015e0ca8bf7033d01460288056806300c4029405b91e62e9a02cc41b04790146382805106420c7453a405795062ed418d8b5280a727dc5da833f15f101463d28b46807b00f44f2404f9b4a1cc439987cc80870d1419d8596807b1cc43998035816e290a019c733087d00c639a8884805f0494095849701f20c8a015c1bd052d008e04b849a80370a54a68400985a605aa003c67b07260f942af8429005e4862000c02b001235240118df900be00c40218d8d000e37f425280011a0605bc02d8d7a8003008c6fc80091a92001c6fe84a5005600c40218d8d01c200d402f80011aca03a401e803f0036176c2ec85d7010a07943b7806700d21fd46938873009e02ca003c02b000e37b401880431b1a10440708473085a008c6fc805f000235940048d4901d200f401f85db0bb2175c0c48d03006637c41d887f70e7201ac0b98d7a806700ac22180331c0100d60d08031800235940048d4901d2008c6fc805f00e21df40038ded0056175c018842d00fe37c42218e010066519c68140318bb2176c0008d6500123524074803d007e1ce43b880231bf2001c6f6802b29da340c04280691bfa349c20893ca804700240158051006a00c46938023000e37b414393ca80a300d40188d2700a237c40118d03000e37b401580011aca006ca7f81d325b610446bd81df1bfa0f9c7004035805600c469380511be2008c68180011aca00246a480e9007a00fc2ed85d90bae10b42258e0109b60ec43fb87fd0e721e0c035886f1af60684087403180a237c40118d03000235940048d4901d200f4015803f0bb617642eb80bd00d21cfc39c87ad0fee00d4216803107620eac021811b00ba363412480e1187636fa01ac5d90bb600046b280091a9203a401e803f0046340c03487390efa1cdc0288df10056006c029805710de0e7c22c80350261015e01580011aca00f40048d4901d2008c681803f0bb2176c034873b0eb6010c6c68a7d29fd014e0008d6500123524074803d007e008c6818069017a00ac018804300a501460118d03000235940048d4901d200f401580071bda00fc2ed85d906e253ec7008033077613340288d2700d2070c922405180ae001c6f683710046340c01594fb1c0200cc1dd84cd298e37f40008d6501ae11cc1fa8051034206ec2248d7a80af008c681802b000e37b41b894fb1c0200cc062805390623632028c0091a9200046b2886f0efa16cc3ac8d8d2a4a074c6bd4033800235940048d4901d200f4015803f085a111c69380bd00d2070c01840238056001ca338dec801300ac052802300ae00ac0008d65009203846c680430dfa00ac0038ded0012012406b8d2700d212fc01e80011aca00fc2ed85d90e6e039c089402380a2002401e80071bda00ac0008d65007e006c2ec85d700b21fd40378dcd018e1d3442080531c0601240708d8d004637c401983ac80a701442eb85d500a501be01c802a80b3014401e80011aca00fc00d8741018a031c02c8d8c80a3001c6f68009097e00ac01c8dcd04c209747018da90be622b2004c02b000e37b40008d651bf2017c0378d03015637f49f68df1078e00240c287fd1b1a1e0c259805080df01bc02f802b000e37b40008d65071a06040ba8df11b1a35ec1e383eb001102ae2e280ab1b1901be0038ded098237f409c806f1a0602ae058805f007a00ac0008d65007e176c2ec80ed00d61ce43be8071034206ec0db8e012a1e349a037c0071bda13046fe85c50302363202fc4cd0056001c6f680011aca134c26a8e01071e37c201ec0d5005500ce266881e805700ac0978d8c805737d401e8d7b0612340c015806b0066349c0698046806700046b280ed036e00ca02dc0011aca00fc00d85db01da00b42ec81e500de349c085876f0fea019c2eb832b29920684700961f07b6013e21683b11be100f60b98df50b8e37f2019c0c3000e37b40008d65007e006c2ed85d90e7200c43be842d0862047c6f884cd09ad00c62ed85d925fd00262ec85d709aa0eb2003c5d90baa002401e8df9079a07ec1c28d49009e00f46fc85d50bb2)) (q (ReplayFast.packedGroup 6 0x2dc5f742c1816e281a15fc0b714810aee05b8c8c856b02dc58d42b3816e2d12156c0b719810aa605b8cc6854b02dc62142a1816e33b214fc0b719850a6605b8bea851f02dc6714287816e323a142c0b7168109ce05b8c9284e302dc677426f816e2b8212fc0b7187d096e05b8c8484b302dc66d4257816e335a125c0b719d1092605b899e848f02dc5a9423f816e27aa11ac0b71719089e05b8b96844b02dc6244221816e31c210fc0b71621086e05b8c60842f02dc5e24213816e2ff2108c0b718d9082605b8a5a840f02dc56541fd816e2b0a0fdc0b7138907c605b8a9283df02dc56e41eb816e33320f3c0b71475078e05b8cb083c302dc65641df816e2e120edc0b71575076605b8c1683af02dc63c41d585b2009a0e9c7010532155408941d18e0212645a641bb84c2307a0dbc2a10a4e0c1a0d8c0b7083d06be1ef91d3113222449658674835302dc54187351501063611486df0f9d06263df8bfe830f0a64a838280830b163c9ca408797ba44b4830406f88fa1b740554037831a1cb200dc7350e62002c5f6833905a20bd4382805b063a21dc3ef880f00360684999835519b200dc648857901464d6c63985ab0ab204ec47c83a50b963c6201bc7350e62002c5f683390e0a016c18e82d100364ccc66c88770fc21e441f680370a7215242d885cb22f232cc071917b2a3900de39a873100162fb419c870500b60c74168801b2666336436d8b35112a19cc0c48c731966263cb768cc480371cd4398800b17da0ce4382805b063a1b6c1688a45129a33ac00d8c910d3e00dc66c853f166a021ca798f0d15bd00de398873500162fb40c384a126fe2cd200dc70500161cc439a8a4517da0ce402d831d0db6253467582d1085a006c66c8187166a021c3398adf02d631ca00dc7350e62002c5f6833910ee1f843a2831d0a7e15ac966851d166a32cc6728673060a31ca005c00b0e6a00dc2fe923900360d445109575047a27a42a48453147100de0058735006e1a540378dd12d1a5b8406c81a90db60b3c18e818506722f4c5ec82ad179106a65a88b8b172a029c5bc41858dea1b6c167831d10ee1f744a68bd32b562f62037c2f5047a27a418e892280371cd401b923906a208f4168800b13d20d7419b801b0de618a41af835714721b5c0e9403780161cd45f38a3f17420ce46e8968d2dc221dc6688037197d006e00587350de2142c023801b17ce28fc5d08cbf06723744b70887719a200de64587e10a7e1d14b5f401b8dfe1bd491c95a7066e0d741a8835704724c1410a823d13d228a414081a905a21b6c376847b00024ae2005c6ff05ea068415b800b0de201bc2fe92392276569caf9835f036e4c14126850d05360a040128aa90962006ca7d803680df002c3788735034208f4168833f0dfe1bd40c2806f0a16011c0d7831d063e2e8453782c70e124d540d4847b06e620720d7d16d05a20cfc1359229129a1f749408cbe83530c6418e831f2e3229ba037c1850e6a068411e82d1067e1bd42ee81a91c7e4d5415c847b035e01ba0d4c735034208f419f826b03610616129800b0de21bfc0d082b70e6a08f419f826b030a06a40d8c1bb036106a616886ff05ea1bd44a68709063a0c7c9aa8b8314de11ec23e847f27fe2d345c58b95057e585a0c2c2d1067e09ac28592e1008e45b40c28245129a1a54177831d0fa22e2c106916f0236124415a8302830b06a45d0400b8e6a068411e833f0de6185c05a81d1001659c4111818504fe18a40d4cc6b0ce6152c16041858de618ac00586db0e6a068411e82d1067e48e41ae835f06ae074a005c1d1067e1cd40d0823d0de6185c05a81b10dfe0adc0058ba10e520d7c0c28c510b2206a45ca41858ace1cd40d0823d067e09ac17a818517162e5408d829b00322b04a9e931283a30cfc39a81a1047a1bcc30b80b503620b4413581bb247218a41ae835f06ae17740e881d317162e0c3678b9c83a709ac18e967104be4a8c12d822304424f8c14b41d18e6a068411e870518a216440d48b95061a114c66541bb8ace32ac5d08549063a4adcae88cd10b2232fa0d7c7350bba06ba0c2c735030a04e42ad41b78e6a31440d4859109da139c0548cd0836344ec39a81a123f2322c05185790e4e0cfc00581a910ee33443ef880f26b631ac46695370ab2152447c8f32835f1cd40d0823d04d6159c0d7853f104a06a46289344835f1cd40d0823d035e0c745ca8b83173a16442ea898f171506be2b38735034208f413592290fba48b491a889d036206bc4d68ccb194e164407a8cbc835f1cd438285390a92172c18682092c0631dcb77865880df1cd40d0823d0e0a1c9c8fc8653035206bc03785390a5e0c32037c26b245248b444e82d1067e59044d6806f2c5a332a0d8cb83173a15244d641af8ca60c7418f8b9514de14b429b817d0a5d06a619f873504d615bc0c2870d063a01b45bc4189a9e619cc0628c72830f15242a587350e62374463996dd1965061629f92b683073b6c44441818bae1a4c0fc408b8d32099411486710baa1bdc16686e7068e1c8c31b88a7114a22ac934871d10c2495c5ef8d6726e645ac1b6967909120f3c1c187ed0116090410940f98a1603e43c341338d3a1782065c6f90265023e346808f019505e6904955b032d01d603a81e903d505d642e878f288105261a28689029105ce234816e8293) (q (ReplayFast.packedGroup 6 0x52e09a832528a21bfc9c082d302ae009c3948655061e1b4c395859f0d4223e4b0286530c8a48e438f836928be06f4118855d0662140428584ed0de203c41bc85f706f6052c06383830d621cd4518815f1441052e227814b04c61ab44954373877a13ea0a5c44f04c61ab40a543318de613ec31591c12acd00c6021803086170d241a28a5c860f0ed4137822900c900ce0198c4086031ccc398825e85cb0cbc0f742dd8e6607ba16ac46d08d20892160c4410385079e1f38bed0e62079a15fc30b08a90a8e2cb8b271642275cb158b2e852b0a6c0e88555242e0e5c3bb424399661cc40f1423fa2d21a4413841fd83fa2a2c18e8a68846b0dc40fe831b0469016601e8059023602dc0fdc4090e6a0aa20f3c3e7053106c615082e3056638fc15241879d623ebc1538fb6818f031c1804163818e00f2009c555098a14c40bb8012829b130c14084c70322063c4498010818f1bfc0638431029a0e3411f8163057e1a74a1983731e1a0b040f386fb030e1f7446c847b090602a45a683312c060eea0c3c0c702c60afc34e843128660b041b9923905720ddc37f885d24ee04ec18c835f0303011c049829703360fbc19384b9030d058e01a80c7047e1abc1bb8373059a058c19b922a82c700d406386af06ee05342fe8373250e215c3eb81b1071a1ba4b1997252ca20b020a6c14d057e31441c18035018e1abc1bb8373250e213c8fb816305aa090c160830724a657a409d96170661058e42a9231109e053415f85d718a20e0c01a80c70d661aac1bb868f0ace164419886f907be0a8c8b2414d98a20e0c01a80c70d6610c435583770d1e1bfc34e913b286657f42b38f0d05820f1c19881e704d60f7c2ea916503f2202c18384390ee6122c15b92ae818f053414a81e7018e195c89d40c7806a05346288383052a079c0b18773060e0ddc06381fb04ca19ac15f81810662164442696052c2e479419b835d03d20dcc0d88dbd23fe42ec21a8ef0852b00d40a68c51070611a41bb80c703f619ac34785d5052a0afc30c86b510ea47849438372852b05346288383006a0ddc06381fb0cd61a3c34e94332bfa0dcc160833107be1004328414d806a003c1c680c703f608fc14a838302c6079c0a682bf0d3a48e4a19833714ae0b020b1c035018e07ec33583770d1e1bcc3148617057e0dcc94391e108d2058a14ac23f018e07ec1bb86a10e5250cc1b983370582100452b895d03ce117415f40c7806a0ddc06386f3001e24941b98c51008e06f41c18469052a0afc0d882531c7e42dc160834f28950a5637f95a72be644ec9828294818f1bc430b803506ee1a3c1b9802f09520d3ca1982d505ba48e435085670da60afc1c192870dd611a48f088750d6a18c406382e5255e0e32254c035005e0dcc30b8377058209ac71f82bf0c5244ec02381e70baa1994254838d0b36250c1c1833108d2023a254c03506e60ddc1608e3f057e48e41af81bd22761a7419c826b047e0b3434784cd0dda557c11c86150952114422185ae895316940e885e0875b4a2cb0b420f875a54ec3fb820f0e710e0e1c18735143106b64dc887b035908b62aa822c87ff306c078419f833e0ffc0ca44a780b6129639a873300c9038645785d101c2417a251c367116d01be2ea806e88f314d426b930c885b180c35a41b991aa4632093c42d1e2e049c47c881703710d8636286c10dee13a2073c7e10f221d143ee9235129e51fc2e280e6839311fc2b7836083331e24441411387ba241a073c11b0aea072200fc34d0052007ca28815d029e039c0cc83130226564c5a784bf08f1126e8128fa903563baa24bd04b03423c2cb8881a525164042244d28b2d8a0492242c29f047a00d414282870112092a239c287014e095a16ec34f05b910a603184288113091434a808884272fec39a821288b70c941a69707290109de13b83130622195413c82d91a751166185860518a2115601e856f19b1114e7f08af71fb50186615825f15222d8c0308c32889728144eb800b00691126597800b04ad111e6398731044111063988735003631020e1c3eb050a1cc45a140158386005221fc2cd2c9110de12f82d1053105fe0bf8781202510ce34a86eb2ac1038e37a937a816f02dc071411d816e0472076c0b701d9013e05b804e82c302dc0b04033816e00ca02dc0b700b5015e05b805680b302dc02c4053816e014a018c0b70061014605b8050807b02dc01e4431816e212a217c0b70f9910ae05b86b6883f02dcae5441b816e1f4a208c0b71225102605b890a880302dc41f430d816e0c321fec0b72ae502c605b80b087f702dc2e043f9816e1da21f9c0b70ec10fae05b854e87cf02dc20d4293816e0a4a0a3c0b7028d036e05b80da87cb02dc5fb43e3816e36921edc0b72d290f5605b968487a702dcb5a43cf816e59aa1e6c0b728150f2e05b8ca2878f02dc94e43c3816e49621dfc0b713550ede05b899a876b02dc67343b1816e269a1d7c0b717d10eae05b8bda874b02dc5ea439b816e2cc21c7c0b716790e3605b8a2a871302dc5944387816e302a1c2c0b718fd0e0e05b8a1a86fb02dc5bd4377816e27621b9c0b713ed0dc605b8c2286df02dc5b2436d816e247a198c0b714650cae05b8c2c865302dc65c4323816e334a184c0b717490c1e05b8a22860702dc5914301816e291a176c0b715f10ba605b8bca85c7) (ReplayFast.packedGroup 6 0x306079827101aa030401a804d0af2031a079c0d5018215ec01a40d581e604ec06a8271018208f408c825f06820a1208cc15b01e70354138804d01e6163c1438697018200d411e9197114e203c142935b0b560882079c0d504e2030401a804d092603cc1438697047a465c453880f023214dc1f48221024f4d6c142411981aa09c407982870d2e030401a823d232e229c407804d092658b40aa822128520e744bf831481e70a140269177027603cc0ad825e81e703541388341053103560268c51018201342c88285006a124c14380a32c5a0564238841b2d5d031e6288286818301340a8961702a201342c980c109264e7c1438e8104421184238901d2a9609c4184816504be082c83a83d705321b9c0568495224e20440f782e506ba4f4487e821501aa434a060c04d2c32013424982710aee4e7c143404d85320134063803501825c2c13840c1809a031c01a829f0dda030412b857f050a1a641a387230666229411084830dee0d348c283252bda0c2401482cb12a256d414740c1809a031c01a806f893a13aa026c29f028a09c412f833d009a088419982570ae6031c01a816f114e2294407885300de0a1c079869708360f6496e843903c64a5c093406fa46a15cc37683b704925b7c0f19207231a01bc08c839d051e4c34142824b048a402494383a1110e0304342416f84e215cc12f86ed02e503ce0a28271053e15cc026822104be0cf40638035050e162434b841b07b2229c451880f23ee4b7421c92f704960e7412b930d02a21554a8e829b06ea516c0798294809b0514138825f018e00d414f8573009a078c281816f04ae05d4250828682eb11f419e86ed0b12229491a806f062e0a3c98e824a82df097c138833d0c6e0c22026c2710ae6097c19e96dd04ae05d4125823f009a05bc1438007051d05d6182828f0ae6097c376816f02e719fc142416f9146097c37d86ed2dba095c24189a306110516063803502170d4401840c78342042c13880c7069e05120a5cf9d0b863e6a0a2d2390e521a84242410b853e0c240a581e30692163438f81a10dda0a149c78145114a228c241923522de095c24e810b04be04ec115414b88fa0a140a2c2cd0b1a1bdc08d86ed271e229492b923511b226042728127851e0e74986824a82170a7c01a80f5045a078a063c29f006a097c11e833b086e031cb0182570282039c9008284818f121489d85a5047a097c01a8285018e580c14380a30216585c2c883ad092623e489d84ff049615e46b18ef88217078c11e8035053e1214aba85c9051d031e12f828504d600d421b97290aaa031c143960f02761a6c051829f090a547c4678490818f09acb948555050e583c0518661053d02fe0058a0480670c0401940998cb64142035d0231dd206ac7d3404185b6056c131835a806301e439486a10d0e1cac91c809900821cd40058b2716762c6437483a700d611242cc803080d714fc03540318e521a8403c92390782010439a809900162c645938b3b074e0bd437f89d701f600c4164823c8143157c066404180f21ca43508687247202fc06380a100820eac1d282e908220ebc1d3816e81430e241e9839b071e05cc15a404181320ce403c80bf2c6648e439486a1018e0f0c007825304161a1c3958567158a184c5678041048a090411d845f065a0c8c15d8293055a05d4b5f86ed0286051441c883700d6203c92b839f074610ec1788737014204643a040c785320a140a5824a817f1c7c3958599018e026417a80790e521a84329856724721214018800f04a60f0c08580bf07120f4c15a811b08d204ac7e695331f9d02fe05f826b0292046c15d80a3024e073c281813b2a3e0782085c6fb074a0ba41d782ed048e049c13583f30ba225b42468659042e04ec2a89172813301e439486a10d0e1cac2b392390e3e02640858599018e086411e83a505d210441d782ed001e028c1d3843d101a47840c14219843259442cb4219a47201e439486a10e561664242800f04a61c7c0638345043202fe1568385048a028c05f4219868a046c144837d05763b6c10c428981125944501414b88e60a7a085c0792c66026439486a10d0e48e4b8583711406097c1c3832b074e05ca04cc0990e6a01e439486a12472042c053c597140630ac6048c21014e2eca085c0792e1658ca04cc72b0b32594439a80790e521a8491c8597140630246108a05011208f203cc2892472052c03c8a030bae0cc4b02872b0b3e1ca435085670e6a30ac604823d26961bac04c8c150a16042c2458ac106e50a2691c814b00f2280c2cb96050e56167c39486a10d0e1c7c063825f070e0cac23480a306ee4ce4364880d1026091437591e10e8e0abc357860680f31cac2cf871f00f20a24063800b13ad0a26b0280790892052c395859f0e521a8491c823d110a4d2c05a82850496113414340b580364d3499940798662581439486a1247201e4144873507360ddc191825b08d2028c1d580b50d5e228477e945f1e290a26395859f0e3e0c3a03cc72b0b3e1c7c187837700f204d4198814b2c0a1cac2cf87290d421bfc1b484a301fa0a24a2f8ace80f31cd4198872b0ace1ca4350859f07860ddc0a0831900f20bf43f0874506ca2b3c309847125b64cbcb8e84cb0abe075a1bbc14b0e56167c01843318e56167c017430f8e6a031a0a5c72b0296167c39486550911)))) (q (q (ReplayFast.packedGroup 6 0x2c2cb8b2715d61bb408d86db063a0bc47ca87d10b964d8a005c05f0182002c01a40c18122017c03c80632c06000c01f8c21182a302414d808903a24c140998a02817f1a7430a839d09c50246019808b8896017a019c0630216024404596dd006600d49a3807900922e9c639854b166a2d0a048c20b0216018c01f832f048605442aa80f280c700d43988cd900420242001c063000601240108cd880c7000c0318091889230aa031c00300923362001c0032cce02440454003812200fc121849d017e163c249850b0de6000c2aa84c526465cd40ce40038a16124c2a884c52e6a13ec37980bf0b1e03243059323242e0a6c01a817702da000c0b5841300c606da05fc0bf22ee4a2cb6840bf8a165b44b9a92f5082a1bca048c0910aaa583a048c03502e200fc60a800b164101e65ec80790479022e01f824280f300fc01a8bcd08c64aca01fc03f021600d4398803f006a152436c86f5174e022c620834d2e0e0c940a78adf17da474c19088971122000403c8cc504ee0cd48b48cd908fe038a045c2f500bf0b0401a403f809200fc01a805f00362d0a02fc03f007a08f401f80350a921b6424f808b057e012466c8ba701de0b340488cc50a0603d402f88230c765a92048c03f174e0b340e1847f006a152436c86f5068a4d548b487db261a1534648408b808200cc01fc035093e1bd40458031069e08f401f9603016a02442cb8c21181211f407a86ed0112208c50195751866268c5b140b580620d3cb01835d075a583c24985912c2e44ec27f88f9077a04c42ac817d08e203940234091806a00c419b80910143002c593409185a220ac07a403f806208f41a7808b006a1b6424f803f0546002c01a85490db230840b38c2b0a0603d441191f710da18ec9a5805e807f00c411e834f066e022c01a85490db2133462886050122165c48c891518563024097847f2b9a1a6c61c92cf107220dc41e839d078a11ac3de88530f26174c2e681cb039a048c0af80eb027e045c1b5803f041e280a01fc245250e038c1578261007d0246018833705a200d405a8448811700d4043c9d700620d3c05f407988fa50c2020c325008101361f48f27065e512c02340498e6200d200ec831084d001e00e80070abe00ee13f822f0122504a003d2e1000e09fc118801d0c2e0e4c182803b0ca60fa42af8047012a108c418972b032e04ec024814f2dca45a40e181e724a600ca024c325155100ee00380a0803b001c01d80c501b20074088827f045e0132010c34f0061007600e827f25c208c4010803b07261bc42128049019a02543298423091e50cc1928456803b00d400e80638ff60c7418f8a6e803b09fc9708231003a514c06283050076185c1c983f50abe033402383d70ca60254211845f091e00e406b80630b465b942d2406380c605dc3ae8179019e28a41c184bd147d018e2b08f131d2610340c5404d80c6157c3dc80cc806b013403c8035018e00ee28588f4806b030412b808b04be00ec01a814101aa078c1868087265d031e01d80350182095c045825f044218d4043c0c104ae20f4916808b04be00ec01a8141053221741424079851e00ec01a808b04be030412b804d076e092403c8271050a119c063407980f2022c01d871f06a900ee03c83370116097c06a80c104ae01341a88271050a0a6434c96f5114e00ec28580e1051e1e2c110855f262e0384045807906a200ec026850b04e2097c14c80d5050a0d0409d835d0416021c18c819b28ce10bc43e854703e61e1a070c08b00f20d4401d804d0a1609c414c80d5066e0a1434c96f5114e097c1a0813b0182095c090874504d60d741058087063223d411096650d8a1c74331867703de004407084c101e7011c049819a81c3082c1f780ad8126011a008c50b0916532c98b8011031e197201dc07906a209c414c80d5066e0a1434c96f5114a495c45388531146022c12f80c104ae0d040a181210e8a1b9c21b81a1009a13340f1830d08fe581c28c82870c760f84ab486dd051e1f6c1258245250e182444382f3079200ec210408780f20cdc045825f01aa0d4413882850fc60a6203cc08b04be030412b804d00f209c4043803502820d0c264812103c61d1428586350442011c2af820d06b215b423785a8810f0134184807904e2022c060825704160a64056863703c6142c0438acf0c26167423884770abe0384895408b823200d4026832501160d3c14c94db28a20a1c079831304ee0a1412a80770c9e092a079c08b009a0d3ca6d8287023200d406a80c104ae04ec07982210f1a20e4407812681e7022c14c804d069e0c2416694db050e030412b86f901e6078c23f95e90dc220dc9b583da81e70134045834f064a51440ab81530179022e0458298817b142c222408b864a046401a8271050a030412b80f302421d1438180d5009a0c2431b81e3017a04ec3c6822103da022c16b82c2817b030412b8119006a03cc184863703c60b341428699017a229492b812124621d140269403011607b4110935b050e5834125824513e1022e18480d50182095c0f7808b051e080411083dd2cca19dc1b0411981aa030412b804d029e0a64192834d2e0e0a141a9945100520c4c18481ef04e219340458347051e18dcb8481e281e70d2414c40d58182095c06a803507aa15ac13896e1050d03560608257009a16142c380c704e1) (ReplayFast.packedGroup 6 0x84c10b82d10676035c31686ed0236028410d821f04d61a3cb018225014602242488211047202fa050c0c7000e1c4c010821306760284135821e81af031c00387130042084c10b82d10342031c00387130042084c628821f044a0b5423880a30af2030c10d96170b2256ca06ac10b00c10326b4680608053053c1929707069a500c01483910625031e3998002816f4ddc286408b811639b2053c7250061007e00f873504dd01161f3811b03f500f601e96a9008a01661af8030808b00f42ac8003001e117c1c5403dac06000c23684690e6a0892013c35f0029007e39782dc802b04d44d4836328a200f4001801f034200fc010803502b6054c01380150b4e080c0de82312516126c06480450a16569405b82df0949005601e801f03424a2c00a403d803e0684a88401f803e00f41068b9a807b0c9400f8035041a0c4c32f83110da600f413d8378803f0c9418882d90342007c0ca94b1024a138200fc1a1064a0c4c32a9735003e0da201fc32500060cdca2880d5230e08c402c8735066e514401080d5230e00fc18986550c9a17dc12686110e660b8c1508065076a0c1c36f94c080b3008406b80d5066e461c18882d900b201841b49451062609e418882d9004e1934569855d03ee065408791c32e1218aa02cc3370342031c02c80a7064204940d340d581aa053c03040d581aa000a06bc0030416018406ac02107d60d141f340c7818e0b8c1a282b2819f5b8403040cd8c2e53da064c0612a224a2c04840c786960d24176409d83ae140c1c24071878600c41ae86a10e4e1654628800f066e008437f822706520eac0a4832300e211740f5839714ae0274103847b029a0f2a04ec32907561bb437d89a30fa20272061d3392d5a4da2050c14101ce040203cc32f0d3a5a64325944f01262e6a00ac0a100f2005205bc9ff16b1005600a8eb303663e5a050c0a10f4502a629c83a901b5029e0d084b716aa0d1457740a191ba0702011c1350abe025c3cc811100450176246882102aa017201dc55f012e1a0c01d827f072604441178428813b0ca49a483aa81235c4460294351f29021e5368087052d022e72c81ab1c89021e372823280f300540da81c71d59018e13782bd05650186001873502c501768e3832f00ba09d4a2f405f864e065a02dc097033d016618581a8808b13f427d83b30b5100fe001802107d500f616b81d4806b055c9b3401f8e060c4c270864d05c1006e23485790875001e39a8003800e008400f81a1000600d411e803d0272165c01e801f0342000c003801b047a046c01a8139007e1bfc01880fb0a7e0d7c0228253140609147da8f910ba2017a022c003003e0684003801b00b201c401f91f90d4200d401e823d027214fc37f80fb02360114a6894b12a1e02a4989801909620a7425a8a6b08a6084a022c0030a1e007c0d080070036016403891f9006a00f411e853f00620d7437f803f01f6046c02d80451f7e101c1538aa9049a3ed2022c01f000e00fc001850f0342006c01e823d02361bfc07d8035027214fc02c91f900e2016c04e85fd00620d7448c891500be140428385d10a0a01143798f93018606ec9f183570c52085414b806080bf16044a788230abe47dc969821280b73aec75685d10ba63ae475b84b129f602a202cc035007a007c00181a10a1e001c00d823d0272169489d80a6807b006c6108007014200d200dc03f000e1bfc00f81a10006143c01a8c5108b2016400d8c090b2e00c4161835d06be0d5c5b180fd035e0604548401b806a00f418e801b15d50166001853f006900f600f81a10006143c0038459006a00f4024c337006100fe0038035003e000c01f808718a2018c03c85850092022c036870d0e164582024c021000d00fe003801f0342000c2878035099a08f409c8647011500f60a0805e800f00d4001803d0a7e001a01ec035058200d4384803f0486007c0d08003007a016c19080490ed607b411e8447059a031c048824f025a02dc02c8d73144d031e01a805b064201243b5870f007a00fc121801f0342000c28780c70b4e04b402c8fec818f1c0c245850b049e0adc27d80470b52110c0de820d08a216ba062c57101ed00560e28014818314f4089404b8a52012a048c263003d022e01f8c148093012456f4087807e326203cc03f1641018e01f8c7680bf1f6417f8633233900b601681e480831e8440e40078092001c01f8cb3003e0684001803500be122c285823d094e011c36d82cd043a0104106871102060dec44c889127b22014419918b18e64f24155845f03120c94951405f803e0684001850f057e0124003803f196600d466285a700be1c449b78891088e20cc8c5855f055644641928c40800f012401a86730cda001a02fc049006a1b6c5d3403d803e15bc0014033873a04542fa401f8066007c01e4023865e008a020d317251a14e40c9401f807e082cb468243121e01041a6814f064a116cb838369062609dc06f855d003e19343158195098217ea020d68d00bd00f601a8087007900ce019808b00f200ce0858035000614fc2878169016e1cc4241805f2e0e57b456f81e705962e9c37688b4800f00fc6598c73000e3392001c06300660104001403380c6000c019803f093a288203cc021007900ce001806f00c5002e0ad822c8007017c019800300f200d40188337012204ac1af83572696)) (q (ReplayFast.packedGroup 6 0x402c812b0056006423292db006e16942ac85d1029500ae010801d001e1c7c018810b06ba0144030811b0aea3fa47de87350d66000402c8fdf1f3611942e585a50ab23f9a00ec01d0469007e215853f0a760f340ec831b03bd00760fe8321063e2d7200dc01d0036003c03086f112fa04ac00780451fde1abc3568fc100723f8a00ec01b001e169a00dc50d00171bc4007822d02aa1c04095848d001604d4030828106aa01fca83801b06c606f4569804f0121006e09a800f06d20cbc0bd801b0d4e0114175401b8936103c0698283003d0046341805a801b5b7404b83e90ab21c040a884a1003a017a000c02d000e006c0198011026a1ecc1528669001a142c1fc81070de20104021826f07c6099c000802b0d4a1abc38e828b04b2088c0e883950bf100ae285911b1c0e306c12884930f41004609a8033100a006c003846d054a19a4016803d04b2036c1ee96b9080a02041bd804907fe019493482a50cd2243c30b804b04de00441da86df0bda088c01540118cfa06f4008404b8252047c1da86890c520a82024c0db04b2001c171832f04de0294030805718360644a65403d803600cc01e8493273e45dc9458184807b001c1398471111e164c01e80608067006c15287d51072012418c802d00960f8c02080530916243c019870100da155404d814d22f229e2019c48b06320b8c03282cf000e096406d863500c200cc3a184f7111e024c1638471052e023427c822f046d00ce31a80610df6159c2ce92f1250609cc36086c505f20bdc1788033220d015e8a083590b3a11c2029c01b00920c64016804b07c6010441c8007020e014c12c8c1b108e159c1ac4053803600b40258065020e1b841fc804906320f8c02082a5059e1f2c036805300ae45e4238914080db006c0248319005a012c1f1804105720d7405881b1159e25842384057800e11b437d8669010205f48bb827302c211c41ec9159111e0ac43ff88070ace164c17c880900c21e7c94881a51b2d014e14b864b04460a441738103032a015c94593948083142c02386f101260b1c078829707fe1c0424982510081012e003801b005a0a9441c820b00c218d412c963104e611c4236866906be028415940498fbe006c15282e324ee0aca021c80524d20ed491196b30c2e0ff49bb8272807b203c9ad82b2805b006c15282e305a20aa4376802d0676046c01e81070f8203d201ec01b055200b4171811b054a0cec37682d1000e0bc417181a10fa247dc8b7863504b208b409d885d056500b6021803d00c2006c154802d05c61bb415282d10df6001c02483f9020e140c23e8867076a012c9cf82b300c6126402982a107c62572029d30d0c520b14abb404b85c61bb413981610ae225b4150930d073a06e4a1440498036010c137803d00c20aa40168151000e11b415286fb0aaa59eca66951f07c6159c139816108e2194c1f8896d05420dd498d9453076a0e5c18385d5213e0fdc8544043807a018400d82a9005a054415286fb000e010c2aa967b299a547c2b38273009225b4150404380360184154802d02a20b8c37682a505a21bec00383f9020e010c281847d2c2a4e7c1f6808d10ce1b4c02583b51326155c129403d803600f4152404987e21554464837505360e5ca2d81110eed010e13982e305521bb408380c517f20a8446483b4805b001c00d82a504b2036c016803d84d60aca016c66907ba11b497b8839100a10141bd82a50df600b438e96250bae0ed415081f50c5214d42fc864528a64d4a016c68f0565006e02486c900360dc4003800f005a01b4030811b007a580c23880530a060764021803080db5b842cc8463070e076428189948093042c024405382563f7a024c061005a00f400d800f000e19a4018960308e2010c1af888f07160f94158812b0032068c8388d9707e6027408d80b30711010e2aa835f071500b600d802d06560ca4021810b00c20124038839a80930eac1e7800708da11c42d2812b1fc5010e2ba80cf083d00b600d8007005a0e941b882d100860ce4135819901a9010e00d8389005b001c334802d0d924bdc41c883d245a00c4176868f09be0d44030402d800e03541ee802d0b2e4bdc1a2883724ae0dbc1669348805b0cec376811b019613cc290401b817e314416a802d0092165c1cd82b5023a0bb406486eb000e0f7416886890cd2010c0a08635033220e441b883d100a203c42493c324ae48b4b5c801b05de0bf4428842c8093001c334810b00c201240298077048a1bac1e386692416028c2bc826b08320dbc21f880c80930eac04482e8805b314416a800700da0124016405380c20d14029406d899a19a42cb839b028e0ad408e838f05da0f7434693eb00c218d40528839100a203cb5c934f0806006c04f87a90a2606fa016cc51000e19a4b46806100da44ec91c856706ba00b403bc38704b60f0c063402d80c20f1c23882d5000e19a40518419101a202c40992310f92495c8fb88010e8e4d6403b836d06560dbc36481f1018230a497896b9059a0cbc09f813d0d761b042438081052e0bbc17882230482045c01682e680ef0184051800707b21a7434786ff0cd20f0c13580c32e26459410381eb1a5e01dc03c86e480db0aec191806d1405031e1358198817f5a3405a40a1867e383405940898d9201b417640078006031c003871301aa031c00387130042) (q (ReplayFast.packedGroup 6 0x18fc43340018e661cd400a8011000a000400580312dba0022005c7350e66003400980410036003c00587330e6a003c00280210036007c23e86df0baa0062006c7350e66003c00f82cf0df6005400880010ab2006c36f8005004219942f2832f00ba55540068097026e00c41bd945700c200ac09d8399067e480401287df0fba554493486390caa17ac00e86170c1d005639a8733001e006c00b80150026009c0118000804f1cd4399800f0036005400986df000a00842ea81ed005e001c1668a26802b1cd439980050042120c37c801b0dbe19942ea827d0452005400f803f005e00ac02988d929821bb4166943104ca1ec43dd801d22b61fac422828d21be21ac47e9373274a013c11c80cc802b006c3998735000a008424186df0baa005400cc0ab005d005639a87330636006c005c7b1133200aa002c01b0e6a1ccc00280110016005400f800f002e0b3c011855f0a16122c9ec801300824c5c081837b0319005600587330e6a0014008801b0cca1754381803f005e00ac0138061002a0d74908801300a609944828475003a006434f83b926260b0c00b4027864a002c3998735000a004400d834d002e514401a815d0179002e00d87350e66000401f8325005e00ac0059707069a053c009805304ee0994482801c8017001c005846d00361cd4399800f0dbe001402280010e060b0c16b850b005600bc192803f00220f742f2806101f200541ae86f30c2e0934955837b251a5cd40c793c1261e0a5c025801300a6043400e400b8e6a1ccc0028011002e006a002c01b0e6a1ccc005800700020c94037815b093a0d6cb60802b000a018401885670032028c1c0808480171cd4399840b1d02009c0058012804f3a0403087350e66102c00f802f06765bb400c9411027619e43ef87bd2c3a00aa00dc02900c2009c1b3835d0e6a1ccc00d801f06c600bc0de8ad30086010424b4029804e0ae439a87330036014439a87330036000401480390c520c149bb850d0de500a639a87330072006c0008029005a015c00e402d8e6a1ccc00d80290bfa0f0400c8021074e009c1ae801f06c6517c2b884692216447c89e82f70066054480c40298e6a1ccc00d801f005609ac00c804d004e00047408011005200742eb802d0cd606f4009402d88d2009c15c87350e66006c000803903f2023ca0d803080531cd4399801900360004740801107be15ac234804d00720c1401895e91072203c9958438804f009c39a8733065e014c00983190056006c00f8001007200bc024802d12ba1f7c00e87b3060a07fcabb40278e6a1ccc01c801b0002011c04a802700a6010402880551ba618a498683052aee541c379841d0a19009e39a80490e66006c000803900760dfc2968031002211fc39a87330072003c00d8001007600c4370801f059e00ac37d802f1e1a4d5400e401b8e6a1ccc01c802900360d7400a84eb00c1006e3998735005e003c166802b007e006c013801300a60994219845d0039009e192805880370c9439a8733008e006c02980932855006e01484eb0036011c05d86f10e060c9c0308027002a0adc39a8733001e00c4370802f059a00ac01f803d006e016c00e8253048a10cc9158dbd20623d5413682690c3618749aa8205020a12048e2405b816e195c03a40298e661cd4017800f059a00ac192803f0052018400a835d00b2004c02982650866007431486f3121e006a02cc0ad2855015e33d8478809300fc024402d878600b417d4005800a02a2029c00500c5014600281b0809f0014076404d800a058200bc005002d012e0028868809300140584045800a036a021c0050975010600283e2807b00141df4039800a0ed201bc005076100ce00285a280630014083402f800a0b8a015c0050565008600282a8803f0014152401d800a0a8200cc00504e5004e002826e8023001412c400f800a0192004c0050011002e002855906aa0132004c48d0016004a002c00300620d5c02c801100421bfc018810b06ba018400e801f18a2580c00281ad02122aa4126807d0012019c03d8073010e022c118806b05060974a1281870e6a0fea002c011003200c402c800f000a4a8a00fc01d00320044085806100620d7402c80210dfe007c068802b03d24e8405c819b032a03fc0e9832705861692015c10901d21acc0d5904e803f00740088019014e042c030803106ba016401092db035a042402380bb01ba022c00f8ed700d200bc041875f0f8a02bc819930504a6093401591a0805f004437f805905a60064053803106ba042c010827d09a22ec4118802bae3e2aa200fc01d0022042c030805925b6003c2e88098803b042c01740198022042c030803100b21bfc8fc82b70be207a40bf400f801e016400880210dfe5a3462880610de200c428580b5005e0c9c1ae85a103ba0f4460d84170d4e067c05385f080231cd400c831901aa068438f80210002025c37f803100460074392835f00210076018872706ba14b2008c3270021006600c80210e3e1cd4000801d2d5210aa00ec71f00421cd400080190632143c00e80610ade00c4628833700a200ac00f803303e207641c385972b1a4d62019c3c3005a220c0e487df0606076c0eb87bd0d1e028c15e86a2805b099c13582088057008437f82c3008e157c07e820d2dcd0076b46801980420074007871f02160144030811b0e6a) (ReplayFast.packedGroup 1 0x187350e660014010801b001e0054008800105b6102c24e802f0a72001c01886ed059a11b423e8503252e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35062 : (runProg 6 (evenMask 217) (s35062,get4 s35062 0) p35062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2733 := (m.upC 52 0 [60, 36] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6079 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h78 h87 h91 h92 h96 h100 h112 h120 h122 h123 h124
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u28 := (R u92 Z1394 92)
  have u90 := (R u124 (R u96 (R u92 Z1433 92) 96) 124)
  have u84 := (R u124 (R u96 (R u92 Z1438 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 Z1439 92) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35062 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3672,Z7307,(R u1 Z4 1)⟩,⟨Z757,Z4973,Z757,Z757⟩,⟨Z1942,Z5532,Z1942,Z1942⟩,⟨Z2622,Z6557,Z2622,Z2622⟩⟩,⟨⟨Z228,Z3839,Z7489,Z228⟩,⟨Z1087,(R (R Z5098 u91 91) u120 120),Z1087,Z1087⟩,⟨(R u57 Z2091 57),Z5724,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2788 117),Z6819,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z436,Z4374,Z7683,Z436⟩,⟨Z1472,(R Z5227 u87 87),Z1472,Z1472⟩,⟨Z2242,Z5982,Z2242,Z2242⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6975,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4676,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1729,(R Z5377 u90 90),Z1729,Z1729⟩,⟨Z2414,Z6278,Z2414,Z2414⟩,⟨Z3427,Z7176,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,Z7395,(R u65 Z31 65)⟩,⟨Z859,(R Z5017 u120 120),Z859,Z859⟩,⟨Z1971,(R Z5555 u120 120),Z1971,Z1971⟩,⟨Z2689,Z6630,Z2689,Z2689⟩⟩,⟨⟨Z291,Z3881,Z7541,Z291⟩,⟨Z1128,Z5133,Z1128,Z1128⟩,⟨Z2145,(R Z5764 u120 120),Z2145,Z2145⟩,⟨(R u117 Z2846 117),Z6886,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z517,Z4416,Z7780,Z517⟩,⟨Z1518,(R (R Z5273 u87 87) u120 120),Z1518,Z1518⟩,⟨Z2321,Z6050,Z2321,Z2321⟩,⟨(R u64 Z3221 64),Z7010,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z705,(R Z4716 u120 120),Z705,Z705⟩,⟨Z1773,(R (R Z5408 u90 90) u120 120),Z1773,Z1773⟩,⟨Z2447,Z6338,Z2447,Z2447⟩,⟨Z3489,Z7200,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3756,Z7426,(R u4 (R u1 Z91 1) 4)⟩,⟨Z928,Z5049,Z928,Z928⟩,⟨Z2004,(R Z5583 u120 120),Z2004,Z2004⟩,⟨(R u53 Z2735 53),Z6716,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4116,Z7594,(R u4 Z340 4)⟩,⟨(R Z1203 u32 32),Z5159,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2180,Z5809,Z2180,Z2180⟩,⟨(R u57 Z2921 57),Z6917,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z615,Z4536,Z7827,Z615⟩,⟨Z1568,(R (R Z5308 u87 87) u120 120),Z1568,Z1568⟩,⟨Z2353,Z6110,Z2353,Z2353⟩,⟨Z3327,Z7051,Z3327,Z3327⟩⟩,⟨⟨Z722,Z4916,Z722,Z722⟩,⟨(R Z1816 u100 100),(R Z5449 u91 91),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u48 Z2465 48),Z6418,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3543,Z7235,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3800,Z7458,(R u68 Z160 68)⟩,⟨(R u4 Z989 4),(R Z5074 u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u48 Z2032 48),Z5685,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u117 Z2752 117),Z6762,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4252 u87 87),Z7648,(R u68 Z378 68)⟩,⟨Z1308,Z5192,Z1308,Z1308⟩,⟨Z2212,Z5856,Z2212,Z2212⟩,⟨(R u57 Z2956 57),Z6942,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z639,Z4602,Z639,Z639⟩,⟨(R u96 Z1640 96),(R Z5334 u90 90),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u78 Z2393 78),Z6182,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨Z3380,Z7115,Z3380,Z3380⟩⟩,⟨⟨Z741,(R Z4940 u90 90),Z741,Z741⟩,⟨(R u53 Z1888 53),(R (R Z5495 u91 91) u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6474,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3595,Z7279,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3680,Z7334,(R u1 Z18 1)⟩,⟨(R u78 Z786 78),Z4978,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1949,(R Z5538 u120 120),Z1949,Z1949⟩,⟨Z2639,Z6570,Z2639,Z2639⟩⟩,⟨⟨(R Z254 u14 14),Z3857,Z7506,(R Z254 u14 14)⟩,⟨Z1095,Z5105,Z1095,Z1095⟩,⟨(R u57 Z2102 57),(R Z5739 u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2807 53),Z6825,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z461 u14 14),Z4382,Z7738,(R Z461 u14 14)⟩,⟨Z1484,(R Z5234 u87 87),Z1484,Z1484⟩,⟨(R Z2266 u60 60),Z5998,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u64 Z3171 64),Z6980,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u78 Z693 78),Z4688,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1737,(R Z5382 u90 90),Z1737,Z1737⟩,⟨Z2418,Z6302,Z2418,Z2418⟩,⟨Z3446,Z7183,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z35,Z3722,Z7404,Z35⟩,⟨Z882,(R Z5025 u120 120),Z882,Z882⟩,⟨Z1975,Z5561,Z1975,Z1975⟩,⟨(R u124 Z2694 124),Z6646,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z304,Z3885,Z7553,Z304⟩,⟨Z1137,Z5138,Z1137,Z1137⟩,⟨Z2154,Z5778,Z2154,Z2154⟩,⟨Z2866,Z6899,Z2866,Z2866⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z4493,Z7785,(R (R Z543 u76 76) u91 91)⟩,⟨(R u78 Z1534 78),(R Z5283 u87 87),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2328,Z6062,Z2328,Z2328⟩,⟨(R (R Z3259 u123 123) u128 128),Z7019,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨Z709,Z4730,Z709,Z709⟩,⟨Z1787,(R Z5417 u90 90),Z1787,Z1787⟩,⟨(R Z2451 u112 112),Z6361,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3500,Z7206,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3778,Z7432,(R u68 (R u65 Z117 65) 68)⟩,⟨Z941,(R (R Z5057 u87 87) u90 90),Z941,Z941⟩,⟨Z2011,Z5661,Z2011,Z2011⟩,⟨(R u117 Z2739 117),Z6725,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4169,Z7601,(R u4 Z347 4)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5168 u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R Z2187 u122 122),Z5823,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z2928 57),Z6923,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z624 u14 14),Z4548,Z7837,(R Z624 u14 14)⟩,⟨Z1572,(R (R Z5315 u90 90) u91 91),Z1572,Z1572⟩,⟨(R u48 Z2360 48),Z6129,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3341,Z7073,Z3341,Z3341⟩⟩,⟨⟨Z728,(R (R Z4921 u87 87) u90 90),Z728,Z728⟩,⟨(R u4 Z1828 4),(R (R Z5460 u91 91) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u48 Z2469 48),Z6434,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3566,Z7252,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3806,Z7466,(R u1 Z176 1)⟩,⟨(R u53 Z1036 53),(R Z5079 u90 90),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u48 Z2038 48),Z5697,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u53 Z2756 53),Z6779,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4296 u90 90),Z7658,(R u1 Z389 1)⟩,⟨Z1313,(R (R Z5200 u87 87) u90 90),Z1313,Z1313⟩,⟨Z2217,(R Z5864 u120 120),Z2217,Z2217⟩,⟨(R u57 Z3013 57),Z6949,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z645,Z4616,Z645,Z645⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5352 u90 90),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u48 Z2402 48),Z6202,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3386,Z7142,Z3386,Z3386⟩⟩,⟨⟨Z745,(R (R Z4948 u90 90) u120 120),Z745,Z745⟩,⟨(R u117 Z1905 117),(R Z5501 u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2576,Z6486,Z2576,Z2576⟩,⟨Z3621,Z7284,Z3621,Z3621⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3686,Z7353,(R u65 Z23 65)⟩,⟨(R u1 Z814 1),(R Z4998 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1961,Z5545,Z1961,Z1961⟩,⟨(R Z2661 u123 123),Z6589,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z264,Z3873,Z7522,Z264⟩,⟨Z1113,(R Z5111 u120 120),Z1113,Z1113⟩,⟨(R u121 Z2119 121),(R Z5749 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u53 Z2817 53),Z6842,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z473 78),Z4392,Z7756,(R u78 Z473 78)⟩,⟨Z1496,(R Z5256 u87 87),Z1496,Z1496⟩,⟨Z2296,Z6014,Z2296,Z2296⟩,⟨Z3183,Z6996,Z3183,Z3183⟩⟩,⟨⟨(R u78 Z697 78),(R Z4696 u120 120),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1746,(R Z5391 u90 90),Z1746,Z1746⟩,⟨Z2439,Z6314,Z2439,Z2439⟩,⟨Z3465,Z7189,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3727,Z7411,(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5032 u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1984,Z5572,Z1984,Z1984⟩,⟨(R u53 Z2724 53),Z6662,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z328 u87 87),(R Z4060 u90 90),Z7564,(R Z328 u87 87)⟩,⟨Z1151,Z5148,Z1151,Z1151⟩,⟨Z2163,(R Z5784 u120 120),Z2163,Z2163⟩,⟨Z2878,Z6907,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z551 4),Z4506,Z7797,(R u4 Z551 4)⟩,⟨(R u96 Z1541 96),(R Z5290 u87 87),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2344,Z6078,Z2344,Z2344⟩,⟨(R u64 (R u48 Z3267 48) 64),Z7028,(R u64 (R u48 Z3267 48) 64),(R u64 (R u48 Z3267 48) 64)⟩⟩,⟨⟨Z713,(R Z4905 u90 90),Z713,Z713⟩,⟨Z1791,(R Z5425 u91 91),Z1791,Z1791⟩,⟨(R u64 (R u48 Z2457 48) 64),Z6378,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩,⟨Z3530,Z7218,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3787,Z7448,(R u4 Z149 4)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5063 u87 87),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2021,Z5670,Z2021,Z2021⟩,⟨(R u117 Z2743 117),Z6742,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4196 u87 87) u91 91),Z7619,(R u68 Z361 68)⟩,⟨(R u57 Z1248 57),(R Z5179 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2195,(R Z5828 u120 120),Z2195,Z2195⟩,⟨(R u121 Z2943 121),Z6930,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z629 78),Z4568,Z7844,(R u78 Z629 78)⟩,⟨(R u96 Z1589 96),(R (R (R Z5323 u90 90) u91 91) u120 120),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2379,Z6150,Z2379,Z2379⟩,⟨Z3355,Z7087,Z3355,Z3355⟩⟩,⟨⟨Z732,(R Z4927 u87 87),Z732,Z732⟩,⟨(R u4 Z1836 4),(R Z5472 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u64 (R u48 Z2473 48) 64),Z6455,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩,⟨Z3574,Z7260,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3826,Z7474,(R u65 Z202 65)⟩,⟨(R u117 Z1056 117),(R Z5086 u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z5703 u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u53 Z2760 53),Z6787,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4328 u91 91),Z7665,(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),(R (R Z5208 u87 87) u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2224,Z5914,Z2224,Z2224⟩,⟨(R u124 (R u92 Z3098 92) 124),Z6959,(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4634 u120 120),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u65 Z1689 65),(R Z5357 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u48 Z2406 48),Z6218,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3413,Z7150,Z3413,Z3413⟩⟩,⟨⟨Z749,(R Z4954 u91 91),Z749,Z749⟩,⟨(R u117 Z1914 117),Z5521,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2598,Z6541,Z2598,Z2598⟩,⟨Z3635,Z7295,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3710,Z7377,(R u65 Z27 65)⟩,⟨(R u65 Z845 65),(R Z5008 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1965,Z5550,Z1965,Z1965⟩,⟨Z2667,Z6610,Z2667,Z2667⟩⟩,⟨⟨Z277,Z3877,Z7531,Z277⟩,⟨Z1124,Z5128,Z1124,Z1124⟩,⟨(R u121 Z2126 121),(R Z5757 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2821 53),Z6872,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z503,(R Z4407 u120 120),Z7763,Z503⟩,⟨Z1500,(R (R Z5264 u87 87) u120 120),Z1500,Z1500⟩,⟨Z2316,Z6034,Z2316,Z2316⟩,⟨(R (R Z3207 u122 122) u128 128),Z7005,(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨(R u78 Z701 78),Z4706,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R Z1762 u100 100),(R Z5396 u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2443,Z6326,Z2443,Z2443⟩,⟨Z3471,Z7196,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3738,Z7418,(R u68 (R u65 Z65 65) 68)⟩,⟨Z917,(R Z5043 u120 120),Z917,Z917⟩,⟨Z1998,(R Z5577 u120 120),Z1998,Z1998⟩,⟨(R u53 Z2729 53),Z6690,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z333 u87 87),Z4104,Z7574,(R Z333 u87 87)⟩,⟨Z1182,(R Z5153 u120 120),Z1182,Z1182⟩,⟨Z2169,Z5794,Z2169,Z2169⟩,⟨(R u57 Z2916 57),Z6912,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4511,Z7815,(R u4 Z564 4)⟩,⟨Z1564,(R Z5302 u87 87),Z1564,Z1564⟩,⟨Z2348,Z6090,Z2348,Z2348⟩,⟨Z3319,Z7038,Z3319,Z3319⟩⟩,⟨⟨Z717,Z4911,Z717,Z717⟩,⟨Z1808,(R Z5443 u91 91),Z1808,Z1808⟩,⟨(R u48 Z2461 48),Z6394,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3538,Z7229,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3793,Z7454,(R u4 Z155 4)⟩,⟨(R u4 Z976 4),(R (R Z5069 u87 87) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2027,Z5678,Z2027,Z2027⟩,⟨(R u117 Z2748 117),Z6754,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4238 u87 87) u120 120),Z7644,(R u68 Z371 68)⟩,⟨(R u121 Z1280 121),Z5185,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2206,(R Z5834 u120 120),Z2206,Z2206⟩,⟨(R u57 Z2952 57),Z6937,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4576 u120 120),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 Z1634 96),(R Z5329 u90 90),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u78 Z2383 78),Z6164,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3373,Z7110,Z3373,Z3373⟩⟩,⟨⟨Z737,(R Z4935 u87 87),Z737,Z737⟩,⟨(R u53 Z1874 53),(R (R Z5484 u91 91) u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6466,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3589,Z7266,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3830,Z7479,(R u65 Z214 65)⟩,⟨(R u117 Z1069 117),(R Z5092 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z5715,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u117 Z2784 117),Z6798,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4355 u91 91) u120 120),Z7671,(R u65 Z427 65)⟩,⟨Z1455,(R (R Z5220 u87 87) u91 91),Z1455,Z1455⟩,⟨(R Z2238 u123 123),Z5966,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6968,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z685 78),Z4646,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1706,(R (R Z5369 u90 90) u120 120),Z1706,Z1706⟩,⟨(R u48 Z2410 48),Z6246,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3420,Z7168,Z3420,Z3420⟩⟩,⟨⟨Z753,(R Z4965 u91 91),Z753,Z753⟩,⟨Z1931,Z5527,Z1931,Z1931⟩,⟨(R Z2610 u122 122),Z6549,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3645,Z7302,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3674,Z7308,(R u1 Z12 1)⟩,⟨Z758,Z4974,Z758,Z758⟩,⟨Z1943,Z5534,Z1943,Z1943⟩,⟨Z2623,Z6561,Z2623,Z2623⟩⟩,⟨⟨(R Z249 u14 14),Z3840,Z7491,(R Z249 u14 14)⟩,⟨Z1088,(R Z5100 u91 91),Z1088,Z1088⟩,⟨(R u57 Z2095 57),(R Z5728 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2789 117),Z6821,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z440,Z4376,Z7685,Z440⟩,⟨Z1473,(R Z5229 u87 87),Z1473,Z1473⟩,⟨(R u48 Z2243 48),Z5989,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6976,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4678 u120 120),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1734,(R (R Z5378 u90 90) u120 120),Z1734,Z1734⟩,⟨Z2415,Z6284,Z2415,Z2415⟩,⟨Z3430,Z7178,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3718,Z7401,(R u65 Z32 65)⟩,⟨Z864,Z5019,Z864,Z864⟩,⟨Z1972,Z5557,Z1972,Z1972⟩,⟨(R Z2690 u60 60),Z6634,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z301,Z3882,Z7543,Z301⟩,⟨Z1132,(R Z5134 u120 120),Z1132,Z1132⟩,⟨Z2147,Z5766,Z2147,Z2147⟩,⟨(R (R Z2857 u87 87) u120 120),Z6889,(R (R Z2857 u87 87) u120 120),(R (R Z2857 u87 87) u120 120)⟩⟩,⟨⟨Z532,Z4420,Z7782,Z532⟩,⟨(R u96 Z1528 96),(R Z5275 u87 87),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2322,Z6054,Z2322,Z2322⟩,⟨Z3237,Z7013,Z3237,Z3237⟩⟩,⟨⟨Z706,(R Z4718 u120 120),Z706,Z706⟩,⟨Z1776,(R Z5410 u90 90),Z1776,Z1776⟩,⟨(R Z2448 u112 112),Z6342,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3493,Z7202,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3763,Z7427,(R u4 (R u1 Z92 1) 4)⟩,⟨Z930,(R Z5052 u120 120),Z930,Z930⟩,⟨Z2008,Z5586,Z2008,Z2008⟩,⟨(R u53 Z2736 53),Z6719,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4120,Z7598,(R u4 Z341 4)⟩,⟨(R Z1207 u32 32),Z5163,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2183 u122 122),(R Z5812 u120 120),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z2922 57),Z6918,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z618,(R Z4538 u120 120),Z7830,Z618⟩,⟨Z1569,(R (R Z5309 u87 87) u120 120),Z1569,Z1569⟩,⟨Z2354,Z6114,Z2354,Z2354⟩,⟨Z3331,Z7056,Z3331,Z3331⟩⟩,⟨⟨Z723,(R Z4917 u120 120),Z723,Z723⟩,⟨(R u4 Z1822 4),(R (R Z5450 u91 91) u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u64 (R u48 Z2466 48) 64),Z6422,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩,⟨Z3546,Z7236,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3801,Z7459,(R u68 Z164 68)⟩,⟨Z1023,(R Z5076 u90 90),Z1023,Z1023⟩,⟨Z2033,Z5686,Z2033,Z2033⟩,⟨Z2753,Z6765,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z379 68),(R Z4272 u90 90),Z7649,(R u68 Z379 68)⟩,⟨(R Z1310 u28 28),(R (R (R Z5193 u87 87) u90 90) u91 91),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2214,(R Z5858 u120 120),Z2214,Z2214⟩,⟨(R u57 Z3010 57),Z6943,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z640,(R Z4606 u120 120),Z640,Z640⟩,⟨(R u96 (R u92 Z1643 92) 96),(R (R Z5336 u90 90) u120 120),(R u96 (R u92 Z1643 92) 96),(R u96 (R u92 Z1643 92) 96)⟩,⟨(R u78 Z2394 78),Z6186,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3382,Z7116,Z3382,Z3382⟩⟩,⟨⟨Z742,(R Z4942 u90 90),Z742,Z742⟩,⟨(R u53 Z1891 53),(R Z5497 u91 91),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6478,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3596,Z7280,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3682,Z7337,(R u65 Z20 65)⟩,⟨(R u96 (R u78 Z787 78) 96),Z4991,(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨Z1952,Z5540,Z1952,Z1952⟩,⟨Z2645,Z6574,Z2645,Z2645⟩⟩,⟨⟨(R u78 Z256 78),Z3861,Z7508,(R u78 Z256 78)⟩,⟨Z1098,Z5106,Z1098,Z1098⟩,⟨(R u121 Z2112 121),(R Z5743 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u53 Z2808 53),Z6826,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z462 u14 14),Z4384,Z7748,(R Z462 u14 14)⟩,⟨Z1485,(R Z5247 u87 87),Z1485,Z1485⟩,⟨(R u124 Z2271 124),Z6002,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u64 Z3172 64),Z6992,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨(R u78 Z694 78),Z4690,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1738,(R (R Z5386 u90 90) u120 120),Z1738,Z1738⟩,⟨Z2419,Z6304,Z2419,Z2419⟩,⟨Z3462,Z7184,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3724,Z7405,(R u4 (R u1 Z36 1) 4)⟩,⟨Z885,Z5027,Z885,Z885⟩,⟨Z1976,(R Z5562 u120 120),Z1976,Z1976⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6648,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z306,Z3886,Z7554,Z306⟩,⟨Z1140,Z5140,Z1140,Z1140⟩,⟨Z2157,(R Z5779 u120 120),Z2157,Z2157⟩,⟨(R u64 Z2874 64),Z6901,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4494,Z7787,(R (R Z544 u76 76) u91 91)⟩,⟨Z1535,(R Z5284 u87 87),Z1535,Z1535⟩,⟨Z2334,Z6070,Z2334,Z2334⟩,⟨(R (R Z3260 u123 123) u128 128),Z7020,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨Z710,Z4731,Z710,Z710⟩,⟨Z1788,(R Z5419 u91 91),Z1788,Z1788⟩,⟨(R Z2452 u112 112),Z6362,(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3501,Z7207,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3780,Z7444,(R u68 (R u65 Z118 65) 68)⟩,⟨Z942,(R (R Z5058 u87 87) u91 91),Z942,Z942⟩,⟨Z2012,Z5662,Z2012,Z2012⟩,⟨(R u117 Z2740 117),Z6729,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4174 u120 120),Z7602,(R u4 Z351 4)⟩,⟨Z1235,Z5170,Z1235,Z1235⟩,⟨(R Z2188 u122 122),(R Z5824 u120 120),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z2929 57),Z6926,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z626 78),Z4550,Z7838,(R u78 Z626 78)⟩,⟨Z1573,(R (R Z5317 u90 90) u91 91),Z1573,Z1573⟩,⟨(R u48 Z2362 48),Z6138,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3351,Z7076,Z3351,Z3351⟩⟩,⟨⟨Z729,(R (R Z4922 u87 87) u91 91),Z729,Z729⟩,⟨(R u4 Z1831 4),(R Z5462 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u64 (R u48 Z2470 48) 64),Z6442,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩,⟨Z3568,Z7254,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3808,Z7469,(R u1 Z180 1)⟩,⟨(R u53 Z1038 53),(R Z5080 u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u48 Z2039 48),(R Z5698 u120 120),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u53 Z2757 53),Z6781,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4298 u90 90) u120 120),Z7660,(R u1 Z392 1)⟩,⟨Z1358,(R (R (R Z5204 u87 87) u90 90) u120 120),Z1358,Z1358⟩,⟨Z2219,(R Z5865 u120 120),Z2219,Z2219⟩,⟨(R u57 Z3014 57),Z6950,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z651,Z4618,Z651,Z651⟩,⟨(R u1 Z1663 1),(R Z5353 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u48 Z2403 48),Z6206,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3388,Z7146,Z3388,Z3388⟩⟩,⟨⟨Z746,(R Z4950 u90 90),Z746,Z746⟩,⟨(R u117 Z1907 117),(R (R Z5504 u91 91) u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2581,Z6533,Z2581,Z2581⟩,⟨Z3625,Z7285,Z3625,Z3625⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3688,Z7359,(R u65 Z24 65)⟩,⟨Z833,Z5000,Z833,Z833⟩,⟨Z1962,Z5546,Z1962,Z1962⟩,⟨(R Z2663 u123 123),Z6594,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u78 Z268 78),Z3874,Z7525,(R u78 Z268 78)⟩,⟨Z1114,Z5113,Z1114,Z1114⟩,⟨(R u121 Z2121 121),Z5752,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2818 53),Z6845,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4400,Z7757,(R (R Z490 u76 76) u90 90)⟩,⟨Z1497,(R Z5257 u87 87),Z1497,Z1497⟩,⟨Z2299,Z6018,Z2299,Z2299⟩,⟨Z3204,Z6998,Z3204,Z3204⟩⟩,⟨⟨(R u78 Z698 78),Z4701,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1755,(R Z5392 u90 90),Z1755,Z1755⟩,⟨Z2440,Z6318,Z2440,Z2440⟩,⟨Z3467,Z7190,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3733,Z7413,(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z914 u84 84) u90 90),Z5034,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1986,(R Z5573 u120 120),Z1986,Z1986⟩,⟨(R u53 Z2725 53),Z6666,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z329,(R Z4064 u91 91),Z7568,Z329⟩,⟨Z1153,Z5149,Z1153,Z1153⟩,⟨Z2164,(R Z5785 u120 120),Z2164,Z2164⟩,⟨(R u64 Z2879 64),Z6908,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4508,Z7800,(R u4 Z555 4)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R Z5291 u87 87),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2345,Z6079,Z2345,Z2345⟩,⟨(R u64 (R u48 Z3272 48) 64),Z7031,(R u64 (R u48 Z3272 48) 64),(R u64 (R u48 Z3272 48) 64)⟩⟩,⟨⟨Z714,Z4907,Z714,Z714⟩,⟨Z1802,(R (R Z5427 u91 91) u120 120),Z1802,Z1802⟩,⟨(R u48 Z2458 48),Z6382,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3531,Z7221,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3789,Z7449,(R u4 Z152 4)⟩,⟨(R (R (R Z968 u84 84) u87 87) u91 91),(R Z5064 u87 87),(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨Z2024,Z5671,Z2024,Z2024⟩,⟨(R u117 Z2744 117),Z6745,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4200 u87 87),Z7620,(R u68 Z365 68)⟩,⟨(R u57 Z1250 57),Z5181,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2196,Z5830,Z2196,Z2196⟩,⟨(R u121 Z2944 121),Z6932,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4569,Z7849,(R u78 Z631 78)⟩,⟨Z1595,(R (R Z5325 u90 90) u91 91),Z1595,Z1595⟩,⟨Z2380,Z6154,Z2380,Z2380⟩,⟨Z3357,Z7089,Z3357,Z3357⟩⟩,⟨⟨Z733,(R Z4929 u87 87),Z733,Z733⟩,⟨(R u4 Z1837 4),(R (R Z5477 u91 91) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u64 (R u48 Z2474 48) 64),Z6456,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩,⟨Z3575,Z7261,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3827,Z7475,(R u65 Z206 65)⟩,⟨(R u117 Z1058 117),(R Z5087 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z5704 u120 120),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u53 Z2761 53),Z6789,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4340 u91 91),Z7667,(R u65 Z421 65)⟩,⟨Z1367,(R (R Z5210 u87 87) u91 91),Z1367,Z1367⟩,⟨Z2226,Z5954,Z2226,Z2226⟩,⟨(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z6962,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4636 u120 120),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u65 Z1694 65),(R (R Z5359 u90 90) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u48 Z2407 48),Z6221,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3415,Z7159,Z3415,Z3415⟩⟩,⟨⟨Z750,(R Z4958 u91 91),Z750,Z750⟩,⟨(R u117 Z1917 117),Z5523,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2602,Z6542,Z2602,Z2602⟩,⟨Z3641,Z7297,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3712,Z7383,(R u65 Z28 65)⟩,⟨(R u65 Z849 65),Z5010,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1966,Z5551,Z1966,Z1966⟩,⟨Z2672,Z6614,Z2672,Z2672⟩⟩,⟨⟨Z281,Z3878,Z7533,Z281⟩,⟨Z1125,Z5129,Z1125,Z1125⟩,⟨(R u121 Z2128 121),Z5759,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2822 53),Z6879,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z512,(R Z4408 u120 120),Z7764,Z512⟩,⟨Z1505,(R Z5266 u87 87),Z1505,Z1505⟩,⟨Z2318,Z6038,Z2318,Z2318⟩,⟨(R Z3208 u128 128),Z7006,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4713 u120 120),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1764 u100 100),(R Z5403 u90 90),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2444,Z6330,Z2444,Z2444⟩,⟨Z3472,Z7197,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z88,Z3739,Z7421,Z88⟩,⟨Z922,Z5045,Z922,Z922⟩,⟨Z2001,Z5579,Z2001,Z2001⟩,⟨(R u53 Z2731 53),Z6692,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z334,(R Z4106 u120 120),Z7575,Z334⟩,⟨Z1183,Z5155,Z1183,Z1183⟩,⟨Z2173,Z5795,Z2173,Z2173⟩,⟨(R u57 Z2917 57),Z6913,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z599,Z4512,Z7819,Z599⟩,⟨Z1565,(R (R Z5303 u87 87) u120 120),Z1565,Z1565⟩,⟨(R u48 Z2349 48),Z6094,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3321,Z7041,Z3321,Z3321⟩⟩,⟨⟨Z718,Z4912,Z718,Z718⟩,⟨(R Z1813 u100 100),(R Z5445 u91 91),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u64 (R u48 Z2462 48) 64),Z6402,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩,⟨Z3539,Z7232,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3794,Z7455,(R u4 Z156 4)⟩,⟨(R u4 Z980 4),(R Z5071 u87 87),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2028,Z5679,Z2028,Z2028⟩,⟨(R u117 Z2749 117),Z6755,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4240 u87 87) u120 120),Z7645,(R u68 Z372 68)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5186,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2207,Z5837,Z2207,Z2207⟩,⟨(R u57 Z2953 57),Z6939,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4584,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1635 96),(R Z5330 u90 90),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u78 Z2384 78),Z6170,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3375,Z7111,Z3375,Z3375⟩⟩,⟨⟨Z738,(R Z4936 u87 87),Z738,Z738⟩,⟨(R u53 Z1877 53),(R Z5486 u91 91),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6469,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3591,Z7268,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3833,Z7480,(R u65 Z218 65)⟩,⟨(R Z1070 u87 87),(R Z5093 u91 91),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2083,Z5717,Z2083,Z2083⟩,⟨(R u117 Z2785 117),Z6800,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4356 u91 91) u120 120),Z7674,(R u65 Z428 65)⟩,⟨Z1469,(R (R Z5221 u87 87) u91 91),Z1469,Z1469⟩,⟨(R Z2239 u123 123),Z5970,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6972,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4648,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1712,(R Z5371 u90 90),Z1712,Z1712⟩,⟨(R u48 Z2411 48),Z6253,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3422,Z7170,Z3422,Z3422⟩⟩,⟨⟨Z754,Z4967,Z754,Z754⟩,⟨Z1935,(R Z5528 u120 120),Z1935,Z1935⟩,⟨(R Z2611 u122 122),Z6550,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3647,Z7303,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3675,Z7310,(R u1 Z13 1)⟩,⟨(R u48 Z765 48),(R Z4975 u120 120),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨Z1945,Z5536,Z1945,Z1945⟩,⟨Z2634,Z6562,Z2634,Z2634⟩⟩,⟨⟨(R Z250 u14 14),Z3841,Z7495,(R Z250 u14 14)⟩,⟨Z1090,(R Z5101 u91 91),Z1090,Z1090⟩,⟨(R u57 Z2097 57),Z5730,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2805 u120 120),Z6822,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z450,Z4378,Z7733,Z450⟩,⟨Z1474,(R (R Z5231 u87 87) u120 120),Z1474,Z1474⟩,⟨(R u48 Z2247 48),Z5990,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3158,Z6978,Z3158,Z3158⟩⟩,⟨⟨(R u78 Z691 78),(R Z4680 u120 120),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1735,(R Z5380 u90 90),Z1735,Z1735⟩,⟨Z2416,Z6294,Z2416,Z2416⟩,⟨Z3441,Z7179,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3719,Z7402,(R u65 Z33 65)⟩,⟨Z873,Z5020,Z873,Z873⟩,⟨Z1973,Z5558,Z1973,Z1973⟩,⟨(R Z2691 u60 60),Z6638,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z302,Z3883,Z7546,Z302⟩,⟨Z1134,Z5136,Z1134,Z1134⟩,⟨Z2149,Z5767,Z2149,Z2149⟩,⟨(R u64 Z2864 64),Z6892,(R u64 Z2864 64),(R u64 Z2864 64)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4472,Z7783,(R (R Z540 u76 76) u91 91)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R Z5276 u87 87),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2323,Z6056,Z2323,Z2323⟩,⟨Z3257,Z7014,Z3257,Z3257⟩⟩,⟨⟨Z707,(R Z4720 u120 120),Z707,Z707⟩,⟨Z1777,(R (R Z5413 u90 90) u120 120),Z1777,Z1777⟩,⟨(R Z2449 u112 112),Z6350,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3495,Z7203,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3775,Z7428,(R u68 (R u65 Z115 65) 68)⟩,⟨Z935,(R Z5053 u120 120),Z935,Z935⟩,⟨Z2009,Z5657,Z2009,Z2009⟩,⟨(R u117 Z2737 117),Z6721,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4136,Z7599,(R u4 Z345 4)⟩,⟨(R Z1208 u32 32),Z5166,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2185 u122 122),(R Z5813 u120 120),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z2926 57),Z6920,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z619,(R Z4540 u120 120),Z7833,Z619⟩,⟨Z1570,(R Z5312 u87 87),Z1570,Z1570⟩,⟨Z2356,Z6118,Z2356,Z2356⟩,⟨Z3337,Z7070,Z3337,Z3337⟩⟩,⟨⟨Z724,Z4919,Z724,Z724⟩,⟨(R u4 Z1825 4),(R Z5452 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u48 Z2467 48),Z6426,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3550,Z7248,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R (R (R (R u68 Z174 68) u76 76) u84 84) u100 100),Z3803,Z7461,(R (R (R (R u68 Z174 68) u76 76) u84 84) u100 100)⟩,⟨(R u53 Z1027 53),(R Z5077 u90 90),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2034,Z5693,Z2034,Z2034⟩,⟨(R u53 Z2754 53),Z6767,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z384,(R Z4276 u90 90),Z7650,Z384⟩,⟨(R Z1311 u28 28),(R (R Z5194 u87 87) u90 90),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2215,(R Z5859 u120 120),Z2215,Z2215⟩,⟨(R u57 Z3011 57),Z6944,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z641,(R Z4608 u120 120),Z641,Z641⟩,⟨(R u96 (R u92 Z1644 92) 96),(R Z5338 u90 90),(R u96 (R u92 Z1644 92) 96),(R u96 (R u92 Z1644 92) 96)⟩,⟨(R Z2395 u112 112),Z6193,(R Z2395 u112 112),(R Z2395 u112 112)⟩,⟨Z3384,Z7131,Z3384,Z3384⟩⟩,⟨⟨Z743,(R Z4944 u90 90),Z743,Z743⟩,⟨(R u117 Z1900 117),(R Z5498 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2560,Z6482,Z2560,Z2560⟩,⟨Z3613,Z7281,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3683,Z7340,(R u65 Z21 65)⟩,⟨(R u96 (R u78 Z798 78) 96),Z4994,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1954,Z5542,Z1954,Z1954⟩,⟨Z2649,Z6577,Z2649,Z2649⟩⟩,⟨⟨(R u78 Z262 78),Z3866,Z7509,(R u78 Z262 78)⟩,⟨Z1099,Z5107,Z1099,Z1099⟩,⟨(R u121 Z2115 121),Z5745,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u53 Z2809 53),Z6827,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z464,Z4386,Z7754,Z464⟩,⟨Z1487,(R Z5252 u87 87),Z1487,Z1487⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z6006,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R u64 Z3173 64),Z6994,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4693 u120 120),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1743,(R Z5388 u90 90),Z1743,Z1743⟩,⟨Z2420,Z6309,Z2420,Z2420⟩,⟨Z3463,Z7185,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3725,Z7406,(R u4 (R u1 Z37 1) 4)⟩,⟨Z888,Z5028,Z888,Z888⟩,⟨Z1977,Z5564,Z1977,Z1977⟩,⟨(R u53 Z2722 53),Z6654,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z316,Z3967,Z7555,Z316⟩,⟨Z1146,Z5142,Z1146,Z1146⟩,⟨Z2159,Z5781,Z2159,Z2159⟩,⟨(R u64 Z2876 64),Z6902,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4498 u120 120),Z7788,(R Z545 u91 91)⟩,⟨(R u78 Z1536 78),(R Z5286 u87 87),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2336,Z6074,Z2336,Z2336⟩,⟨(R Z3263 u123 123),Z7023,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z711,Z4732,Z711,Z711⟩,⟨Z1789,(R Z5421 u91 91),Z1789,Z1789⟩,⟨(R u48 Z2455 48),Z6370,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3505,Z7209,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3782,Z7446,(R u4 Z144 4)⟩,⟨(R (R (R Z964 u84 84) u87 87) u91 91),(R Z5059 u87 87),(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨Z2013,Z5664,Z2013,Z2013⟩,⟨(R u117 Z2741 117),Z6736,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4182,Z7612,(R u4 Z352 4)⟩,⟨(R u57 Z1239 57),Z5171,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,Z5826,Z2189,Z2189⟩,⟨(R u121 Z2939 121),Z6928,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z627 78),Z4552,Z7840,(R u78 Z627 78)⟩,⟨(R u96 Z1582 96),(R (R Z5319 u90 90) u91 91),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2365,Z6142,Z2365,Z2365⟩,⟨Z3352,Z7078,Z3352,Z3352⟩⟩,⟨⟨Z730,(R Z4923 u87 87),Z730,Z730⟩,⟨(R u4 Z1833 4),(R (R Z5469 u91 91) u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u64 (R u48 Z2471 48) 64),Z6453,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩,⟨Z3569,Z7258,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3809,Z7471,(R u1 Z181 1)⟩,⟨(R u53 Z1039 53),(R Z5083 u90 90),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u48 Z2044 48),Z5700,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u53 Z2758 53),Z6783,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4306 u90 90),Z7661,(R u1 Z398 1)⟩,⟨Z1359,(R (R Z5206 u87 87) u90 90),Z1359,Z1359⟩,⟨Z2220,Z5868,Z2220,Z2220⟩,⟨(R u57 Z3015 57),Z6953,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4629,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u1 Z1677 1),(R Z5354 u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u48 Z2404 48),Z6210,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3390,Z7148,Z3390,Z3390⟩⟩,⟨⟨Z747,(R Z4951 u90 90),Z747,Z747⟩,⟨(R u117 Z1911 117),(R (R Z5505 u91 91) u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2582,Z6537,Z2582,Z2582⟩,⟨Z3632,Z7287,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,Z7364,(R u65 Z25 65)⟩,⟨(R u65 Z840 65),Z5001,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1963,(R Z5547 u120 120),Z1963,Z1963⟩,⟨(R Z2665 u123 123),Z6602,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u78 Z269 78),Z3875,Z7527,(R u78 Z269 78)⟩,⟨Z1116,Z5114,Z1116,Z1116⟩,⟨(R u121 Z2123 121),Z5753,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2819 53),Z6853,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z493,(R Z4405 u120 120),Z7759,Z493⟩,⟨Z1498,(R Z5260 u87 87),Z1498,Z1498⟩,⟨Z2308,Z6022,Z2308,Z2308⟩,⟨(R (R Z3205 u122 122) u128 128),Z7003,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨(R u78 Z699 78),Z4702,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1760 u100 100),(R (R Z5393 u90 90) u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2441,Z6322,Z2441,Z2441⟩,⟨Z3469,Z7192,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3735,Z7414,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z915 u90 90),Z5035,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1992,Z5575,Z1992,Z1992⟩,⟨(R u53 Z2726 53),Z6674,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z330 u87 87),Z4068,Z7569,(R Z330 u87 87)⟩,⟨Z1154,Z5151,Z1154,Z1154⟩,⟨Z2166,Z5788,Z2166,Z2166⟩,⟨Z2882,Z6910,Z2882,Z2882⟩⟩,⟨⟨(R u4 Z557 4),Z4509,Z7805,(R u4 Z557 4)⟩,⟨(R u78 Z1546 78),(R (R Z5299 u87 87) u120 120),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2346,Z6082,Z2346,Z2346⟩,⟨(R u64 (R u48 Z3278 48) 64),Z7032,(R u64 (R u48 Z3278 48) 64),(R u64 (R u48 Z3278 48) 64)⟩⟩,⟨⟨Z715,Z4909,Z715,Z715⟩,⟨Z1803,(R Z5429 u91 91),Z1803,Z1803⟩,⟨(R u48 Z2459 48),Z6386,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3534,Z7223,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3791,Z7450,(R u4 Z153 4)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z5065 u87 87),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z2025,Z5674,Z2025,Z2025⟩,⟨(R u117 Z2745 117),Z6746,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4206 u87 87),Z7621,(R u68 Z366 68)⟩,⟨(R u57 Z1251 57),Z5182,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2198,Z5831,Z2198,Z2198⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z6934,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u78 Z632 78),Z4570,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1605 u87 87) u91 91),(R (R Z5326 u90 90) u91 91),(R (R Z1605 u87 87) u91 91),(R (R Z1605 u87 87) u91 91)⟩,⟨(R u78 Z2381 78),Z6158,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3359,Z7095,Z3359,Z3359⟩⟩,⟨⟨Z735,(R Z4931 u87 87),Z735,Z735⟩,⟨(R u4 Z1838 4),(R Z5479 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6458,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3577,Z7262,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3828,Z7476,(R u65 Z212 65)⟩,⟨(R u117 Z1059 117),(R Z5088 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R Z2079 u100 100) u120 120),Z5707,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u53 Z2762 53),Z6791,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4353 u91 91) u120 120),Z7669,(R u65 Z422 65)⟩,⟨Z1447,(R (R Z5216 u87 87) u91 91),Z1447,Z1447⟩,⟨Z2233,Z5958,Z2233,Z2233⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6965,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4642,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1698 65),(R Z5362 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u48 Z2408 48),Z6226,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3417,Z7160,Z3417,Z3417⟩⟩,⟨⟨Z751,(R (R Z4962 u91 91) u120 120),Z751,Z751⟩,⟨Z1924,Z5524,Z1924,Z1924⟩,⟨(R Z2607 u122 122),Z6545,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3642,Z7298,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3713,Z7385,(R u65 Z29 65)⟩,⟨(R u65 Z851 65),Z5013,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1968,Z5553,Z1968,Z1968⟩,⟨Z2673,Z6618,Z2673,Z2673⟩⟩,⟨⟨Z289,Z3879,Z7536,Z289⟩,⟨Z1126,Z5130,Z1126,Z1126⟩,⟨Z2131,Z5762,Z2131,Z2131⟩,⟨(R u117 Z2843 117),Z6881,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z514,Z4414,Z7770,Z514⟩,⟨Z1507,(R Z5267 u87 87),Z1507,Z1507⟩,⟨Z2319,Z6042,Z2319,Z2319⟩,⟨(R Z3209 u122 122),Z7007,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4714 u120 120),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1765,(R (R Z5404 u90 90) u120 120),Z1765,Z1765⟩,⟨Z2445,Z6334,Z2445,Z2445⟩,⟨Z3477,Z7198,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3741,Z7424,(R u4 (R u1 Z89 1) 4)⟩,⟨Z924,Z5046,Z924,Z924⟩,⟨Z2002,Z5580,Z2002,Z2002⟩,⟨(R u53 Z2732 53),Z6694,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4108 u120 120),Z7576,(R u4 Z335 4)⟩,⟨Z1186,Z5156,Z1186,Z1186⟩,⟨Z2175,(R Z5803 u120 120),Z2175,Z2175⟩,⟨(R u57 Z2918 57),Z6914,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z612,Z4516,Z7820,Z612⟩,⟨Z1566,(R Z5305 u87 87),Z1566,Z1566⟩,⟨(R u48 Z2350 48),Z6102,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3323,Z7044,Z3323,Z3323⟩⟩,⟨⟨Z719,Z4913,Z719,Z719⟩,⟨(R Z1814 u100 100),(R Z5446 u91 91),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u48 Z2463 48),Z6403,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3540,Z7233,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3795,Z7456,(R u4 Z157 4)⟩,⟨(R u4 Z982 4),(R Z5072 u87 87),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2029,Z5681,Z2029,Z2029⟩,⟨(R u117 Z2750 117),Z6758,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4246 u87 87),Z7646,(R u68 Z373 68)⟩,⟨Z1294,(R Z5188 u120 120),Z1294,Z1294⟩,⟨Z2209,(R Z5853 u120 120),Z2209,Z2209⟩,⟨(R u57 Z2954 57),Z6940,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z637,Z4586,Z637,Z637⟩,⟨(R u96 (R u92 Z1637 92) 96),(R Z5331 u90 90),(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,⟨Z2391,Z6174,Z2391,Z2391⟩,⟨Z3376,Z7112,Z3376,Z3376⟩⟩,⟨⟨Z739,(R (R Z4937 u90 90) u91 91),Z739,Z739⟩,⟨(R u53 Z1879 53),(R Z5487 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6470,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3593,Z7272,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3835,Z7483,(R u65 Z219 65)⟩,⟨Z1076,(R Z5094 u91 91),Z1076,Z1076⟩,⟨(R u57 Z2086 57),(R Z5721 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2786 117),Z6803,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4362 u91 91),Z7675,(R u65 Z430 65)⟩,⟨Z1470,(R Z5223 u87 87),Z1470,Z1470⟩,⟨(R Z2240 u123 123),Z5974,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6973,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4673,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1720,(R Z5374 u90 90),Z1720,Z1720⟩,⟨Z2412,Z6262,Z2412,Z2412⟩,⟨Z3424,Z7173,Z3424,Z3424⟩⟩,⟨⟨Z755,Z4969,Z755,Z755⟩,⟨Z1937,Z5530,Z1937,Z1937⟩,⟨Z2613,Z6553,Z2613,Z2613⟩,⟨Z3651,Z7304,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3677,Z7333,(R u1 Z17 1)⟩,⟨(R (R Z779 u14 14) u32 32),Z4977,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1948,Z5537,Z1948,Z1948⟩,⟨Z2635,Z6564,Z2635,Z2635⟩⟩,⟨⟨Z251,Z3854,Z7502,Z251⟩,⟨Z1093,Z5103,Z1093,Z1093⟩,⟨(R u57 Z2100 57),Z5731,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2806,Z6823,Z2806,Z2806⟩⟩,⟨⟨Z456,Z4380,Z7735,Z456⟩,⟨Z1479,(R Z5233 u87 87),Z1479,Z1479⟩,⟨(R u48 Z2249 48),Z5994,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u64 Z3170 64),Z6979,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u78 Z692 78),Z4686,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1736,(R Z5381 u90 90),Z1736,Z1736⟩,⟨Z2417,Z6298,Z2417,Z2417⟩,⟨Z3445,Z7182,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3721,Z7403,(R u65 Z34 65)⟩,⟨Z879,Z5021,Z879,Z879⟩,⟨Z1974,Z5560,Z1974,Z1974⟩,⟨(R Z2692 u60 60),Z6642,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z303,Z3884,Z7552,Z303⟩,⟨Z1135,Z5137,Z1135,Z1135⟩,⟨Z2151,(R Z5775 u120 120),Z2151,Z2151⟩,⟨Z2865,Z6895,Z2865,Z2865⟩⟩,⟨⟨(R Z541 u76 76),Z4484,Z7784,(R Z541 u76 76)⟩,⟨(R u96 Z1530 96),(R (R Z5281 u87 87) u120 120),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2325,Z6061,Z2325,Z2325⟩,⟨(R (R Z3258 u123 123) u128 128),Z7018,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨Z708,Z4729,Z708,Z708⟩,⟨Z1782,(R (R Z5414 u90 90) u120 120),Z1782,Z1782⟩,⟨(R Z2450 u112 112),Z6354,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3498,Z7205,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3776,Z7431,(R u68 (R u65 Z116 65) 68)⟩,⟨Z940,Z5056,Z940,Z940⟩,⟨Z2010,(R Z5659 u120 120),Z2010,Z2010⟩,⟨(R u117 Z2738 117),Z6722,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4156,Z7600,(R u4 Z346 4)⟩,⟨(R u96 Z1222 96),Z5167,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2186 u122 122),Z5816,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z2927 57),Z6922,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z621 u14 14),Z4546,Z7834,(R Z621 u14 14)⟩,⟨Z1571,(R (R Z5313 u90 90) u91 91),Z1571,Z1571⟩,⟨(R u48 Z2359 48),Z6122,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3339,Z7072,Z3339,Z3339⟩⟩,⟨⟨Z725,Z4920,Z725,Z725⟩,⟨(R u4 Z1827 4),(R Z5453 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u64 (R u48 Z2468 48) 64),Z6430,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩,⟨Z3563,Z7251,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z175,Z3805,Z7462,Z175⟩,⟨(R u53 Z1032 53),(R Z5078 u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u48 Z2035 48),(R Z5694 u120 120),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u53 Z2755 53),Z6777,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z387,(R Z4293 u90 90),Z7656,Z387⟩,⟨(R Z1312 u28 28),(R (R Z5198 u87 87) u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2216,Z5862,Z2216,Z2216⟩,⟨(R u57 Z3012 57),Z6947,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z644,Z4614,Z644,Z644⟩,⟨(R u96 (R u92 Z1649 92) 96),(R Z5339 u90 90),(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,⟨Z2401,Z6194,Z2401,Z2401⟩,⟨Z3385,Z7139,Z3385,Z3385⟩⟩,⟨⟨Z744,(R Z4946 u90 90),Z744,Z744⟩,⟨(R u117 Z1903 117),(R (R Z5499 u91 91) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2573,Z6484,Z2573,Z2573⟩,⟨Z3620,Z7283,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,Z7341,(R u65 Z22 65)⟩,⟨Z811,Z4996,Z811,Z811⟩,⟨Z1957,Z5543,Z1957,Z1957⟩,⟨(R Z2660 u123 123),Z6578,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u78 Z263 78),Z3868,Z7510,(R u78 Z263 78)⟩,⟨Z1101,Z5109,Z1101,Z1101⟩,⟨(R u121 Z2117 121),(R Z5748 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u53 Z2810 53),Z6839,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z466 u14 14),Z4388,Z7755,(R Z466 u14 14)⟩,⟨Z1495,(R (R Z5254 u87 87) u120 120),Z1495,Z1495⟩,⟨Z2295,Z6010,Z2295,Z2295⟩,⟨(R u64 Z3174 64),Z6995,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4694 u120 120),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1744,(R Z5389 u90 90),Z1744,Z1744⟩,⟨Z2438,Z6310,Z2438,Z2438⟩,⟨Z3464,Z7186,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3726,Z7408,(R u4 (R u1 Z38 1) 4)⟩,⟨Z897,Z5030,Z897,Z897⟩,⟨Z1982,Z5565,Z1982,Z1982⟩,⟨(R u53 Z2723 53),Z6658,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z322,Z4052,Z7558,Z322⟩,⟨Z1150,Z5146,Z1150,Z1150⟩,⟨Z2161,Z5782,Z2161,Z2161⟩,⟨(R u64 Z2877 64),Z6905,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4500 u120 120),Z7792,(R u4 Z548 4)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R (R Z5288 u87 87) u120 120),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2342,Z6077,Z2342,Z2342⟩,⟨(R u64 Z3266 64),Z7024,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z712,(R Z4904 u87 87),Z712,Z712⟩,⟨Z1790,(R Z5423 u91 91),Z1790,Z1790⟩,⟨(R u48 Z2456 48),Z6374,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3527,Z7217,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3786,Z7447,(R u4 Z145 4)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5061 u87 87),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2018,(R Z5668 u120 120),Z2018,Z2018⟩,⟨(R u117 Z2742 117),Z6740,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4188,Z7616,(R u4 Z353 4)⟩,⟨(R u57 Z1242 57),Z5178,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2190,Z5827,Z2190,Z2190⟩,⟨(R u121 Z2942 121),Z6929,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z628 78),Z4560,Z7843,(R u78 Z628 78)⟩,⟨(R u96 Z1583 96),(R (R Z5321 u90 90) u91 91),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2373 u14 14),Z6146,(R Z2373 u14 14),(R Z2373 u14 14)⟩,⟨Z3353,Z7080,Z3353,Z3353⟩⟩,⟨⟨Z731,(R Z4925 u87 87),Z731,Z731⟩,⟨(R u4 Z1834 4),(R Z5471 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u48 Z2472 48),Z6454,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3570,Z7259,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3823,Z7472,(R u1 Z186 1)⟩,⟨(R u53 Z1043 53),(R (R Z5084 u90 90) u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2060,Z5701,Z2060,Z2060⟩,⟨(R u53 Z2759 53),Z6784,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4316 u91 91),Z7663,(R u65 Z415 65)⟩,⟨(R Z1363 u28 28),(R (R Z5207 u87 87) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2222,(R Z5871 u120 120),Z2222,Z2222⟩,⟨(R Z3024 u60 60),Z6957,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u78 Z680 78),Z4632,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1680,(R Z5355 u90 90),Z1680,Z1680⟩,⟨(R u48 Z2405 48),Z6214,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3412,Z7149,Z3412,Z3412⟩⟩,⟨⟨Z748,(R Z4952 u91 91),Z748,Z748⟩,⟨(R u117 Z1913 117),(R Z5508 u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2585,Z6538,Z2585,Z2585⟩,⟨Z3633,Z7290,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,Z7365,(R u65 Z26 65)⟩,⟨(R u65 Z843 65),Z5004,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1964,Z5549,Z1964,Z1964⟩,⟨Z2666,Z6606,Z2666,Z2666⟩⟩,⟨⟨(R u78 Z274 78),Z3876,Z7528,(R u78 Z274 78)⟩,⟨Z1123,Z5127,Z1123,Z1123⟩,⟨(R u121 Z2125 121),Z5755,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2820 53),Z6859,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z499,(R Z4406 u120 120),Z7760,Z499⟩,⟨Z1499,(R Z5263 u87 87),Z1499,Z1499⟩,⟨Z2310,Z6030,Z2310,Z2310⟩,⟨(R (R Z3206 u122 122) u128 128),Z7004,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨(R u78 Z700 78),Z4704,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1761 u100 100),(R Z5395 u90 90),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2442,Z6325,Z2442,Z2442⟩,⟨Z3470,Z7193,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3737,Z7417,(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z916 u84 84) u90 90),Z5042,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1995,Z5576,Z1995,Z1995⟩,⟨(R u53 Z2728 53),Z6682,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z332 u87 87),Z4100,Z7572,(R Z332 u87 87)⟩,⟨Z1155,Z5152,Z1155,Z1155⟩,⟨Z2167,(R Z5792 u120 120),Z2167,Z2167⟩,⟨(R u57 Z2914 57),Z6911,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4510,Z7812,(R u4 Z561 4)⟩,⟨Z1553,(R Z5301 u87 87),Z1553,Z1553⟩,⟨Z2347,Z6086,Z2347,Z2347⟩,⟨Z3317,Z7034,Z3317,Z3317⟩⟩,⟨⟨Z716,Z4910,Z716,Z716⟩,⟨Z1805,(R Z5430 u91 91),Z1805,Z1805⟩,⟨(R u64 (R u48 Z2460 48) 64),Z6390,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩,⟨Z3536,Z7228,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3792,Z7451,(R u4 Z154 4)⟩,⟨(R u4 Z973 4),(R Z5067 u87 87),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2026,(R Z5676 u120 120),Z2026,Z2026⟩,⟨(R u117 Z2747 117),Z6752,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4224 u87 87),Z7630,(R u68 Z367 68)⟩,⟨(R u121 Z1279 121),(R Z5183 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2204,(R Z5833 u120 120),Z2204,Z2204⟩,⟨(R u57 Z2951 57),Z6936,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4574 u120 120),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 (R u92 Z1633 92) 96),(R Z5328 u90 90),(R u96 (R u92 Z1633 92) 96),(R u96 (R u92 Z1633 92) 96)⟩,⟨Z2382,Z6162,Z2382,Z2382⟩,⟨Z3372,Z7108,Z3372,Z3372⟩⟩,⟨⟨Z736,(R (R Z4933 u87 87) u120 120),Z736,Z736⟩,⟨Z1871,(R Z5482 u91 91),Z1871,Z1871⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6462,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3579,Z7263,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3829,Z7477,(R u65 Z213 65)⟩,⟨(R u117 Z1067 117),(R Z5090 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z5713 u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u53 Z2763 53),Z6793,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4354 u91 91) u120 120),Z7670,(R u65 Z424 65)⟩,⟨Z1450,(R (R (R Z5218 u87 87) u91 91) u120 120),Z1450,Z1450⟩,⟨(R Z2236 u123 123),Z5962,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6967,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4644,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u65 Z1700 65),(R Z5365 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u48 Z2409 48),Z6234,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3418,Z7161,Z3418,Z3418⟩⟩,⟨⟨Z752,(R Z4964 u91 91),Z752,Z752⟩,⟨Z1929,Z5526,Z1929,Z1929⟩,⟨(R Z2608 u122 122),Z6546,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3644,Z7301,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3715,Z7386,(R u65 Z30 65)⟩,⟨(R u65 Z854 65),Z5015,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1969,Z5554,Z1969,Z1969⟩,⟨Z2678,Z6622,Z2678,Z2678⟩⟩,⟨⟨Z290,Z3880,Z7540,Z290⟩,⟨Z1127,Z5132,Z1127,Z1127⟩,⟨Z2136,Z5763,Z2136,Z2136⟩,⟨(R u117 Z2844 117),Z6884,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z515,Z4415,Z7776,Z515⟩,⟨Z1509,(R Z5269 u87 87),Z1509,Z1509⟩,⟨Z2320,Z6046,Z2320,Z2320⟩,⟨Z3211,Z7009,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z704 78),(R Z4715 u120 120),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1770,(R Z5407 u90 90),Z1770,Z1770⟩,⟨Z2446,Z6336,Z2446,Z2446⟩,⟨Z3486,Z7199,Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3749,Z7425,(R u4 (R u1 Z90 1) 4)⟩,⟨Z926,(R Z5047 u120 120),Z926,Z926⟩,⟨Z2003,(R Z5582 u120 120),Z2003,Z2003⟩,⟨(R u53 Z2733 53),Z6702,(R u53 Z2733 53),(R u53 Z2733 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4114,Z7591,(R u4 Z339 4)⟩,⟨Z1195,Z5157,Z1195,Z1195⟩,⟨Z2177,(R Z5807 u120 120),Z2177,Z2177⟩,⟨(R u57 Z2920 57),Z6915,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z614,Z4524,Z7821,Z614⟩,⟨Z1567,(R Z5306 u87 87),Z1567,Z1567⟩,⟨(R u48 Z2351 48),Z6106,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3325,Z7047,Z3325,Z3325⟩⟩,⟨⟨Z720,Z4915,Z720,Z720⟩,⟨(R Z1815 u100 100),(R Z5448 u91 91),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u64 (R u48 Z2464 48) 64),Z6409,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩,⟨Z3542,Z7234,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3799,Z7457,(R u4 Z158 4)⟩,⟨(R u4 Z986 4),(R (R Z5073 u90 90) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2030,(R Z5683 u120 120),Z2030,Z2030⟩,⟨(R u117 Z2751 117),Z6760,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4248 u87 87),Z7647,(R u68 Z377 68)⟩,⟨Z1305,(R Z5189 u120 120),Z1305,Z1305⟩,⟨Z2210,Z5855,Z2210,Z2210⟩,⟨(R u57 Z2955 57),Z6941,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z638,Z4587,Z638,Z638⟩,⟨(R u96 (R u92 Z1638 92) 96),(R Z5332 u90 90),(R u96 (R u92 Z1638 92) 96),(R u96 (R u92 Z1638 92) 96)⟩,⟨(R u78 Z2392 78),Z6178,(R u78 Z2392 78),(R u78 Z2392 78)⟩,⟨Z3378,Z7114,Z3378,Z3378⟩⟩,⟨⟨Z740,(R Z4938 u90 90),Z740,Z740⟩,⟨(R u53 Z1885 53),(R Z5494 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6471,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3594,Z7278,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z225,Z3837,Z7486,Z225⟩,⟨Z1082,(R Z5096 u91 91),Z1082,Z1082⟩,⟨(R u57 Z2089 57),Z5723,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2787 117),Z6812,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4364 u91 91),Z7682,(R u65 Z431 65)⟩,⟨Z1471,(R Z5225 u87 87),Z1471,Z1471⟩,⟨(R Z2241 u123 123),Z5978,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6974,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z688 78),Z4674,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1723,(R Z5376 u90 90),Z1723,Z1723⟩,⟨Z2413,Z6270,Z2413,Z2413⟩,⟨Z3425,Z7174,Z3425,Z3425⟩⟩,⟨⟨Z756,Z4971,Z756,Z756⟩,⟨Z1939,Z5531,Z1939,Z1939⟩,⟨Z2621,Z6554,Z2621,Z2621⟩,⟨Z3671,Z7305,Z3671,Z3671⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35062 ok35062)
