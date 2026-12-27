import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s23314 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 117656670355510) (lf 90117) (lf 90117)) (node (lf 1400997) (lf 123151745499188) (lf 1400997) (lf 1400997)) (node (lf 1098999269854691524) (lf 1022431476434206768) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7986798647) (lf 8560145018799807512602) (lf 7986798647) (lf 7986798647))) (node (node (lf 2885787659) (lf 1117010363385823237) (lf 2885787659) (lf 2885787659)) (node (lf 31339772698647) (lf 1117004865827602490) (lf 31339772698647) (lf 31339772698647)) (node (lf 140202833862871) (lf 7305631306099873546252) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162383) (lf 108862791794726) (lf 3162383) (lf 3162383))) (node (node (lf 1237015) (lf 3892740124) (lf 1237015) (lf 1237015)) (node (lf 98531217821732469624815622) (lf 1117024657037197402) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500754985) (lf 101164599672846) (lf 66527500754985) (lf 66527500754985)) (lf 3539287)) (node (node (lf 1318945) (lf 136347764326428) (lf 1318945) (lf 1318945)) (node (lf 16040845521) (lf 1044959918052671508) (lf 16040845521) (lf 16040845521)) (node (lf 16175194287) (lf 84672461881366) (lf 16175194287) (lf 16175194287)) (lf 139647037456389))) (node (node (node (lf 1335431) (lf 8321941509) (lf 1335431) (lf 1335431)) (node (lf 91277957943850287122137102) (lf 112155286782006) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 135804653084887) (lf 124809469542470) (lf 135804653084887) (lf 135804653084887)) (node (lf 136905641107641) (lf 6494001599448057430048) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 13758505101) (lf 1026943867054456837) (lf 13758505101) (lf 13758505101)) (node (lf 136351858360472) (lf 139646433181754) (lf 136351858360472) (lf 136351858360472)) (node (lf 123710025113761) (lf 990899679556829196) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244321) (lf 108863999754296) (lf 3244321) (lf 3244321))) (node (node (lf 3825410069) (lf 8321941532) (lf 3825410069) (lf 3825410069)) (node (lf 7047159881) (lf 9372026979807314968678) (lf 7047159881) (lf 7047159881)) (node (lf 9150666052579047833768) (lf 7010438369321756573716) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3490145)) (node (node (lf 1351717) (lf 1144009971319881774) (lf 1351717) (lf 1351717)) (node (lf 62128917192781) (lf 1022405086678351898) (lf 62128917192781) (lf 62128917192781)) (node (lf 1085498367919587504) (lf 91269531746326) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 8926494748))) (node (node (node (lf 122887) (lf 131950321729594) (lf 122887) (lf 122887)) (node (lf 62125695688745) (lf 1035945568885194806) (lf 62125695688745) (lf 62125695688745)) (node (lf 66526963769431) (lf 1859804) (lf 66526963769431) (lf 66526963769431)) (node (lf 208915598884972) (lf 999903581618815008) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 3288604689) (lf 1144039658738401380) (lf 3288604689) (lf 3288604689)) (node (lf 8523341871) (lf 963882476483821644) (lf 8523341871) (lf 8523341871)) (node (lf 1859747) (lf 7010438366023221690382) (lf 1859747) (lf 1859747)) (node (lf 3506487) (lf 127556503011396) (lf 3506487) (lf 3506487))) (node (node (lf 3959660571) (lf 1117004865827602460) (lf 3959660571) (lf 3959660571)) (node (lf 13758980235) (lf 138003474382860) (lf 13758980235) (lf 13758980235)) (node (lf 1941675) (lf 87970862596116) (lf 1941675) (lf 1941675)) (lf 3375473)) (node (node (lf 1035923583015338118) (lf 963865986091106350) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16174948497) (lf 1022413883174158368) (lf 16174948497) (lf 16174948497)) (node (lf 2007251) (lf 14765178902) (lf 2007251) (lf 2007251)) (lf 1116988373152940037))) (node (node (node (lf 1253511) (lf 1080976069681348684) (lf 1253511) (lf 1253511)) (node (lf 16174686353) (lf 125352647884854) (lf 16174686353) (lf 16174686353)) (node (lf 15101272265) (lf 990873291277369356) (lf 15101272265) (lf 15101272265)) (node (lf 3227907) (lf 14765260832) (lf 3227907) (lf 3227907))) (node (node (lf 10134659219) (lf 1144050653720461432) (lf 10134659219) (lf 10134659219)) (node (lf 13624729795) (lf 1026938369496268886) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798886) (lf 84671925010446) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342661)) (node (node (lf 1279039888305635340) (lf 1035951066443415580) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 121510062301325) (lf 138003608616974) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389501005) (lf 7305793440084505690132) (lf 8389501005) (lf 8389501005)) (lf 3375485)) (node (node (lf 12416524453) (lf 125351036895284) (lf 12416524453) (lf 12416524453)) (node (lf 14430134467) (lf 1022424878559035428) (lf 14430134467) (lf 14430134467)) (node (lf 8121131061) (lf 6789149501329412243482) (lf 8121131061) (lf 8121131061)) (lf 125351036878853)))) (node (node (node (node (lf 155655) (lf 123154362794038) (lf 155655) (lf 155655)) (node (lf 1450125) (lf 1117015860944044084) (lf 1450125) (lf 1450125)) (node (lf 1098999269451923604) (lf 1022421581366280248) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712130775) (lf 999913476820959258) (lf 16712130775) (lf 16712130775))) (node (node (lf 11476770955) (lf 125351037190149) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730989123407855638) (lf 1026938369496236090) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843297) (lf 999887087601975308) (lf 1843297) (lf 1843297)) (node (lf 3293461) (lf 127554489745446) (lf 3293461) (lf 3293461))) (node (node (lf 5838921751) (lf 126450682724380) (lf 5838921751) (lf 5838921751)) (node (lf 15503909063) (lf 1144050653250650202) (lf 15503909063) (lf 15503909063)) (node (lf 136904835916005) (lf 104463134605326) (lf 136904835916005) (lf 136904835916005)) (lf 3277145)) (node (node (lf 6509830161) (lf 1080959575597154350) (lf 6509830161) (lf 6509830161)) (node (lf 14966939791) (lf 1130488178931875862) (lf 14966939791) (lf 14966939791)) (node (lf 2089199) (lf 7231844335302459260950) (lf 2089199) (lf 2089199)) (lf 3489890309))) (node (node (node (lf 1335443) (lf 112155286781957) (lf 1335443) (lf 1335443)) (node (lf 97318524477583) (lf 125351036928054) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609976631447) (lf 1022435876628267088) (lf 122609976631447) (lf 122609976631447)) (node (lf 1121531563521802424) (lf 7010555469509138186272) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 9961448974183116652550) (lf 123153624596485) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11585104749883086422042) (lf 1144037459110920250) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123709622460577) (lf 14765096972) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309863) (lf 127555697705016) (lf 3309863) (lf 3309863))) (node (node (lf 5973155865) (lf 6040272924) (lf 5973155865) (lf 5973155865)) (node (lf 15638012103) (lf 1144046255204171888) (lf 15638012103) (lf 15638012103)) (node (lf 893003) (lf 6493947549655459119124) (lf 893003) (lf 893003)) (lf 3457381)) (node (node (lf 15369281699) (lf 1008901980485533742) (lf 15369281699) (lf 15369281699)) (node (lf 62128917192721) (lf 1022425977399590938) (lf 62128917192721) (lf 62128917192721)) (node (lf 1085497268139327664) (lf 7969822184643240591382) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 95666437521454))) (node (node (node (lf 1171591) (lf 139646432919557) (lf 1171591) (lf 1171591)) (node (lf 1369155862660448272) (lf 123151745499190) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 12691900403601495359512) (lf 2056414) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14093884496544902529086) (lf 990899680899006496) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805715087) (lf 1117019160351539302) (lf 10805715087) (lf 10805715087)) (node (lf 1564849) (lf 9150548943038434689100) (lf 1564849) (lf 1564849)) (node (lf 107598678076773038304280612) (lf 999881590177972238) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309881) (lf 127556637229126) (lf 3309881) (lf 3309881))) (node (node (lf 3959644171) (lf 1008923970718318620) (lf 3959644171) (lf 3959644171)) (node (lf 44535388872717) (lf 15234859020) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958059) (lf 7010510426915794632724) (lf 1958059) (lf 1958059)) (lf 3359091)) (node (node (lf 3825541159) (lf 1144009971320176686) (lf 3825541159) (lf 3825541159)) (node (lf 132506252353737) (lf 1022431475360464928) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023635) (lf 6493974574551758274586) (lf 2023635) (lf 2023635)) (lf 1144009971790233646))) (node (node (node (lf 1253509) (lf 112159112527948) (lf 1253509) (lf 1253509)) (node (lf 3959873587) (lf 126452159529014) (lf 3959873587) (lf 3959873587)) (node (lf 16711884953) (lf 999881590043754508) (lf 16711884953) (lf 16711884953)) (node (lf 3383707) (lf 96768029491236) (lf 3383707) (lf 3383707))) (node (node (lf 10403111059) (lf 95661135872028) (lf 10403111059) (lf 10403111059)) (node (lf 11953940561512800755716) (lf 8486529212276024311894) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 135805189808295) (lf 7674566188674247294990) (lf 135805189808295) (lf 135805189808295)) (lf 3260743)) (node (node (lf 4228128795) (lf 1144037459110920220) (lf 4228128795) (lf 4228128795)) (node (lf 8707854109071898132676) (lf 16845488142) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676941) (lf 14765162516) (lf 15906676941) (lf 15906676941)) (lf 3473789)) (node (node (lf 15637881001) (lf 139646432886836) (lf 15637881001) (lf 15637881001)) (node (lf 14832787653) (lf 124809469263908) (lf 14832787653) (lf 14832787653)) (node (lf 16712114405) (lf 999895884634652698) (lf 16712114405) (lf 16712114405)) (lf 131950321729588)))) (node (node (node (node (lf 548875) (lf 126452897726518) (lf 548875) (lf 548875)) (node (lf 15906152589) (lf 1117018059967332404) (lf 15906152589) (lf 15906152589)) (node (lf 47834326425623) (lf 1044959920468590648) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 122060555894810) (lf 2039929) (lf 2039929))) (node (node (lf 13624270987) (lf 131948912263173) (lf 13624270987) (lf 13624270987)) (node (lf 66524279136297) (lf 117656066375738) (lf 66524279136297) (lf 66524279136297)) (node (lf 193520556703776) (lf 7010555458514021908492) (lf 193520556703776) (lf 193520556703776)) (node (lf 3440925) (lf 107763951239216) (lf 3440925) (lf 3440925))) (node (node (lf 117657945956486) (lf 139646432870428) (lf 117657945956486) (lf 117657945956486)) (node (lf 5436416071) (lf 9372026976508780085344) (lf 5436416071) (lf 5436416071)) (node (lf 136904835899593) (lf 118756785979406) (lf 136904835899593) (lf 136904835899593)) (lf 3440987)) (node (node (lf 123156108083344) (lf 963865983540707374) (lf 123156108083344) (lf 123156108083344)) (node (lf 1071978771065159878) (lf 1022418280549646358) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 62129454063665) (lf 999887088273063958) (lf 62129454063665) (lf 62129454063665)) (lf 123154228576284))) (node (node (node (lf 106501) (lf 117653516009479) (lf 106501) (lf 106501)) (node (lf 105015105904783) (lf 963882476215304246) (lf 105015105904783) (lf 105015105904783)) (node (lf 135804116066455) (lf 15235416144) (lf 135804116066455) (lf 135804116066455)) (node (lf 1024123) (lf 96767761055776) (lf 1024123) (lf 1024123))) (node (node (lf 1187857) (lf 1080989263820882020) (lf 1187857) (lf 1187857)) (node (lf 4228341815) (lf 1080990361923141690) (lf 4228341815) (lf 4228341815)) (node (lf 1013431976714698912) (lf 5682263785514463297550) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3309873) (lf 14765506622) (lf 3309873) (lf 3309873))) (node (node (lf 14563877015) (lf 131948912001052) (lf 14563877015) (lf 14563877015)) (node (lf 14564335817) (lf 1022401787203895308) (lf 14564335817) (lf 14564335817)) (node (lf 811083) (lf 6493974571253223391252) (lf 811083) (lf 811083)) (lf 3408231)) (node (node (lf 30239321546787) (lf 95665833590830) (lf 30239321546787) (lf 30239321546787)) (node (lf 12396716473473078722576) (lf 124809334964250) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 974931) (lf 990896381692985366) (lf 974931) (lf 974931)) (lf 918829990421299246))) (node (node (node (lf 204807) (lf 963882479369502796) (lf 204807) (lf 204807)) (node (lf 11879702697) (lf 136347495645238) (lf 11879702697) (lf 11879702697)) (node (lf 14564384969) (lf 5903597691702104670220) (lf 14564384969) (lf 14564384969)) (node (lf 140204310388959) (lf 108862389141536) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 11879456909) (lf 1144040757645852677) (lf 11879456909) (lf 11879456909)) (node (lf 12819243169) (lf 1035940071327088716) (lf 12819243169) (lf 12819243169)) (node (lf 9003074085041039229124) (lf 6493947546356924235790) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3473723) (lf 14899871824) (lf 3473723) (lf 3473723))) (node (node (lf 10403070090) (lf 117656066375708) (lf 10403070090) (lf 10403070090)) (node (lf 12249124496039062568972) (lf 1022401787338113038) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056363) (lf 7010591491709087449108) (lf 2056363) (lf 2056363)) (lf 3252619)) (node (node (lf 7046766629) (lf 1035923580129165358) (lf 7046766629) (lf 7046766629)) (node (lf 6107619411) (lf 124809469231136) (lf 6107619411) (lf 6107619411)) (node (lf 2056371) (lf 7305631313796454940698) (lf 2056371) (lf 2056371)) (lf 8925954100))) (node (node (node (lf 1384593) (lf 117653784674309) (lf 1384593) (lf 1384593)) (node (lf 31339638464533) (lf 136347764326454) (lf 31339638464533) (lf 31339638464533)) (node (lf 1558312547387064394) (lf 7305604284502109274124) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3260681) (lf 14899511332) (lf 3260681) (lf 3260681))) (node (node (lf 1220629) (lf 1008901980485435420) (lf 1220629) (lf 1220629)) (node (lf 125907840344261) (lf 1080981566635507798) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870067985174806694) (lf 87970459942926) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490125)) (node (node (lf 1812127759) (lf 1144039658134208540) (lf 1812127759) (lf 1812127759)) (node (lf 8707854107422429315212) (lf 1022407285298987028) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523751535) (lf 6493947550754970746902) (lf 8523751535) (lf 8523751535)) (lf 3383707)) (node (node (lf 3959808043) (lf 126450682773556) (lf 3959808043) (lf 3959808043)) (node (lf 14832836757) (lf 1022424878693253158) (lf 14832836757) (lf 14832836757)) (node (lf 8523817079) (lf 999900282681229338) (lf 8523817079) (lf 8523817079)) (lf 8321925125)))) (node (node (node (node (lf 1204357) (lf 131950455947318) (lf 1204357) (lf 1204357)) (node (lf 34637904994343) (lf 1117024657037197364) (lf 34637904994343) (lf 34637904994343)) (node (lf 12618104419557713690646) (lf 1022425980218163268) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 13872496543863466033208) (lf 6125057710773940551712) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 81000833945388945089052676) (lf 8322236421) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11511308765289750265880) (lf 126450683035706) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123710025212113) (lf 7674701295563557027852) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408159) (lf 14765391920) (lf 3408159) (lf 3408159))) (node (node (lf 2214797335) (lf 123151745204252) (lf 2214797335) (lf 2214797335)) (node (lf 5973286981) (lf 9372026978707803340900) (lf 5973286981) (lf 5973286981)) (node (lf 9150666052579048063176) (lf 127552879132686) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3318163)) (node (node (lf 12013838499) (lf 1035923578652377134) (lf 12013838499) (lf 12013838499)) (node (lf 1071978771065127054) (lf 1044959918186889238) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 132507192074449) (lf 6494001593950499291158) (lf 132507192074449) (lf 132507192074449)) (lf 131950321729564))) (node (node (node (lf 1155205) (lf 125351036928005) (lf 1155205) (lf 1155205)) (node (lf 8781442908838841073806) (lf 1117004865827602486) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9076770979996205891734) (lf 1044959922616074328) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089211) (lf 101165807632416) (lf 2089211) (lf 2089211))) (node (node (lf 5435957263) (lf 125352647884805) (lf 5435957263) (lf 5435957263)) (node (lf 8523341883) (lf 131949717749818) (lf 8523341883) (lf 8523341883)) (node (lf 843875) (lf 7010429358823966933006) (lf 843875) (lf 843875)) (node (lf 3522869) (lf 8560226106682844512324) (lf 3522869) (lf 3522869))) (node (node (lf 12416458905) (lf 963882476215304220) (lf 12416458905) (lf 12416458905)) (node (lf 6107537483) (lf 1022425976460066828) (lf 6107537483) (lf 6107537483)) (node (lf 1958125) (lf 7305631310497920057364) (lf 1958125) (lf 1958125)) (lf 3260777)) (node (node (lf 783718705347707014) (lf 8412634127599762243630) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14027432081) (lf 15234973722) (lf 14027432081) (lf 14027432081)) (node (lf 111830139851395718072385586) (lf 108861718052886) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1026916381478387758))) (node (node (node (lf 598033) (lf 1026932874152804428) (lf 598033) (lf 598033)) (node (lf 1450129) (lf 1144037459110920246) (lf 1450129) (lf 1450129)) (node (lf 136904298930391) (lf 5903624713299868942348) (lf 136904298930391) (lf 136904298930391)) (node (lf 1148555360443678910) (lf 8560226086891635212320) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14027202705) (lf 1144046255204073477) (lf 14027202705) (lf 14027202705)) (node (lf 12416589985) (lf 1035940072803582028) (lf 12416589985) (lf 12416589985)) (node (lf 9003074083391570215076) (lf 7969687072256372719630) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3547567) (lf 127557845188696) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236557) (lf 136347495645212) (lf 18143888236557) (lf 18143888236557)) (node (lf 121509793849485) (lf 1022425976594284558) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389533805) (lf 7969849205141493235732) (lf 8389533805) (lf 8389533805)) (lf 3449251)) (node (node (lf 11342766245) (lf 1116988373421981742) (lf 11342766245) (lf 11342766245)) (node (lf 6107586579) (lf 16845635616) (lf 6107586579) (lf 6107586579)) (node (lf 9224480056518695862450) (lf 999887088541499418) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 6040223749))) (node (node (node (lf 1646761) (lf 1026938371710943318) (lf 1646761) (lf 1646761)) (node (lf 93091568007182266614972436) (lf 112156226453562) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12765696388194831515674) (lf 6493974566855176880140) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195149) (lf 7305739406784581795878) (lf 3195149) (lf 3195149))) (node (node (lf 10182836929063844724740) (lf 1116988373152940060) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 56630687899719) (lf 1117015860944044122) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642343) (lf 91268994875406) (lf 66528037642343) (lf 66528037642343)) (lf 3408215)) (node (node (lf 1288063580436119574) (lf 1144040757645852700) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 14027415695) (lf 1022435872601735188) (lf 14027415695) (lf 14027415695)) (node (lf 8523735087) (lf 7969687076654419230742) (lf 8523735087) (lf 8523735087)) (lf 3506559)) (node (node (lf 1400995) (lf 139646432919604) (lf 1400995) (lf 1400995)) (node (lf 16443482309) (lf 1044959919260631078) (lf 16443482309) (lf 16443482309)) (node (lf 8523800679) (lf 7674701303260138422298) (lf 8523800679) (lf 8523800679)) (lf 8925954102))))) (node (node (node (node (node (lf 155653) (lf 6040240133) (lf 155653) (lf 155653)) (node (lf 11476967565) (lf 131948912263220) (lf 11476967565) (lf 11476967565)) (node (lf 990910679371776148) (lf 124809469362224) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 7986667575) (lf 104463939911706) (lf 7986667575) (lf 7986667575))) (node (node (lf 5033271307) (lf 1117010364258517078) (lf 5033271307) (lf 5033271307)) (node (lf 34638307680279) (lf 112158508154938) (lf 34638307680279) (lf 34638307680279)) (node (lf 17114603743) (lf 7674566187574735667212) (lf 17114603743) (lf 17114603743)) (node (lf 3195157) (lf 114360350015526) (lf 3195157) (lf 3195157))) (node (node (lf 3691192343) (lf 117653515960348) (lf 3691192343) (lf 3691192343)) (node (lf 12027736550504451858438) (lf 131949717749850) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 66528037642341) (lf 7969849201842958352398) (lf 66528037642341) (lf 66528037642341)) (lf 3178841)) (node (node (lf 2214830105) (lf 1144050653250650140) (lf 2214830105) (lf 2214830105)) (node (lf 14966988943) (lf 15234924564) (lf 14966988943) (lf 14966988943)) (node (lf 17114718439) (lf 6493974572352735019030) (lf 17114718439) (lf 17114718439)) (lf 95660598853637))) (node (node (node (lf 1204363) (lf 8926494774) (lf 1204363) (lf 1204363)) (node (lf 91277957943849737030778894) (lf 117653516009526) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122610110881943) (lf 1044959921408114758) (lf 122610110881943) (lf 122610110881943)) (node (lf 136904835801273) (lf 6789149504627947126816) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 918813498284261508) (lf 1026943869269082208) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11585104751532957909034) (lf 1080987063388209210) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123709890961617) (lf 990900779068473356) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227941) (lf 114361557975096) (lf 3227941) (lf 3227941))) (node (node (lf 5972893717) (lf 139646432886812) (lf 5972893717) (lf 5972893717)) (node (lf 13490512069) (lf 1117019159747559526) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052578913616040) (lf 7969669061156398088212) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3514795)) (node (node (lf 55528894308389) (lf 918829986595946542) (lf 55528894308389) (lf 55528894308389)) (node (lf 53331750395921) (lf 1130491477735243802) (lf 53331750395921) (lf 53331750395921)) (node (lf 8892402629997261095088) (lf 7010555464011580047382) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 8321728519))) (node (node (node (lf 188423) (lf 136348368306234) (lf 188423) (lf 188423)) (node (lf 62125695688721) (lf 1080981565829988406) (lf 62125695688721) (lf 62125695688721)) (node (lf 66526963769417) (lf 2056412) (lf 66526963769417) (lf 66526963769417)) (node (lf 1711436586065756268) (lf 104464342564896) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5436088337) (lf 1080990361923141637) (lf 5436088337) (lf 5436088337)) (node (lf 17114325167) (lf 8265105227498765598796) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 7231799294908138962958) (lf 1876069) (lf 1876069)) (node (lf 3522871) (lf 114362497499206) (lf 3522871) (lf 3522871))) (node (node (lf 6107144219) (lf 112158508154908) (lf 6107144219) (lf 6107144219)) (node (lf 1663171) (lf 124809469067276) (lf 1663171) (lf 1663171)) (node (lf 1958115) (lf 7231862348601457147924) (lf 1958115) (lf 1958115)) (lf 3408241)) (node (node (lf 1384489) (lf 1026916379263713326) (lf 1384489) (lf 1384489)) (node (lf 132505178579145) (lf 1022418281220735008) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007219) (lf 1044957169407819798) (lf 2007219) (lf 2007219)) (lf 1116988374025961518))) (node (node (node (lf 1384583) (lf 1117004865827602437) (lf 1384583) (lf 1384583)) (node (lf 1466419) (lf 1144039658134208566) (lf 1466419) (lf 1466419)) (node (lf 16711950553) (lf 81373255860236) (lf 16711950553) (lf 16711950553)) (node (lf 3293443) (lf 1044957170078908448) (lf 3293443) (lf 3293443))) (node (node (lf 10403094675) (lf 139646433460229) (lf 10403094675) (lf 10403094675)) (node (lf 8338874188302428700867) (lf 1080981565830021206) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563297027211302) (lf 6493974567954688507918) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3162439)) (node (node (lf 1279038238836817932) (lf 1080987063388209180) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 130306155323533) (lf 9530269710) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177957) (lf 8560172037099036901396) (lf 16175177957) (lf 16175177957)) (lf 3391869)) (node (node (lf 15637749925) (lf 131948911968308) (lf 15637749925) (lf 15637749925)) (node (lf 14430134419) (lf 1022425978070679588) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 7010510430214329516058) (lf 8389566565) (lf 8389566565)) (lf 125353251864628)))) (node (node (node (node (lf 548871) (lf 125351036895237) (lf 548871) (lf 548871)) (node (lf 1941681) (lf 123153624596532) (lf 1941681) (lf 1941681)) (node (lf 1098999269854576788) (lf 1022425979412856888) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 17114783975) (lf 114359544709146) (lf 17114783975) (lf 17114783975))) (node (node (lf 13624254603) (lf 125353251864666) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730988573316399126) (lf 1035945568885194810) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287299617) (lf 87970325725196) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277079) (lf 8560118009296671146032) (lf 3277079) (lf 3277079))) (node (node (lf 84023517546404981246148614) (lf 131948911951900) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8486466154191170060422) (lf 139646433460314) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803303) (lf 107761669537806) (lf 136905372803303) (lf 136905372803303)) (lf 3342681)) (node (node (lf 10625756950164750401552) (lf 1116988373152989230) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 16040845511) (lf 1022405086409916438) (lf 16040845511) (lf 16040845511)) (node (lf 17114718383) (lf 7674566193072293806102) (lf 17114718383) (lf 17114718383)) (lf 3892543493))) (node (node (node (lf 1597587) (lf 112159112134714) (lf 1597587) (lf 1597587)) (node (lf 105015240155279) (lf 131948912001078) (lf 105015240155279) (lf 105015240155279)) (node (lf 118211661586583) (lf 124809335406672) (lf 118211661586583) (lf 118211661586583)) (node (lf 9187586568371679461560) (lf 7674638256163890004000) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 11745239183) (lf 123154228805728) (lf 11745239183) (lf 11745239183)) (node (lf 94905178124557991190806554) (lf 1080989262411497530) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1013431976714764496) (lf 14899314700) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3457327) (lf 108864402407486) (lf 3457327) (lf 3457327))) (node (node (lf 10268893333) (lf 123151745237020) (lf 10268893333) (lf 10268893333)) (node (lf 14027399365) (lf 1022395190134030348) (lf 14027399365) (lf 14027399365)) (node (lf 892971) (lf 7010456383720266088468) (lf 892971) (lf 892971)) (lf 3506533)) (node (node (lf 15369314469) (lf 1026916379263451182) (lf 15369314469) (lf 15369314469)) (node (lf 12396716473473078755400) (lf 1022431474957811738) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 974965) (lf 101165136543766) (lf 974965) (lf 974965)) (lf 95666437537838))) (node (node (node (lf 1237127) (lf 139646903238714) (lf 1237127) (lf 1237127)) (node (lf 1450159) (lf 125351037190198) (lf 1450159) (lf 1450159)) (node (lf 103972048137830297584074776) (lf 15571116136) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1720444884832141374) (lf 999906880153747488) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 11879456911) (lf 1117019159478976519) (lf 11879456911) (lf 11879456911)) (node (lf 1564833) (lf 963882478765523020) (lf 1564833) (lf 1564833)) (node (lf 107598382910851810972958756) (lf 82472901722126) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3359035) (lf 8560262142076933308496) (lf 3359035) (lf 3359035))) (node (node (lf 6107127819) (lf 1026938369496236060) (lf 6107127819) (lf 6107127819)) (node (lf 12249124497688531386436) (lf 1022398488803180558) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1859787) (lf 7231871355800711905300) (lf 1859787) (lf 1859787)) (lf 3391859)) (node (node (lf 7046766631) (lf 8855446057362144362542) (lf 7046766631) (lf 7046766631)) (node (lf 132506252353681) (lf 1022435873407041568) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023603) (lf 6789122479731647971354) (lf 2023603) (lf 2023603)) (lf 3624304645))) (node (node (node (lf 1384581) (lf 112158508154887) (lf 1384581) (lf 1384581)) (node (lf 3959840803) (lf 1117024657037197366) (lf 3959840803) (lf 3959840803)) (node (lf 136904298930377) (lf 82472767504396) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178761) (lf 104464611000356) (lf 3178761) (lf 3178761))) (node (node (lf 12013723795) (lf 95661404307484) (lf 12013723795) (lf 12013723795)) (node (lf 13758931139) (lf 8855473100950141190230) (lf 13758931139) (lf 13758931139)) (node (lf 9076870068535266394310) (lf 7969714093854136991758) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342663)) (node (node (lf 2214780943) (lf 1035953265466703900) (lf 2214780943) (lf 2214780943)) (node (lf 8117504253868195217548) (lf 1022399588717477908) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941733) (lf 14899380244) (lf 1941733) (lf 1941733)) (lf 3506557)) (node (node (lf 8560118009301034123428) (lf 112155286782004) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14832787605) (lf 1044959919126413348) (lf 14832787605) (lf 14832787605)) (node (lf 2040053) (lf 8560081968405024210970) (lf 2040053) (lf 2040053)) (lf 136347495333893)))) (node (node (node (node (lf 548883) (lf 131948911968261) (lf 548883) (lf 548883)) (node (lf 1941645) (lf 1080990361923141684) (lf 1941645) (lf 1941645)) (node (lf 65426780905495) (lf 15235219512) (lf 65426780905495) (lf 65426780905495)) (node (lf 66527500640313) (lf 14765211674) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7453250302387237781643) (lf 131950321729626) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 66524279136281) (lf 1144031961552699450) (lf 66524279136281) (lf 66524279136281)) (node (lf 1585320401054597152) (lf 7674638245168773726220) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3490077) (lf 108863462883376) (lf 3490077) (lf 3490077))) (node (node (lf 117657878806662) (lf 3892756508) (lf 117657878806662) (lf 117657878806662)) (node (lf 5973286983) (lf 1117015861212676192) (lf 5973286983) (lf 5973286983)) (node (lf 136904835899561) (lf 14765113358) (lf 136904835899561) (lf 136904835899561)) (lf 3473755)) (node (node (lf 2617548835) (lf 95663551856686) (lf 2617548835) (lf 2617548835)) (node (lf 999913480043151502) (lf 1022431474689376278) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 13577312605488510992464) (lf 87970996813846) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 123151744991239))) (node (node (node (lf 172037) (lf 8926216250) (lf 172037) (lf 172037)) (node (lf 105015105872015) (lf 112156226453558) (lf 105015105872015) (lf 105015105872015)) (node (lf 9076798002144061571270) (lf 16846028880) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1040507) (lf 7010591498306157215776) (lf 1040507) (lf 1040507))) (node (node (lf 1140973581) (lf 1117018059967332357) (lf 1140973581) (lf 1140973581)) (node (lf 69823216705591) (lf 126452159529018) (lf 69823216705591) (lf 69823216705591)) (node (lf 1013431976446263456) (lf 5903624714399380570126) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3375413) (lf 14899724350) (lf 3375413) (lf 3375413))) (node (node (lf 10805780629) (lf 136347495383068) (lf 10805780629) (lf 10805780629)) (node (lf 15638077641) (lf 1022405085738827788) (lf 15638077641) (lf 15638077641)) (node (lf 811051) (lf 6789122476433113088020) (lf 811051) (lf 811051)) (lf 3424615)) (node (node (lf 56628003282983) (lf 1144009971319914542) (lf 56628003282983) (lf 56628003282983)) (node (lf 101553901350691461164236816) (lf 138003474497562) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974899) (lf 999903580947726358) (lf 974899) (lf 974899)) (lf 963865986695086126))) (node (node (node (lf 335879) (lf 112156226453509) (lf 335879) (lf 335879)) (node (lf 11879702673) (lf 8322236470) (lf 11879702673) (lf 11879702673)) (node (lf 16711885015) (lf 6493893502061884063756) (lf 16711885015) (lf 16711885015)) (node (lf 140204310257855) (lf 7969930276531855818784) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14026940557) (lf 131949717749765) (lf 14026940557) (lf 14026940557)) (node (lf 1515697) (lf 1080976068271882316) (lf 1515697) (lf 1515697)) (node (lf 9003074085041039229092) (lf 6789095451536813932558) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3506491) (lf 127557308317776) (lf 3506491) (lf 3506491))) (node (node (lf 1269906) (lf 1144031961552699420) (lf 1269906) (lf 1269906)) (node (lf 12249124497688531337228) (lf 1130488178395004942) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 9224444023323630321834) (lf 7969822183543728963604) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3375481)) (node (node (lf 3825606697) (lf 9150666020136072118318) (lf 3825606697) (lf 3825606697)) (node (lf 5839151171) (lf 138003608764448) (lf 5839151171) (lf 5839151171)) (node (lf 1859795) (lf 7674566195271317061658) (lf 1859795) (lf 1859795)) (lf 112155286732805))) (node (node (node (lf 1646737) (lf 117656670388310) (lf 1646737) (lf 1646737)) (node (lf 64325255864341) (lf 1144050653250650166) (lf 64325255864341) (lf 64325255864341)) (node (lf 1558312547387064346) (lf 84671790792716) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3293449) (lf 127554355527716) (lf 3293449) (lf 3293449))) (node (node (lf 29139004497941) (lf 1026916379263352860) (lf 29139004497941) (lf 29139004497941)) (node (lf 15369609413) (lf 9372026971011221946454) (lf 15369609413) (lf 15369609413)) (node (lf 1908841) (lf 6125057700878335901710) (lf 1908841) (lf 1908841)) (lf 3211601)) (node (node (lf 4228079639) (lf 1080990361923141660) (lf 4228079639) (lf 4228079639)) (node (lf 8707854109071898083468) (lf 1022418280415428628) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584210991) (lf 7010456384819777716246) (lf 7584210991) (lf 7584210991)) (lf 3408255)) (node (node (lf 3154468875) (lf 131948912001076) (lf 3154468875) (lf 3154468875)) (node (lf 16443449541) (lf 1022425978204897318) (lf 16443449541) (lf 16443449541)) (node (lf 8121147495) (lf 101165404979226) (lf 8121147495) (lf 8121147495)) (lf 8926494772)))) (node (node (node (node (lf 1335429) (lf 136347495350277) (lf 1335429) (lf 1335429)) (node (lf 26941189316623) (lf 1144046255204073524) (lf 26941189316623) (lf 26941189316623)) (node (lf 12618104419007622332438) (lf 15235317828) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 136905775456441) (lf 6493992592248802672672) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9887797105876965343236) (lf 8926494810) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11511308765289616048152) (lf 131948912263226) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123710025212065) (lf 7969849200743446724620) (lf 123710025212065) (lf 123710025212065)) (node (lf 3490079) (lf 14899609648) (lf 3490079) (lf 3490079))) (node (node (lf 3825410071) (lf 125351036895260) (lf 3825410071) (lf 3825410071)) (node (lf 7047028805) (lf 1117018060235931748) (lf 7047028805) (lf 7047028805)) (node (lf 9150666052579048063144) (lf 5682272796012252938260) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3375457)) (node (node (lf 11476983971) (lf 1080959575597170734) (lf 11476983971) (lf 11476983971)) (node (lf 1071978770662473870) (lf 10067140630) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507057856721) (lf 6789149499130388987926) (lf 132507057856721) (lf 132507057856721)) (lf 136348368306204))) (node (node (node (lf 1220741) (lf 125353251864634) (lf 1220741) (lf 1220741)) (node (lf 8781505959783715651726) (lf 112158508154934) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9076798002144061472918) (lf 15235481688) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1711436586065756268) (lf 7674701306558673305632) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2214731789) (lf 125353252061284) (lf 2214731789) (lf 2214731789)) (node (lf 4228309039) (lf 1144046255204073530) (lf 4228309039) (lf 4228309039)) (node (lf 1876195) (lf 81373390077966) (lf 1876195) (lf 1876195)) (node (lf 3408183) (lf 114362363281476) (lf 3408183) (lf 3408183))) (node (node (lf 14563942553) (lf 112156226453532) (lf 14563942553) (lf 14563942553)) (node (lf 6107521035) (lf 1022431474018287628) (lf 6107521035) (lf 6107521035)) (node (lf 1941731) (lf 7969714097152671875092) (lf 1941731) (lf 1941731)) (lf 3457387)) (node (node (lf 8486285992611741450374) (lf 918829989817319470) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15101206729) (lf 16845586458) (lf 15101206729) (lf 15101206729)) (node (lf 2023669) (lf 990906277297782806) (lf 2023669) (lf 2023669)) (lf 1035923578652311557))) (node (node (node (lf 79791760605869320014184452) (lf 1035940071326973957) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1974449) (lf 1035953265466703926) (lf 1974449) (lf 1974449)) (node (lf 123709622509721) (lf 6051198665889813790732) (lf 123709622509721) (lf 123709622509721)) (node (lf 1148555360443547838) (lf 114359947362336) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1204243) (lf 1144046255673950320) (lf 1204243) (lf 1204243)) (node (lf 104465954111648) (lf 9372026965513663807564) (lf 104465954111648) (lf 104465954111648)) (node (lf 1892455) (lf 990876589946519566) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 1818844) (lf 3195205) (lf 3195205))) (node (node (lf 15944730714125) (lf 8322236444) (lf 15944730714125) (lf 15944730714125)) (node (lf 121510062301381) (lf 1022431474152505358) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194637) (lf 990896381558767636) (lf 7584194637) (lf 7584194637)) (lf 3473785)) (node (node (lf 11879653543) (lf 9372062977818008420398) (lf 11879653543) (lf 11879653543)) (node (lf 1761491) (lf 1022408385884373028) (lf 1761491) (lf 1761491)) (node (lf 2007157) (lf 8560009910810986151962) (lf 2007157) (lf 2007157)) (lf 8926216244))) (node (node (node (lf 7379454317793767374980) (lf 1035945571099918422) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11363716796102272647188) (lf 1008918473160097850) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101305037) (lf 6789122472035066576908) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 7674674288259443916838) (lf 3244301) (lf 3244301))) (node (node (lf 10182836931263069331460) (lf 95665833492508) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 56630687883331) (lf 1080990361923141722) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129454243913) (lf 7010555459613533536270) (lf 62129454243913) (lf 62129454243913)) (lf 3424599)) (node (node (lf 1288063580436119566) (lf 1117024657037197340) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 14966988999) (lf 124809334915092) (lf 14966988999) (lf 14966988999)) (node (lf 16175194343) (lf 990876590483390486) (lf 16175194343) (lf 16175194343)) (lf 3539327)) (node (node (lf 1400971) (lf 963882476215304244) (lf 1400971) (lf 1400971)) (node (lf 14832672917) (lf 15235072038) (lf 14832672917) (lf 14832672917)) (node (lf 8523800663) (lf 7969849208440028119066) (lf 8523800663) (lf 8523800663)) (lf 112155286749189))))) (node (node (node (node (node (lf 548869) (lf 8926216246) (lf 548869) (lf 548869)) (node (lf 1400973) (lf 136347495645236) (lf 1400973) (lf 1400973)) (node (lf 1098999269854691476) (lf 15235153968) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 17114800375) (lf 107762474844186) (lf 17114800375) (lf 17114800375))) (node (node (lf 9597722763) (lf 117656670666838) (lf 9597722763) (lf 9597722763)) (node (lf 34638307581975) (lf 1144026463994478650) (lf 34638307581975) (lf 34638307581975)) (node (lf 17114587351) (lf 7969714092754625363980) (lf 17114587351) (lf 17114587351)) (node (lf 3227925) (lf 118758396592166) (lf 3227925) (lf 3227925))) (node (node (lf 5838675991) (lf 6040223772) (lf 5838675991) (lf 5838675991)) (node (lf 14430052551) (lf 1144046255204073562) (lf 14430052551) (lf 14430052551)) (node (lf 108807751456828358694338600) (lf 990896381156114446) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3211609)) (node (node (lf 2214830097) (lf 139646433460252) (lf 2214830097) (lf 2214830097)) (node (lf 16040730767) (lf 16845537300) (lf 16040730767) (lf 16040730767)) (node (lf 1958119) (lf 6789122477532624715798) (lf 1958119) (lf 1958119)) (lf 95666437472284))) (node (node (node (lf 1335435) (lf 139646432886789) (lf 1335435) (lf 1335435)) (node (lf 105015240155307) (lf 6040272950) (lf 105015240155307) (lf 105015240155307)) (node (lf 119311441649815) (lf 15235334214) (lf 119311441649815) (lf 119311441649815)) (node (lf 1121531563521933528) (lf 990883188224344096) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1171471) (lf 1035951068523839584) (lf 1171471) (lf 1171471)) (node (lf 11585104751532957909018) (lf 1117015860944044090) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123709890961569) (lf 114358605185036) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260709) (lf 118759604551736) (lf 3260709) (lf 3260709))) (node (node (lf 3825475609) (lf 112155286781980) (lf 3825475609) (lf 3825475609)) (node (lf 14027399367) (lf 1117024657305698416) (lf 14027399367) (lf 14027399367)) (node (lf 909421) (lf 82473304375316) (lf 909421) (lf 909421)) (lf 3375461)) (node (node (lf 10773132748219717271556) (lf 963865983540740142) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 62127843418129) (lf 1022418280818081818) (lf 62127843418129) (lf 62127843418129)) (node (lf 1085498367919390896) (lf 8560081966206000955414) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 139646432673797))) (node (node (node (lf 319495) (lf 8321974277) (lf 319495) (lf 319495)) (node (lf 1369121227842846736) (lf 1117010363385823286) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 66526963769369) (lf 127558584352872) (lf 66526963769369) (lf 66526963769369)) (node (lf 2089087) (lf 7674728328156437577760) (lf 2089087) (lf 2089087))) (node (node (lf 5436219409) (lf 1080990363332509798) (lf 5436219409) (lf 5436219409)) (node (lf 17047216302) (lf 8486466156383682871372) (lf 17047216302) (lf 17047216302)) (node (lf 57731139018789) (lf 7305586271203111387150) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211577) (lf 118760544075846) (lf 3211577) (lf 3211577))) (node (node (lf 50031738724379) (lf 1144026463994478620) (lf 50031738724379) (lf 50031738724379)) (node (lf 1663115) (lf 138003608600588) (lf 1663115) (lf 1663115)) (node (lf 2056431) (lf 990882087907393556) (lf 2056431) (lf 2056431)) (lf 3457393)) (node (node (lf 2751782949) (lf 1080959575597465646) (lf 2751782949) (lf 2751782949)) (node (lf 132506252353741) (lf 1022424878290599968) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056439) (lf 14899396630) (lf 2056439) (lf 2056439)) (lf 95665833492485))) (node (node (node (lf 1646727) (lf 1117004866700378188) (lf 1646727) (lf 1646727)) (node (lf 3691421747) (lf 1080990361923141686) (lf 3691421747) (lf 3691421747)) (node (lf 15101272217) (lf 5903633720499123699724) (lf 15101272217) (lf 15101272217)) (node (lf 3416479) (lf 14899478560) (lf 3416479) (lf 3416479))) (node (node (lf 12013707411) (lf 139646903238780) (lf 12013707411) (lf 12013707411)) (node (lf 1613893) (lf 117656066408534) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 7010483402019495477262) (lf 131407277777063) (lf 131407277777063)) (lf 3211591)) (node (node (lf 2214813719) (lf 1117015860944044060) (lf 2214813719) (lf 2214813719)) (node (lf 121509793800333) (lf 15234875406) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177933) (lf 114359142055956) (lf 16175177933) (lf 16175177933)) (lf 3416479)) (node (node (lf 12416589993) (lf 136347495350324) (lf 12416589993) (lf 12416589993)) (node (lf 14832836819) (lf 1022431475628900388) (lf 14832836819) (lf 14832836819)) (node (lf 8389566517) (lf 91269800181786) (lf 8389566517) (lf 8389566517)) (lf 125351036878855)))) (node (node (node (node (lf 155659) (lf 125353251864630) (lf 155659) (lf 155659)) (node (lf 1351821) (lf 1035953265466703924) (lf 1351821) (lf 1351821)) (node (lf 1761367) (lf 1022431476971077688) (lf 1761367) (lf 1761367)) (node (lf 17114783959) (lf 999917874867535898) (lf 17114783959) (lf 17114783959))) (node (node (lf 10403045515) (lf 126450683035653) (lf 10403045515) (lf 10403045515)) (node (lf 1515577) (lf 1080981565829988410) (lf 1515577) (lf 1515577)) (node (lf 193520556769360) (lf 990882087370522636) (lf 193520556769360) (lf 193520556769360)) (node (lf 3293463) (lf 101166881374256) (lf 3293463) (lf 3293463))) (node (node (lf 83573018345606) (lf 136347495333916) (lf 83573018345606) (lf 83573018345606)) (node (lf 1646665) (lf 8486529217773582450784) (lf 1646665) (lf 1646665)) (node (lf 136904835915945) (lf 108861181181966) (lf 136904835915945) (lf 136904835915945)) (lf 3359067)) (node (node (lf 15100813465) (lf 95661404373038) (lf 15100813465) (lf 15100813465)) (node (lf 14966907023) (lf 1130491477466808342) (lf 14966907023) (lf 14966907023)) (node (lf 1958063) (lf 7969714098252183502870) (lf 1958063) (lf 1958063)) (lf 3892543495))) (node (node (node (lf 1597603) (lf 117653516009477) (lf 1597603) (lf 1597603)) (node (lf 131403519221903) (lf 136347495383094) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609976533143) (lf 124809469624400) (lf 122609976533143) (lf 122609976533143)) (node (lf 1121531562716496056) (lf 990888685782564896) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 11745222795) (lf 1144037459580928096) (lf 11745222795) (lf 11745222795)) (node (lf 1564735) (lf 125352647884858) (lf 1564735) (lf 1564735)) (node (lf 8302034753247350751392) (lf 127552744914956) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3211569) (lf 114361960628286) (lf 3211569) (lf 3211569))) (node (node (lf 10805780631) (lf 125351036928028) (lf 10805780631) (lf 10805780631)) (node (lf 14564270277) (lf 1022398488668962828) (lf 14564270277) (lf 14564270277)) (node (lf 909387) (lf 999883789603913748) (lf 909387) (lf 909387)) (lf 3539301)) (node (node (lf 1026913085091496068) (lf 1080959575597203502) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12396644407632368042000) (lf 972862188551864346) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 958547) (lf 7674701301061115166742) (lf 958547) (lf 958547)) (lf 95666571755566))) (node (node (node (lf 1368199) (lf 139646432919559) (lf 1368199) (lf 1368199)) (node (lf 11879702673) (lf 126450683035702) (lf 11879702673) (lf 11879702673)) (node (lf 12691900407449987383320) (lf 16846225512) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1720444884832075838) (lf 107762877497376) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 14026940559) (lf 126452159528965) (lf 14026940559) (lf 14026940559)) (node (lf 12819308721) (lf 9371909871923351961676) (lf 12819308721) (lf 12819308721)) (node (lf 107598678076771388835266596) (lf 5903651735997144842254) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391803) (lf 118761215164496) (lf 3391803) (lf 3391803))) (node (node (lf 6107389979) (lf 1080981565829988380) (lf 6107389979) (lf 6107389979)) (node (lf 12248998395249496195084) (lf 1022399588314824718) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1859755) (lf 7010555462912068419604) (lf 1859755) (lf 1859755)) (lf 3424627)) (node (node (lf 3288670245) (lf 9371954891426951331886) (lf 3288670245) (lf 3288670245)) (node (lf 8855446076609772716176) (lf 124809335013408) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2056419) (lf 7010483408616565243930) (lf 2056419) (lf 2056419)) (lf 8925921332))) (node (node (node (lf 1646725) (lf 1144026463994478597) (lf 1646725) (lf 1646725)) (node (lf 12013813906) (lf 131949717749814) (lf 12013813906) (lf 12013813906)) (node (lf 136904298930329) (lf 6493947545257412608012) (lf 136904298930329) (lf 136904298930329)) (node (lf 3211529) (lf 114360215797796) (lf 3211529) (lf 3211529))) (node (node (lf 14161207443) (lf 963865983540641820) (lf 14161207443) (lf 14161207443)) (node (lf 15369543875) (lf 1035945570361720918) (lf 15369543875) (lf 15369543875)) (node (lf 9076870068535266394278) (lf 990879888481452046) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375437)) (node (node (lf 4228128791) (lf 1080989262411497500) (lf 4228128791) (lf 4228128791)) (node (lf 8707800064226900869260) (lf 1022401787740766228) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941709) (lf 127553281785876) (lf 1941709) (lf 1941709)) (lf 3539325)) (node (node (lf 1400875) (lf 123151745237044) (lf 1400875) (lf 1400875)) (node (lf 14832836805) (lf 15235055652) (lf 14832836805) (lf 14832836805)) (node (lf 2007269) (lf 96767358402586) (lf 2007269) (lf 2007269)) (lf 136348368306228)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131950321729590) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062946280492531852) (lf 1117019159478976564) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 12618104419557713788998) (lf 16845832248) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 13872496543863466164312) (lf 14899429402) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1155085) (lf 136347495645189) (lf 1155085) (lf 1155085)) (node (lf 11511025036863824265240) (lf 123151745499194) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1585320401054597152) (lf 96766418878476) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3522845) (lf 114361021104176) (lf 3522845) (lf 3522845))) (node (node (lf 1253401) (lf 117653515976732) (lf 1253401) (lf 1253401)) (node (lf 7047028807) (lf 1144037459111149664) (lf 7047028807) (lf 7047028807)) (node (lf 136905372803273) (lf 1044957168870948878) (lf 136905372803273) (lf 136905372803273)) (lf 3490139)) (node (node (lf 2886000675) (lf 1008901980485500974) (lf 2886000675) (lf 2886000675)) (node (lf 1071971074081079438) (lf 1022435872735952918) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 13577312605488510992432) (lf 6125057705276382412822) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 123154362794012))) (node (node (node (lf 303109) (lf 123151745236997) (lf 303109) (lf 303109)) (node (lf 7010555477762724118670) (lf 1026932871938015286) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8191327264458147414166) (lf 124809335472216) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007707) (lf 7969822190140798730272) (lf 1007707) (lf 1007707))) (node (node (lf 2214731791) (lf 1117018060839911524) (lf 2214731791) (lf 2214731791)) (node (lf 4228341807) (lf 1144040757645852730) (lf 4228341807) (lf 4228341807)) (node (lf 1013430876934635680) (lf 6124985643284297842702) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3391797) (lf 127556100358206) (lf 3391797) (lf 3391797))) (node (node (lf 12416393365) (lf 8321974300) (lf 12416393365) (lf 12416393365)) (node (lf 15638143177) (lf 1022407284762116108) (lf 15638143177) (lf 15638143177)) (node (lf 614443) (lf 7010483405318030360596) (lf 614443) (lf 614443)) (lf 3457383)) (node (node (lf 56628540203047) (lf 7896125293534955274286) (lf 56628540203047) (lf 56628540203047)) (node (lf 15101206733) (lf 138003608715290) (lf 15101206733) (lf 15101206733)) (node (lf 811091) (lf 104463671476246) (lf 811091) (lf 811091)) (lf 963865986829303854))) (node (node (node (lf 598023) (lf 112159112249420) (lf 598023) (lf 598023)) (node (lf 16174686383) (lf 1026943867054456886) (lf 16174686383) (lf 16174686383)) (node (lf 14564384921) (lf 7674485122781442850828) (lf 14564384921) (lf 14564384921)) (node (lf 140203773386943) (lf 990906277968871456) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11879587985) (lf 131950321827952) (lf 11879587985) (lf 11879587985)) (node (lf 1515681) (lf 112158508269644) (lf 1515681) (lf 1515681)) (node (lf 8707908163813707907236) (lf 7010456380421731205134) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3522875) (lf 14765719640) (lf 3522875) (lf 3522875))) (node (node (lf 1269898) (lf 123151745499164) (lf 1269898) (lf 1269898)) (node (lf 114912724082829) (lf 1022405085873045518) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 101165002326036) (lf 1941613) (lf 1941613)) (lf 3408249)) (node (node (lf 7046832169) (lf 1080959576402952238) (lf 7046832169) (lf 7046832169)) (node (lf 5839151123) (lf 1044959918857977888) (lf 5839151123) (lf 5839151123)) (node (lf 1859763) (lf 7969714100451206758426) (lf 1859763) (lf 1859763)) (lf 112159112134708))) (node (node (node (lf 1384601) (lf 1008923973201428566) (lf 1384601) (lf 1384601)) (node (lf 11363716797751741530148) (lf 139646433460278) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1558312547386998810) (lf 6051252709085342334988) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3326217) (lf 8560081975002093977638) (lf 3326217) (lf 3326217))) (node (node (lf 83417800140907063963435012) (lf 1035923578652311580) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8412634141899923931268) (lf 1117010363654537302) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243941) (lf 90169483231246) (lf 62129454243941) (lf 62129454243941)) (lf 3244369)) (node (node (lf 4228079631) (lf 1117019159478976540) (lf 4228079631) (lf 4228079631)) (node (lf 14027415751) (lf 1022425976996937748) (lf 14027415751) (lf 14027415751)) (node (lf 8523735143) (lf 7231817313704694988822) (lf 8523735143) (lf 8523735143)) (lf 3441023)) (node (node (lf 3959775243) (lf 136347495383092) (lf 3959775243) (lf 3959775243)) (node (lf 14564237461) (lf 1022431475763118118) (lf 14564237461) (lf 14564237461)) (node (lf 8121147479) (lf 7231979445490303877146) (lf 8121147479) (lf 8121147479)) (lf 139646903238708)))) (node (node (node (node (lf 1138823) (lf 136348368306230) (lf 1138823) (lf 1138823)) (node (lf 34637904994319) (lf 136347764326452) (lf 34637904994319) (lf 34637904994319)) (node (lf 119311441748119) (lf 1022431477910601798) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775325369) (lf 7010501426313609642016) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 9887797112474236461060) (lf 139646433181701) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16711622825) (lf 136347495645242) (lf 16711622825) (lf 16711622825)) (node (lf 123710025179345) (lf 999903580276637708) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178785) (lf 127555160834096) (lf 3178785) (lf 3178785))) (node (node (lf 5972893719) (lf 131948911968284) (lf 5972893719) (lf 5972893719)) (node (lf 5973352521) (lf 9150666050922397696102) (lf 5973352521) (lf 5973352521)) (node (lf 8855486620552901755048) (lf 5903633724897170210836) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408225)) (node (node (lf 12013854883) (lf 1116988373153005614) (lf 12013854883) (lf 12013854883)) (node (lf 1712209) (lf 15234940950) (lf 1712209) (lf 1712209)) (node (lf 132506789224625) (lf 7305658333195195957270) (lf 132506789224625) (lf 132506789224625)) (lf 136347495137287))) (node (node (node (lf 1351813) (lf 126452763508794) (lf 1351813) (lf 1351813)) (node (lf 8781505959783715618958) (lf 117653784674358) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9076798001593970114710) (lf 16846094424) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711436586065756268) (lf 7969849211738563002400) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3288473613) (lf 1144039658134208517) (lf 3288473613) (lf 3288473613)) (node (lf 69823216672815) (lf 1144050653250650170) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892579) (lf 5682272792713718054926) (lf 1892579) (lf 1892579)) (node (lf 3424567) (lf 8560262135479863541828) (lf 3424567) (lf 3424567))) (node (node (lf 14564139161) (lf 1008918473160097820) (lf 14564139161) (lf 14564139161)) (node (lf 1679563) (lf 1022435872064864268) (lf 1679563) (lf 1679563)) (node (lf 2056429) (lf 990879888884105236) (lf 2056429) (lf 2056429)) (lf 3506539)) (node (node (lf 1035920284480454790) (lf 963865983809404974) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 16175079633) (lf 1022407286104293408) (lf 16175079633) (lf 16175079633)) (node (lf 2056437) (lf 114359276273686) (lf 2056437) (lf 2056437)) (lf 1035923580733145134))) (node (node (node (lf 1106053) (lf 1035940073407561804) (lf 1106053) (lf 1106053)) (node (lf 16174686353) (lf 1080989262411497526) (lf 16174686353) (lf 16174686353)) (node (lf 136903762043081) (lf 6493920523659648335884) (lf 136903762043081) (lf 136903762043081)) (node (lf 1148555359906676926) (lf 999917875270189088) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1543675923) (lf 136347764326405) (lf 1543675923) (lf 1543675923)) (node (lf 4765294659) (lf 1117004866096398412) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 999883789201260558) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227973) (lf 15571058792) (lf 3227973) (lf 3227973))) (node (node (lf 18143888187405) (lf 139646433181724) (lf 18143888187405) (lf 18143888187405)) (node (lf 114912724033677) (lf 1022435872199081998) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501029) (lf 999903580813508628) (lf 8389501029) (lf 8389501029)) (lf 3187075)) (node (node (lf 12416524455) (lf 1144009971320455214) (lf 12416524455) (lf 12416524455)) (node (lf 1728707) (lf 1022413883442593828) (lf 1728707) (lf 1728707)) (node (lf 8389599349) (lf 87971265249306) (lf 8389599349) (lf 8389599349)) (lf 123151745187845))) (node (node (node (lf 1006739467) (lf 1080981565829988357) (lf 1006739467) (lf 1006739467)) (node (lf 34638441930791) (lf 1026932871938015290) (lf 34638441930791) (lf 34638441930791)) (node (lf 15034196172) (lf 7010483400919983849484) (lf 15034196172) (lf 15034196172)) (node (lf 3260685) (lf 101166210285606) (lf 3260685) (lf 3260685))) (node (node (lf 10268876947) (lf 1144009971319816220) (lf 10268876947) (lf 10268876947)) (node (lf 12027664485213765386246) (lf 126452159529050) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 62129454243881) (lf 8560081961807954444302) (lf 62129454243881) (lf 62129454243881)) (lf 3473751)) (node (node (lf 1288063580436086798) (lf 131949717749788) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 16040730823) (lf 138003474448404) (lf 16040730823) (lf 16040730823)) (node (lf 17114734831) (lf 999883789738131478) (lf 17114734831) (lf 17114734831)) (lf 9060139013)) (node (node (lf 11879669925) (lf 1080981565829988404) (lf 11879669925) (lf 11879669925)) (node (lf 16443482261) (lf 16845684774) (lf 16443482261) (lf 16443482261)) (node (lf 8523800631) (lf 990896381961420826) (lf 8523800631) (lf 8523800631)) (lf 112159112134710))))) (node (node (node (node (node (lf 90119) (lf 123154228576310) (lf 90119) (lf 90119)) (node (lf 1450149) (lf 8322236468) (lf 1450149) (lf 1450149)) (node (lf 1098997070428668052) (lf 16845766704) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16712130791) (lf 990906277566218266) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403029131) (lf 1144031962022789206) (lf 10403029131) (lf 10403029131)) (node (lf 93696104730989123407855654) (lf 1008923970718318650) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 139653010940118) (lf 990879888347234316) (lf 139653010940118) (lf 139653010940118)) (node (lf 3277077) (lf 14899527718) (lf 3277077) (lf 3277077))) (node (node (lf 5838659603) (lf 123151745187868) (lf 5838659603) (lf 5838659603)) (node (lf 14430036163) (lf 136347764326490) (lf 14430036163) (lf 14430036163)) (node (lf 132506789404901) (lf 999903580410855438) (lf 132506789404901) (lf 132506789404901)) (lf 3227993)) (node (node (lf 6509830173) (lf 95661404356654) (lf 6509830173) (lf 6509830173)) (node (lf 14966939847) (lf 1022401787874983958) (lf 14966939847) (lf 14966939847)) (node (lf 16040911023) (lf 7010483406417541988374) (lf 16040911023) (lf 16040911023)) (lf 95666571690012))) (node (node (node (lf 1597579) (lf 139646903238710) (lf 1597579) (lf 1597579)) (node (lf 97318524510351) (lf 123151745237046) (lf 97318524510351) (lf 97318524510351)) (node (lf 135804250415255) (lf 16845946950) (lf 135804250415255) (lf 135804250415255)) (node (lf 1121531563521933496) (lf 91270202834976) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3154255887) (lf 1080987064797626464) (lf 3154255887) (lf 3154255887)) (node (lf 11585104751532957843482) (lf 123153624596538) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123709890896033) (lf 1044956069225103372) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309861) (lf 14899675192) (lf 3309861) (lf 3309861))) (node (node (lf 5972959257) (lf 117653516009500) (lf 5972959257) (lf 5972959257)) (node (lf 14564270279) (lf 9372063014101892137072) (lf 14564270279) (lf 14564270279)) (node (lf 893027) (lf 5903651739295679725588) (lf 893027) (lf 893027)) (lf 3424613)) (node (node (lf 10773348921001831055364) (lf 95663551889454) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 62128917192777) (lf 1130507970409906202) (lf 62128917192777) (lf 62128917192777)) (node (lf 1085498367650955440) (lf 96767089967126) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 139646903238684))) (node (node (node (lf 581639) (lf 8926494778) (lf 581639) (lf 581639)) (node (lf 11216124826914795094032) (lf 117656066375734) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12691792317210438467608) (lf 1859806) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1720444884832141422) (lf 7969876233336327274528) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 9731956877) (lf 1117019159478976517) (lf 9731956877) (lf 9731956877)) (node (lf 1564857) (lf 8855401037858544992332) (lf 1564857) (lf 1564857)) (node (lf 107598678076773038304280644) (lf 990874390923231246) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277113) (lf 14899789894) (lf 3277113) (lf 3277113))) (node (node (lf 6107127827) (lf 117653784674332) (lf 6107127827) (lf 6107127827)) (node (lf 1679437) (lf 1044959917515800588) (lf 1679437) (lf 1679437)) (node (lf 1958091) (lf 6789149498030877360148) (lf 1958091) (lf 1958091)) (lf 3482023)) (node (node (lf 3288670247) (lf 95665833852974) (lf 3288670247) (lf 3288670247)) (node (lf 132505178579089) (lf 1022425977802244128) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023651) (lf 127553416003606) (lf 2023651) (lf 2023651)) (lf 95666438111278))) (node (node (node (lf 1187973) (lf 112158508154885) (lf 1187973) (lf 1187973)) (node (lf 3959857203) (lf 1117019159478976566) (lf 3959857203) (lf 3959857203)) (node (lf 16711885001) (lf 7010438364923710062604) (lf 16711885001) (lf 16711885001)) (node (lf 3514795) (lf 127554087092256) (lf 3514795) (lf 3514795))) (node (node (lf 14161191059) (lf 95661001654300) (lf 14161191059) (lf 14161191059)) (node (lf 11953832472922519257092) (lf 1008923972597448790) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 128108608413863) (lf 7231844330904412749838) (lf 128108608413863) (lf 128108608413863)) (lf 3227975)) (node (node (lf 2214813711) (lf 123153624596508) (lf 2214813711) (lf 2214813711)) (node (lf 130306960629901) (lf 9530466318) (lf 130306960629901) (lf 130306960629901)) (node (lf 1974509) (lf 118757188632596) (lf 1974509) (lf 1974509)) (lf 3441021)) (node (node (lf 15637815465) (lf 8321941556) (lf 15637815465) (lf 15637815465)) (node (lf 14564352197) (lf 1022435873675477028) (lf 14564352197) (lf 14564352197)) (node (lf 7852564533) (lf 7010555466210603302938) (lf 7852564533) (lf 7852564533)) (lf 126452763508788)))) (node (node (node (node (lf 286731) (lf 126450682740741) (lf 286731) (lf 286731)) (node (lf 1941669) (lf 1080989262411497524) (lf 1941669) (lf 1941669)) (node (lf 48934106488855) (lf 1022435875017654328) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 118757591285786) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476787339) (lf 126452763508826) (lf 11476787339) (lf 11476787339)) (node (lf 66524279136309) (lf 1117010363385823290) (lf 66524279136309) (lf 66524279136309)) (node (lf 193520556769312) (lf 990883186882166796) (lf 193520556769312) (lf 193520556769312)) (node (lf 3375389) (lf 104465416306736) (lf 3375389) (lf 3375389))) (node (node (lf 963853893275631750) (lf 8321925148) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4899528773) (lf 1080987064193646688) (lf 4899528773) (lf 4899528773)) (node (lf 136905372803301) (lf 114358739402766) (lf 136905372803301) (lf 136905372803301)) (lf 3391835)) (node (node (lf 15100813457) (lf 918829986595913774) (lf 15100813457) (lf 15100813457)) (node (lf 16040845455) (lf 1022408384944848918) (lf 16040845455) (lf 16040845455)) (node (lf 1974385) (lf 990879889018322966) (lf 1974385) (lf 1974385)) (lf 117656670355484))) (node (node (node (lf 7158066364012550996100) (lf 117656670355514) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218744414351) (lf 8321974326) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804653068439) (lf 1044959922079203408) (lf 135804653068439) (lf 135804653068439)) (node (lf 1121530463204868280) (lf 8560081971703559094304) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 783705509597364358) (lf 1035953267547095140) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 34638576148527) (lf 1144039658134208570) (lf 34638576148527) (lf 34638576148527)) (node (lf 1013431976714764448) (lf 5534689832924518449166) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3244337) (lf 118760007204926) (lf 3244337) (lf 3244337))) (node (node (lf 12416393367) (lf 126450682773532) (lf 12416393367) (lf 12416393367)) (node (lf 15638012101) (lf 1022399588180606988) (lf 15638012101) (lf 15638012101)) (node (lf 909355) (lf 84672327663636) (lf 909355) (lf 909355)) (lf 3359079)) (node (node (lf 1368103) (lf 1116988373153038382) (lf 1368103) (lf 1368103)) (node (lf 12396716465226405969936) (lf 1022435873004388378) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 958515) (lf 7969849206241004863510) (lf 958515) (lf 958515)) (lf 95666437570606))) (node (node (node (lf 1630343) (lf 963882476215304197) (lf 1630343) (lf 1630343)) (node (lf 16174686383) (lf 131948912263222) (lf 16174686383) (lf 16174686383)) (node (lf 15101272279) (lf 5682236762817187397644) (lf 15101272279) (lf 15101272279)) (node (lf 14093884496544902529086) (lf 990900780410650656) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805715085) (lf 126452763689062) (lf 10805715085) (lf 10805715085)) (node (lf 12819308705) (lf 1026932871938129996) (lf 12819308705) (lf 12819308705)) (node (lf 128108474179749) (lf 6125012664882062114830) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440955) (lf 14765654096) (lf 3440955) (lf 3440955))) (node (node (lf 10403070090) (lf 1117010363385823260) (lf 10403070090) (lf 10403070090)) (node (lf 12249124497688531386380) (lf 1130485979371716622) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2056395) (lf 96766955749396) (lf 2056395) (lf 2056395)) (lf 3506547)) (node (node (lf 3825541157) (lf 9150620984139798331438) (lf 3825541157) (lf 3825541157)) (node (lf 1728595) (lf 138003474546720) (lf 1728595) (lf 1728595)) (node (lf 2056403) (lf 7231844337501482516506) (lf 2056403) (lf 2056403)) (lf 3892740101))) (node (node (node (lf 1253521) (lf 1144026464464650316) (lf 1253521) (lf 1253521)) (node (lf 31339638579221) (lf 1144046255204073526) (lf 31339638579221) (lf 31339638579221)) (node (lf 9150593986187843141784) (lf 7010456379322219577356) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3227913) (lf 14765293604) (lf 3227913) (lf 3227913))) (node (node (lf 7748434236364146507923) (lf 95663551791132) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13758963909) (lf 9150666042126304673878) (lf 13758963909) (lf 13758963909)) (node (lf 9076843046387410583718) (lf 999887087736193038) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3457357)) (node (node (lf 4228128783) (lf 1117018059967332380) (lf 4228128783) (lf 4228128783)) (node (lf 8707854109071898132620) (lf 1022405086275698708) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584211047) (lf 5903651740395191353366) (lf 7584211047) (lf 7584211047)) (lf 3359103)) (node (node (lf 3154468899) (lf 125351036928052) (lf 3154468899) (lf 3154468899)) (node (lf 16443482329) (lf 1022418281623388198) (lf 16443482329) (lf 16443482329)) (node (lf 2023543) (lf 7010591495007622332442) (lf 2023543) (lf 2023543)) (lf 136347495333895)))) (node (node (node (node (lf 1138821) (lf 131948911968263) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 126452159529012) (lf 1433647) (lf 1433647)) (node (lf 12618104419557713788950) (lf 138003609010238) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 13872496543863466164280) (lf 127553684439066) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9887580933094851559428) (lf 136348368306266) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 94300641405253634983526424) (lf 125351037190202) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 123710025212121) (lf 7010591487311040937996) (lf 123710025212121) (lf 123710025212121)) (node (lf 3359007) (lf 118759067680816) (lf 3359007) (lf 3359007))) (node (node (lf 1677910037) (lf 6040240156) (lf 1677910037) (lf 1677910037)) (node (lf 5436416069) (lf 1035953266943115364) (lf 5436416069) (lf 5436416069)) (node (lf 136905372803241) (lf 14899331086) (lf 136905372803241) (lf 136905372803241)) (lf 3539291)) (node (node (lf 11208532131) (lf 1026916379263418414) (lf 11208532131) (lf 11208532131)) (node (lf 1071978771065159822) (lf 124809334931478) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 13577312605488510795824) (lf 90170020102166) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 125353251864604))) (node (node (node (lf 565253) (lf 123154228576314) (lf 565253) (lf 565253)) (node (lf 8781505959783715651750) (lf 1080976068271767606) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9076798002144061571222) (lf 124809469689944) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007675) (lf 990893083829141536) (lf 1007675) (lf 1007675))) (node (node (lf 3288473615) (lf 1117018059967332359) (lf 3288473615) (lf 3288473615)) (node (lf 69823216705583) (lf 1117024657037197370) (lf 69823216705583) (lf 69823216705583)) (node (lf 827491) (lf 6493920524759159963662) (lf 827491) (lf 827491)) (node (lf 3424565) (lf 7969930296323065118788) (lf 3424565) (lf 3424565))) (node (node (lf 14563877013) (lf 139646432919580) (lf 14563877013) (lf 14563877013)) (node (lf 1663051) (lf 1022418279878557708) (lf 1663051) (lf 1663051)) (node (lf 109412288176133264657432618) (lf 7231844334202947633172) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3539303)) (node (node (lf 88859811084653856798556166) (lf 918829987535618094) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16174948557) (lf 1044959918455324698) (lf 16174948557) (lf 16174948557)) (node (lf 679987) (lf 107762206408726) (lf 679987) (lf 679987)) (lf 95666437832750))) (node (node (node (lf 204817) (lf 1026932871938015237) (lf 204817) (lf 204817)) (node (lf 1450153) (lf 1080987063388209206) (lf 1450153) (lf 1450153)) (node (lf 123709622509769) (lf 78074720927756) (lf 123709622509769) (lf 123709622509769)) (node (lf 1148555360443678942) (lf 999913477223612448) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 14027071633) (lf 131949717749767) (lf 14027071633) (lf 14027071633)) (node (lf 1450145) (lf 1144026463994593356) (lf 1450145) (lf 1450145)) (node (lf 9003056068993060733092) (lf 7231817309306648477710) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3350935) (lf 14899937368) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236565) (lf 131948912263196) (lf 18143888236565) (lf 18143888236565)) (node (lf 121509793849541) (lf 1130491476929937422) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584194661) (lf 7674701299961603538964) (lf 7584194661) (lf 7584194661)) (lf 3424633)) (node (node (lf 7046897705) (lf 9372026949020989390894) (lf 7046897705) (lf 7046897705)) (node (lf 6107586627) (lf 15235022880) (lf 6107586627) (lf 6107586627)) (node (lf 1728691) (lf 990879889286758426) (lf 1728691) (lf 1728691)) (lf 117656670355508))) (node (node (node (lf 1646745) (lf 1026938369496236037) (lf 1646745) (lf 1646745)) (node (lf 11363716797751741530132) (lf 963882476215304250) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12765696388194831515674) (lf 6125039685380314759180) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178765) (lf 96768163708966) (lf 3178765) (lf 3178765))) (node (node (lf 10182728842672787832836) (lf 1080959575597105180) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1630279) (lf 1080987063388209242) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 6789149494732342476814) (lf 66527500755045) (lf 66527500755045)) (lf 3359063)) (node (node (lf 4228046863) (lf 126452159528988) (lf 4228046863) (lf 4228046863)) (node (lf 14966989003) (lf 1022431474555158548) (lf 14966989003) (lf 14966989003)) (node (lf 7449927727) (lf 7674539171474529533974) (lf 7449927727) (lf 7449927727)) (lf 3473791)) (node (node (lf 1433771) (lf 8321974324) (lf 1433771) (lf 1433771)) (node (lf 16443449493) (lf 1022435873809694758) (lf 16443449493) (lf 16443449493)) (node (lf 8121147447) (lf 7305766421785276301338) (lf 8121147447) (lf 8121147447)) (lf 3892756485)))) (node (node (node (node (lf 1204359) (lf 136347495350279) (lf 1204359) (lf 1204359)) (node (lf 91277957943850287122169894) (lf 1144050653250650164) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122610110881991) (lf 1022435875957178438) (lf 122610110881991) (lf 122610110881991)) (node (lf 136905641238713) (lf 990882088712699936) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 13758472331) (lf 139646903238746) (lf 13758472331) (lf 13758472331)) (node (lf 16711622809) (lf 8322236474) (lf 16711622809) (lf 16711622809)) (node (lf 123710025179297) (lf 104463000387596) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211553) (lf 104465953177656) (lf 3211553) (lf 3211553))) (node (node (lf 2214797333) (lf 136347495350300) (lf 2214797333) (lf 2214797333)) (node (lf 7047094345) (lf 1080990362728530022) (lf 7047094345) (lf 7047094345)) (node (lf 9150634525732254580904) (lf 6789077440436839301140) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3440993)) (node (node (lf 8338730055520019054755) (lf 95665833558062) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 62127843418185) (lf 16845553686) (lf 62127843418185) (lf 62127843418185)) (node (lf 1085498367919587536) (lf 8560036930209727168534) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 8321728517))) (node (node (node (lf 1613957) (lf 131948912001029) (lf 1613957) (lf 1613957)) (node (lf 1450033) (lf 1026938369496236086) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 15235530972) (lf 1777753) (lf 1777753)) (node (lf 208915598884980) (lf 990896382364074016) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 5435957261) (lf 1144039658604183652) (lf 5435957261) (lf 5435957261)) (node (lf 8523341879) (lf 139646433460282) (lf 8523341879) (lf 8523341879)) (node (lf 1859779) (lf 5903633721598635327502) (lf 1859779) (lf 1859779)) (node (lf 3473719) (lf 14899773508) (lf 3473719) (lf 3473719))) (node (node (lf 1269787) (lf 1080976068271767580) (lf 1269787) (lf 1269787)) (node (lf 13758980291) (lf 124809334849548) (lf 13758980291) (lf 13758980291)) (node (lf 1941707) (lf 999887088138846228) (lf 1941707) (lf 1941707)) (lf 3285391)) (node (node (lf 1035923583082487942) (lf 8855401021365870575662) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15101206673) (lf 1022408385615937568) (lf 15101206673) (lf 15101206673)) (node (lf 2007267) (lf 118757322850326) (lf 2007267) (lf 2007267)) (lf 1080959577006932014))) (node (node (node (lf 1187975) (lf 1080976068271767557) (lf 1187975) (lf 1187975)) (node (lf 16174686377) (lf 1117018059967332406) (lf 16174686377) (lf 16174686377)) (node (lf 136903762043033) (lf 7010429357724455305228) (lf 136903762043033) (lf 136903762043033)) (node (lf 3162371) (lf 118757993938976) (lf 3162371) (lf 3162371))) (node (node (lf 1812111379) (lf 136348368339064) (lf 1812111379) (lf 1812111379)) (node (lf 13356277955) (lf 1144026463994871884) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 8559982882616152113166) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293509) (lf 15571075176) (lf 3293509) (lf 3293509))) (node (node (lf 1279039888305635348) (lf 1026943867054456860) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 130306960662733) (lf 124809334865934) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315693645) (lf 104463537258516) (lf 7315693645) (lf 7315693645)) (lf 3219847)) (node (node (lf 15637749927) (lf 3892756532) (lf 15637749927) (lf 15637749927)) (node (lf 1728659) (lf 1022418281489170468) (lf 1728659) (lf 1728659)) (node (lf 8121131109) (lf 7010501423015074758682) (lf 8121131109) (lf 8121131109)) (lf 123154228576308))) (node (node (node (lf 1812045835) (lf 1080981567239487574) (lf 1812045835) (lf 1812045835)) (node (lf 34638441930775) (lf 1080976068271767610) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101321431) (lf 7231844329804901122060) (lf 15101321431) (lf 15101321431)) (node (lf 3326221) (lf 104464745218086) (lf 3326221) (lf 3326221))) (node (node (lf 83572884127876) (lf 3624304668) (lf 83572884127876) (lf 83572884127876)) (node (lf 12027736542807803314182) (lf 1144040757645852762) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66527500755017) (lf 96766553096206) (lf 66527500755017) (lf 66527500755017)) (lf 3490135)) (node (node (lf 1288063580033433614) (lf 1144046255204073500) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 14027382927) (lf 124809469132820) (lf 14027382927) (lf 14027382927)) (node (lf 1974511) (lf 8559982887014198624278) (lf 1974511) (lf 1974511)) (lf 131950455947269)) (node (node (lf 11879669901) (lf 1117010363385823284) (lf 11879669901) (lf 11879669901)) (node (lf 16443285653) (lf 1022418282294476848) (lf 16443285653) (lf 16443285653)) (node (lf 7986798679) (lf 999903581216161818) (lf 7986798679) (lf 7986798679)) (lf 112159246352438))))))
set_option maxRecDepth 524288 in
private def p23314 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf44238870d0ee21c6c2464fdb8c1211643124fd58b0209542d04b8984b62e223d6c4bb0f592e2601c803d0fe6085431981ed108e0adc32782670ee63bcc15147ad8bd2143c26845518f5a00e401e8fd50aa22e242ce82149fa3114c21947298e8e1ca25c4c54517113f162318406987b15d426f4c278ea219bc02d4ba387622e367e2805a8f5b15143d68b8984b616925b0c7270eb21d9a5a9c12f00f52d3e5c48b6116a610b40b28b4e971305ac0b38b89085a2ed23dacfdd0f6a18a25abcbd317462d5c216817117191ed609c8fda8e971d943a585b88f5b3f547e88ff30b8a16f43d686290b3a3c4461e8c070b9e17142a8854500960124026804f173e2da45fe8239184e10e410d840f0f693fde38286838ebe1a0a7f9c3cb078e3fca7fac31908993fce23e8c429fe319e43364fef8d42062a3d6c3c10c46167428b846900f615140248551009a08e40258c15180e2e7c5b48bfd0502086c3d64fed826204327f5c46d1faf0f2c03d4a75945e3f5c53a4fe98eb21af27f3c5e70e9b1d643a685b88d6b1d9435a47078ea21c1a340c75d0d013d8e2fc85751ec610e27f2c5f90aea0e547b1c2f70c9e3d8c26f4fe39f5a1b427f0c2af14e91bf62ff84150dfa137a33cc75f0cf13f7e05c82989fbb04ec7edc0d500f53f661598fd7856e267a7eac5451fa7096c2d04fd18b8a15142de85150b3e3f3e19886249f9b035c03d4fcb9de61aea7e4c44d0ce3016c33887089f8b3f1433743b3863a049c245844d07663f1e3838fc58ea21bd2351c7510d45230645f88c100f53f0e066807a82ab17ec1e884730e2a1c8c3698779054e14bc327415382aa008c0a9426184c2097c03d4479849e160411d440b854e1b5423c4403880617042054fc1830e12427dfc63504d2053477e84730dab1b5436c87169f7b18e430585830cb13eee31b82b31e2d3ee62488f079e0e1c327cec6031f393aee3ac86fa9cdb3aec2628e6c9f6f3afc2628e709f6b04f40f280d900f53c4e31b81451e253ece36c86d49f63092c11b4faf8d7e3eb63a387349e8318dc1598f409f570c2427546498ede1b2c31986490b660a8a7d4cf090ec13e9e31b814d08e93e963b2871c9f4727947d0c633057e3c5a7cfc5f90aea191a7cec10905153d863908f609f3702340a84f99876e0e527cbc32f00f53e561e884709f2719c402d4f9183c61482364c7190d913e3e1e884169f1b15942cf4f8b8ae2190a7c4c5710c8d3e1e2c085a48e771cec29b4f858afa195a7c1c1091b893d0e30686568ccb19943b146698c6a1dbc3b986690cca1d843878f430a5219027a9c635067215847a94f8185e60da2321c6350e423d8438686470cd216ac3214f7f8ee21c327b0c63508ea11cc2968f609efb061c732464d8c6619327bdc07300ee064278bc5fd0c951c86318876f0ee619a433287610e1e3c5a333c6670e413de60748112887715c478743dd87ba0f7c01744358876172421a4f778af218cc2fe82bd0c913dd61a28343005d3dce319863b1e923dc631985f90aea19227b7c4bd0b0a0c2430784f09edb077c0ec84d29e9b152c0ef81d91e993dae25e84c103753da633387149ecf1d943874f658ab215c47aa8646867f0d0419f802e9e0b3c143874f639e8e1dd27b0c5b10c8d3d7e25f84c1005d3d762fd86469eb71da4377c7470ddd3d662f1863c8e8716543b187650e853d5e28d87409eab0ce43198f538ee61994387876f0cd21d8431d85ad08e13d462b88f4f8c6619227a6c53f0bda134a7a5c7610cd21dbc3234f499e761dba7a3c7590e651bf639a87470df93d1629b87130e8e1cea7a1c63508e216b431f4f4184d20a8a79fc1f104d20aaa323c6330c8d3cf63868f3b8ee21d8279cc6330c9e3ce411042238c6607c415b82230c9e3ce635587470eed3cde0dc858703790a6614c805b0d8e19c639f867081cf00f40ec81970359039607380e50bb13966190831d1cb13cd601d813500f53cce27383291c353cc61c38f3106160dec16f83689e630c8c19283689e5b161419e85529c370134796400f83aa074470d4001801e00040e781a49e5f038c09a80fe9e5b06f4016830a9e57013c194807a9e53399c2c88e5a9e4f12f431c860b0bb13c960ec804d032e06f2791c04d03b606fa371c75d0dc53c8631c86051e293c7e155817f0d9a1d9434c4f1d8c623c6423a82a50e1a16bc78dc6690c871d843214f198c621b2c36986690cce1d8438a8f1788e611d42d685290c853c562c582c30cb13c4e15485b708ed3c4614e829f00f53c3e31985fd057e193a786cf0d0c861d8433486cb0e920a8c29985b89e1b149c29585b905463c2e3a687590d9d3c263b886ca9dd73bac2464f078ee21c6a782c6650ee53c0e31986cd0da6199433387730e2a191c29684749e0312ec2684eff865a189277ec14d05553bae28d871a964312ec17984d895632c847758b2115622c7c77b89729df718cc77d4ef18c663bc277dc64b0c9a16ac292863c9df30a942d78eec9def18cc0a08ef19de219a43b0863f0b5616bc32582a51deb1dcc779c7650d993bc631986cb0ede0a942d9864a9ddf099c1514eed854e14ac31e4eeb857e2992774c6330e1a1c3c33486650ec21dcc31d85250c8d3b9e0a681f108e616dc1554ee58bba158431e4ee384d20aa2770c635029a0a9a28dc7710edd146628c80790a35) (q (ReplayFast.packedGroup 6 0x13e42818a5b0bda13441f68e98934304446698a17134213e42c889991b7a086c68780c91e5205940a98e0a934304442ee85590c6226844cc8a41043617d4819843f0c7b18543aa87650ec618f24d0c1111342086c68c80c919bf399c6e3816502a6385a4d0c5f30222177466f843f08de18543a987710ede3b7c7c484831341337e4c88dc720663b640b584411e52063c4ca4cd393ce2bb408881312052164475186131d992bb65768af59cee3a341408da695db285c2c88ea3050236f24f3ce891d520a046e38f79022204b4089806f13b340d473346cb837e14844f3806f0d962c7c4ea8a6d15ea06d47bc812d0226008c0578de51c4e059c67c46cb8d9627645388b23036a39dc50bce890b223a0a365c06f0d9640a409d81311d1629a427c8da51c5e05940b58deb19fa274604680ae8d9701bc4e8899f14d213e4744821b04321b2c7bc8113004602bc51789210282337a365ca6909f21b2c52349d180de40b44e88aed021240bc7bc812d0256044c01180af142e2acc4bb828f0282351c10d8cd2a05b01bc27c902d1ef204b40898f29206b008c057902b9a32059c70b49e7837e14840888af513ce40ac7458a6909f23a72745ce7509f22bb40848da69ceb39d474582811b492bd658f89d514da40c457849e78222279c4ec8af514e22c8c818c1b5021236824f3c1112062267c5348a4709f23a2410d82190d9740cc21f8a2f0c6e13e42ff89e70bc2388c36587710ea61852819cdc71db234642078edf071a3b22818d02d15da0424817cdab051e285a816c4f91d1206d44e081091b8d40ae4ec8af514e22c8c6ccc109036a36626cfc1b51b3d40a674e8e970c263a32170c399072e0b84185502798ca34740ad8d6ea04b176407790238a9a152c0498f5ea04315d4270501f83ee033406982391e4a085280ec5bf0b8e189280dc5e90a1e189280cc6350c662c2a7d5c6090afe12f42858faaa02f013c21a464f8aee17e43275015898215340d682149a9717ac234862884bb09746a54eff9a12086c73f4df38bd23bfc2684d559aaa055c6f9500d8c1210dc2e086289fff18242f584530c513f161ed84068c5f17ac7e2462d8c5a16ec3174fa5826204bc3144d8f80c600840d64d89999a31440ad8cb299cf339c6c481711b9d33b66eb8d8f02e233b27acc01d003e054278dc57f076e16926a5c57f0782169202ec8cf00b933ce3188f1a8f7b051444f46bd8ee21dbc7874649856e0abc413421f8972087a166c6311eb1087e2bb8601202d01762a882cd007e1eb410f901100ba1ea43f187d10fea15742f181f10c9101762a8821f00ba0b32324c2b7202901768088631007e1eb402e87b9107622fc12d8b89056e15e480184f31c4622bc36884b90bf21d1c39a84e1036a203202ec5e5202200e402e801b007a01ac2ae86bd0372365467987af0f921ef412d8215056615d40f6864899e733cc15782bd109533ce02e806b003606e46ca8039007a3ffa35ec6bd0f55125624a87e79f4a1d8a35ed0110d7a1fe415b88268d7b15742f29011007200f4679857904b608540f686490ff1087e1668631007e1eb402e801b00d60ab46a581b91b2a1af43d487e30fa21f9c25b81f104d20a8c0da86010aee1b443a3821e8d7b0b3435e8d4a843f1aac39a857f043e40342704ffd89e6168235ec05d00d6006c0dc8d95055a18c401f87ad0d7a1ee441d88af1c46096c25c81b50c0215dc3688b890e8e13cc39a84e08d7b09942f282ad0c6200e401e855d0d7a1ebc12d821503da3ff27ffccf304b608540f685790aba17943248ffea02f06d42704fff9ee620f235ec05d00d6006c0dc8d9500ce005c057855d0bca0ab43188fff003201a402e810d0aba17941568631007a20f40da86010aee1af280ac5790c9318c4324500b82420a62800c03b007e402a20ec5c1083a18a26a5c7cd055a18c401f87ad0bca1fe440687ab1c46157478d4cf3807e1eb480088be8d7b33cc31e8265096e1da43b387470eb21cd435e84e309c20a1c17b84f3098a09c46a550138bc638662ae8de18c6218f26cac4bd1bc133ce6ca8cf3059605ac70c50118c0a3582807c1090eb21af4144500d89e608fc2d0500b88c6100a7f9c039007e0f141b94eef82b62e8231fc6310c7d388e0f88eee9bc3142c3038ff29a8f37846a381571c4540266a090079916056c6ee50058afe0ef42d250038a1615ec2d04f3b87a211ca324c63d1e761922800c55d0bca18c442587c91fff07c41338ffd9e360a8a7fdc03b007200fc69b8c7f02b6373a78dcf1b0d953f8e31b81f1055e0a8a166c2cd119f00e401e824f03ee0852166c7c70fe60b3428588cf0aee13cc01f87ad117612dc01c803d04b608540f688470c6e099c4118601036a0abc2708fe305453c2e78585b89ff311fc25942cd859a00f45f682cd007e1eb445d8c1b098a312a7f8c1c517f13f4e7f8805a9ac715fc1de859e9ac315f432c4d4b807600fc6a58d6109ba358a5c4c039007a16842a48214859b208c16685bb00ba006c0358fd50f8e06e47f988cf0c0215dc7e98b8911c93f4e2be8fd29fe715ec27642cd8aa23fcc47286050afa189c2d082cd0cb13fce2bf859f073a0ef44558ff30b9217bc30388cf0aea191c3b787710e3600ec01f8407087e12327f9c57f0b3e0e741de83b70c4a114c442843f10d222ac44d86330672) (ReplayFast.packedGroup 6 0x290c40b881303d617ac1218da11b563c947b682991b2e297409084c51a4a0fd46db4243820a05ac14c81911c7107ae24f81ea844729bc4cd8223145509064cd8a6f05823dc43bb87470e6a18442ff85770972205c40984df20420be40d982411d1a369c74d8105071e33fc053c0a70531090640988170c22266c53782c109723dc43bb87470e6a17fc81081b30aee137c17c8241102a086c1768a5d0a2601ec05883b1071e34043b18cca83d70b1416d419b8a86299452185ff133615dc25c88171026044453585dd0b1229bc1608f710ede1ddc3b887470ea61cd40cd84df0c2a185c8108129081e11040d98dbd0a02369a0cdca65133629bc1608f710eea1d6437d81eb033606fc1628e7e833729ac53284f714ba13cc268819a83d729ac53284f3148617fc0d784dd0486086c27e86130d95066e0d581ea805b2994536819b005a02440888813102e290c308899b14de0b0425c85ff1ee21ddc3a38735204206cc2bb84df05f2090440a82ed14ba144c03d839f091202c424383b19b8a1d8c753439f8162266c53782c1102e204c1628db51d5a04141cf42ed8aba178c7b942419da63aa474e881f1b8d02460488a428383054c6f640918c72181452783d10cb20ab43188a2b029a11cc38687150ee21c8c3b086d31df100b60cd8a65148617fc4cd8577097229b43188815022229ac04885dd00e2070c016851903be12ec12081c109c22ff46d0872f0e66023c3b8875919f21d4c3ba81770c2a3dc42208a6f05da295a120ca650972266c52188171026044474a8c071b4e023c0828cff05c205dc053824109120bb41cf8a6f1d260e1c7f2424194d6290c2378a5708823a5a0e0ca6b14ca290c2ff899b0aee12e40888219043609040e08a6f0c9e1dbc3bb87710e8e1d4c39a8615081e137a0e0ca6b148618e4176808f08de295c2208d10805b17fc2bb84b9189a312c74e8dc7011e346410d8e8909c20704397802d0ee20c2c3a98ec9081e1852176c6390906195c17085c7011d066e536881507620bb42718e77180e30140df8f250382066c734802d0aa63d3419e8a5d05ea131474844e38c22290c40b8813022207542718071016206fc7418e7d1b420c7c3b144e383aa18442798a65148617fc4cd8577097218c440b881302221b3431e8a6f0582193c3bb87470e6a138c17b83151312070401280af072a0cf45278f53146d26267418da1103f03143b1c10505311b36318899b14ca305473e8c130382066c2a9863d067a29bc5278a3705823d4c327465f8cbe0052280c0c5073d0bb61d884f31486299440a881710260444535809109ee140452e84bb0d9a0bb42f687628d9b299427b8a5d09761b3430984d11d091b3625d8e7d09a317b47b642ed897611bc2f6848909a23db436682ed1d06368408d830b018a0e7c74047639eda090a366c4bb0bda13447b682ed1cf6366c18580c5020a0e7c73c43b194ca29b440b88130222072c26e83b10c221b3474d8e8d1d2a369c749811b063e0e347ef8cfe8d9b13cc316843f14ca137452185ff133618c410c863d14de193c3ba87590df61b2e20a83d1149d19be0c3891c8c7b181427dc5eb0c4d0ec653281af09e62054535809109ee07ac0d58a5c8483332c5ce8b9f011d024629086cb012206fc088807b048213ec1d88e9c89f72c7453589d31b322bba1d8c111037e148457a824394ca13dc52e84bb1cee137427d8e92848304440df8241163a29ac4e9903115dd090612181d5016204440df82411026205c5328a43133613fc31e8da11d0639f4082861300b63a14337846f0ea2122437a83b08c7b299427f8a4303aa02c426e821b09fa184c31e86cd024a04146c946cd902e204c124c05b0cde1d4435782488c7b0324688846f093e0b8227ecd011d420e347534241822206fc27e863d048236ac14789888c7b06d457581091b560a3c50944fd9b4239f4147810913f913ee2f6830b05be1342121c111037e14841218b1d14d6274c57781091b3d090e0888631037e14842ee824314ca290c4cd85f31b8e3a2410d82191a3240cc064843f1cce18540b287550eca1d8c3668eed14550e7e1888ba2848706fc29089e6848304244df4091837e02441cf806f022a18f44ce8a671036207c1208e9d09f613f40df8e771d2a1374749830b004e00ac057811319fe02e44c84241942e090c120821b1332164427d82991d4526667698ea91a320a640578311004e0c2c764463d80de18f47bc812d022600ac011830b015e26647188ded02ce33fa4ccca171e5240ac2c88ec31a1e137410d89ce873f02440df811100f602c431e899d14ce206c40f839f1d3a13ec27e89919d1a26446d3439f822218f440f881b14ce02c450b824104360e7c2c884fb1d4636f44c8c11b05310e7e0888a45103e206c0588ed31d52371c8198d19023611bc0638299073e28e419e847b06dd18f631e8aed1ce918f650b8aed1d520a046e34091837e26840378091205204ec0988e311b4e05ac0b28cff13a237b2048c06f19a6285c048863d1ef204b44ec8112812313e42c88999186630c410d8d0f011f02bc04780910aa518f603785591b8e264421f813b1cce18f44cc821b02ca34644e88e168c7b177431885f30c7926464c8821919be0b2c75a49919db2371c4c89033088205ac4ca818d1e5126860df8cd300f626848148e9d180a))) (q (ReplayFast.packedGroup 6 0x26fe53782c10c9e1de433383819f822472048c02d070202424ccc3d113230ce4238475d8c0a07ce2c4848309d500b601681f30eb7183424282e08e2738540b28dc48a6f33c40b68cca87c7074c14c425983ce147212bc25904ad0bb6074810c83e707cc535899b14de0b0453282ed0aaa29b42ee8f7285db29b40f98a6b133629bc1608a650bba14dc1768a5d07c628dc37ec5ed0aef0bcc780453794d617741608a650a3214840f185ed073e0bcc51b83e38ac23dca0fec43508660f8c08641f39ffe00b20f7c1e7020b17a428e402d94da00b408281f314d617740888a65133615dc0f7853709ee29742b58a6514d613dc52e81f31e461bf438981f314d6290c2c4848314ae11bc2208ec5070e0b7c0fe471394d60bdc26e8e7d0c26120c23789908dfb3c8c53282e11d0e16ec26e8f0105be3b1a29bca6b14863b7c6e38537081e3b64241846e8a6f299452185ff09be3eb4241875b14ae0ec62208614871707c415541ef8bba3c8c5328a430bfe04444cd857714de0b0432787770eea1d747d6870b03de0bec27b84dd14ba14dc1c5838705be07f42aa8f7283fb12ec78083b10b7a07f42a94537933629bc1608eab1b7226641688d0d02d6394217dc5ff09be18542078dc683e7079c29041ef933629bc1608eb31b8a26641688d17036705ac73241078c0a0b82082c631005a299452185ff133615dc25c88191026205c40a81050c0a162431e84f303ce1474527807b0bd20f4405880cb0c5210fc37e82f705f20bec1ca8337067a1cf451b87130e223da42b08fad1d7614dc2708f8f03e607bc0d9810685c3162427541058c2200b4521811105c2041427989be8ebb0b0411f8e7f0eba3684168816b1c4d04164cd8a6f0582204c40b8ea71d663b446e281d705a20c7c08289991cca0a6405a8d1685c3266c53782c114ca193c3bb8fad005a290c2ff85771032205426f82f705c2274403d81e7137f26fc31649d181aa121c23189cf896a293c7a9847b146d26fe231848685c320644cc82e09343050c48e42e185c20e4e2a383929333206440a80cb04af095c03d402d903200b24c8ce8509ba3b12331cea70c263b5a16fc2df0615041e08281070cbe198a4c4c6331ec514060238500881718dc20548cf8c6e3c7a40fc2b51dcd1eb63188f0c811f0124047424d849a407a3b8c4bb20291bf625c86fc8edf2d3c5ab476587923faa3b1c3391e251d7e1588fbe82ab18dc0aa475d8af23ce23acc4bb1be50ece06183b28eaf15647aa4751809e3cc23a7c6371df91d2625c90208c9f18cc327441d8b9210723a3c6371c451d1625c8c3c8e7f18cc79d473d8c6a3e5239dc2af1e7d1ce63198f16854f18dc15344c7896e131a07ac03301e9137e25c84de834f00d40d341a5806a0692173c03705cd026e018809a812f00c404b40998062026204ec0310139042e021810a81f300cc07c40a9808202a20dbc045036d03ee01980fa85d300dc17440f7806603da397c6371dc50bfe02382fe8603011c18042fd808e0bf2181c0470605192e319864a89c312e427046738ee219ca391c7710e5d1bde3b886f68d2f1dc434b46a58e7e1a9233ec73f0cf91ba639f87388dcf1cfc37446618ea2198236ec7510db91a163a886848db31d4437346c38db21b0a35cc6d90d711a5636c86948dff1c8c37f46f18e461bc234dc7230d351a4e39186928e4f1d1c39d47198e8e1d12385c7590ead1ade3ac86b68dc31d6439346d78dae1b82375c6d70e151b6e36b86ea8d631c6435846a98e321aa2353c7190d4d19d63af86da8cbf1d7432f45b98e9e16e2339c7490b7114de39e853680b719d402d466d8ce6016a335c66d00b5198e335805a802b198c00a46618cc20052387c2b9029a0a942db8633054e14d42d9852f1e9e1dcc3b2870f08ed0a8e31b82a2855718dc15542a58c6e0a92154c6370551190631886408e6b18c477244758c6a11d2238c63508e111ce31a847288ef18d423b44c9896e1322265c4b70995133625b84cc84bb159c12e473380963fb238ac63920211c3631c8d608df7159478d46cd8aca3fca23cc1f708f11b2e31c8f848d5718e47a1465d809a3cda32dc4bb1ed919660258f788caf00ec797463b83be3cca27ec6391e2906e602681b8837701340dd41bd809a06f2185c04f061513c631c865a89df18e432c44ed8c721972275c6390cad06fe02681be814700e4051419f8982067a171c4bf05c503fe01d80fe89c712f4278410f8096043a089c04b022504460258110815f0124057410d80960432269c4bb09a5135e25d84d689b312f427744d5897a13b2268c4bd09d506b601e81ac85eb00fc17a43b1897613521cfc4bb09b1090e3189018848300f46c742238ac61eb2110c567119d07ae0268f6a805b29b40168a430337293c2aa86310ad615b452e8a370bc60ce431d8f3d1f29029e0a68f191dc100b65328a430bfe266c5368111005a066c2c48a6f05823dc43ba87590df60904279862d087e1b2c0888a651486066c2c48241133629bc1608f710eee1d1c35586110aee205c409831509ba07ac7468da70442075c08280a683d704445328a430336162412084dd062a184440b881303aa07ac03881bf131239f20f5c11114ca290c0cd85890482075426e82f71336150c2a385ff0aee205403d8223014a02dc1c98a6509ba0c54279862d0c22) (q (ReplayFast.packedGroup 6 0x26a711c1dd037d37ce0388075032137ae09c819100e20a826f2c6051b7316242774db780e60bd26cfc5ed05e9337e79e8474971b01bc1e64af582820a92537c20f0aa5295e096810c948715ac1cf4a2b84ce0aa22c3c2b91ded13665c683ae88af17c451543878cca3782131c60f06120f6c22784328337181c26c402d805a066c1748a6f04c60e1c527441586120e421c3c5eb070d098e016819b05d229bc5278387005a066c1748a6f04c6290c2fd8cdf0b0d094e284825285d3182c2c184ea8337066c174848308fe29bc5278a4314da0f442fd85db13410ba65368a57005a066c2f58a6b082a29bc1748a4e882b176c2dd8585090a290c52783d10bea110422b86f90eaa105251bc3d10bf628ae2ee89a19dd211c4294852d0dfb3d2c6f0419b8336120c5378a4f08fe290c2fd8af50b0f192c15c8a2a8337295c0168a4f033629bc2438263070f29ac53682e98be2177477489a11ec1098e1ed802d0c1e0c2417484531ffe10e4515812f029a04340748bba833729b42428a4307a23ef413186fd090a290c30586390b0a12f40cd8553070e0cf42688a370a1228e42f18a5c84c70ab440c881503da28ac0a684730e2e07ec0fc8fb307ba1d3c1318f26882b105430a42e98c0e12f418483db1ffe114c1744415882a13cc17b84d089b3142426884d90a72161c32d8d9f037136967a48de09b3f065c2694cfd9bc23ea41524c3d9efe11c22dcc6ff0b712bae2c1860b09c613440ef852294cb0f6c2004a1782ca36d23d6c10d0871115e3328de10aba17b452e43ab83be06e2186c76b1bc10bc60ce81b885d3176421c80eb169d00b60168d9f0776293c24487ad14ca3b4422b8a43142e29ac5758a6d09860c345208a3707560bc437a8ebf0dba0ba250bc10719fa29ba22bcd9f0f5a00b45328a1708ae29bc7cf8c3d14d915de2bb87729b3f295c3d6802d00ee01cc48e81911ef9366e17386d700b5366639187528eb314443ac4d978ad20bc47804b1d811a02ba576c0e10219204e3328754805b299458e8a6b0be6204c3d6802d051a2bb450b8a6f1f3e1dd43858a6d0bba186421f8c3c99a7205c3124c3d949e3d4c51b8ba3876a11ec2554b4f825e04324fec3bf0965204e3d6802d14ae2c74535881314de285c52189fd088204f476b4b1d987a1eb63d68a6508fe120c5378f9f149e2bd63b98f6714de334c52149e3831e3c4240bc1e90a391eb63d6881714dd204e5328f9f0ee619943ba870b0bf20a345358a6d0bba26fc40949cf8bbe13dc30b481795ea29923d6c7ad090a2e8a3d6ca4f090a290c53686050b1213bc1e88a650bfe0ab44f18a2b0bca099c3d64813969e185a331c5e50c7d15de7b3847089ff3aec388446d8d6219b222dc13501fd0bee4ec847484a715a42bb410581ca03fa016c2fb005a0454037807514ca204c40b8ea7020a29ac2908edf0cc6075c27f813b026239946e2816502d605b470a8d171d660234057822b042e3a6c06082478cda1ac4123410594ca00b412982fb020a290c2ff846d020e18b476b8a6f09e615d47cf87771f5a137c2078dc5025a04ac32c8e651ad638540ab891c820b01d4082845b14d614844cdc6631dbd0bee129802d00ea299458e8a6b0a4229b42418a6f1f3e1dd438587771f5a15d423f8a43149e17747a98a37076a11944cd89cf025a0bea58ec253149e29942418a6f1f3e00b42368a6d1ea628dc1da818d139d19be23d84b484a700b452b825314862c7461e8a6b08823b5c09d866f1cc92c761298b1d1747290c52783d114ae1bf653584410df92d3e4cd8a36963b094c243802d0c0a352a37ec91d030e050c5d1425394ca00b403a810514d614843ad8a6f1f3e293c53687730cca17746f08f530aaa157451b86fd14b90416304807508be18b40828628805b29940168b1d169e30545378d970222290c5768dc5149e3e7c1e88253081e118c76b4d97805a2d3c7ff8c1514de29946248c471f3e2bac5278a6d0b1a3d4c51b833d0ad2363e0fb85529ac311ec17983db089e17b42004aed95d62bb451b8c4d876a0cf42b4847b1f012d3e5328a4f189a29bc5a78a4319fb3e7c66fc7731ece334e4d0873e989b120c58e4b57876a0cf41c842538bfe1ddc5ab877484a3094c128807a96af3eb475d8745082a13cc21f862c963b00b45328b57189a27f46198b1c989b2d5c61eca65020e2c72619c58b0d5530561618bfd8b1613b25abcb4f16ae11bc5218a5714d6293c2208a2b02a605347074b57969e2d5c0164ba388e63c1c2474b579e42121a5a7ca65090a2c765378af5949e3e7c53689a10e4126fe2b08de0933713cc27b8a5d070315a437e40918c1a13f2016c02d1336299404889bf076a28dc1c08aed142e29bc16082c51d652bb65358a43149e29045364aeb94d6299452e851909ee3b7a520c5dd147315844cc89d99e7a37821c0c48314de293c16083810c9d26fe048802d073a266c5328a5713b227f44df8a178b121aaa4feca5714d6290c23784411dad27661ce899b070627624f3c0d70321276652b89bf14ae29ac2428111148611bc527844107a234446df848d02e21c747b3847293a3107c2374091805a266c53280910eba29bc160864f076a28dc52783819ea629b2048c02d14ca0244083899b14de0b0432787790cce295c1ce8380812329b40168a57073a266c5328fff0122) (ReplayFast.packedGroup 6 0x340467a83ff1a220f9c1fb8d0b086232ea215c56b1e0101e60228cf9008e34345b48b6500f206f4014819d0fca10ac70d810e8fcb011c686804519f201e40de80291f0234447928cf50bd617b480c8d0107fe3464194851e87ff17b42f587e50c26342c3f783ff04e232ea7c0c1311f0101e60228cf91e4a33d40238d0d00f201d48368d11084a0c2c015810ea0db011467c81dd1a02077c68c8075087e184c31687ef04e22bb465d405180a20154096813119e23444836844ca0e7011c686805100aa103421284491a211f9630984c5116d10c613884c50fc910ae21584310bb1386e03b80751c3541c60ee81bca0df0384095810ea0db011c686848b1a1e0dec68b506b825604bc65d82711a0141a609980fe8757138c1d584d0a0cf0e7c0f18f00a0cb0f4423b5063a08a3782830c5a705b218b282fcf1100f6145c316505d8bfa3d3a82dc40706ca101282cc5fb07a226822d4c2610b4f16a429c85a6a0af15941e2859ea0ab17d422090539bc241464098614a09f09943018672a09b0c247669041087a138c39981df005206e2825c1091b21412617b839d0721411e0978110a08b1c8c3b050438ed21c642c950418612183c2194fef984e3fba81fc5030c292c862f68b20a07b3d3c29782a28d5715f4355503b89060ba281cc6f10e55358e2b1850f1ac53aee7b4876b0c81105e2d785ab0b5a176c7f48ebb0512105c146843f0c51239e47d85e511cd40de17982229e873d0c3ba50358ab21902819c5591bc13d5e2ac85268e6f3d5c2c9450d843e06d439b86c305150bc628682f109c540c628b805d00f53cb613881a48c433cb4185461d825e188430e902f821e03b607680eb0bb140b604280c7014602bc814c33d0b1a363a07cc0dd01f10f6629c854706d90dce28e83d90a450dae1b9853f06d540861b383590aa5407e3648688a03304bc0ee82a0a02b02ec018804301ba19ac34186d782ba03da1ccc0df02ae03da1c9c393073119fe17386d70cfd404606c83cc9fe701bc2374fed86c20f327f5c35507993f962dd85c908093f7e29c854706dd363e2b68d8e9f8304ec2374fbf8b223b7a7d7c6230a413d562ac8f549f2f0c5461343f382123ccc6df435586aa0d8c2a943e787ce0fcc2ec4f9581ba03da7c2c199035907660ec81b8812f003404b4f81884a043a7bec62305413de606f815b01ed3dce04380a29edb1a9c3444f6b8c1a13ba7b1cf4f1dea0a8a7aac7431bc13d3601f8f969e871c2c30b4f3f96c2131a79ec5b305453cee18e8c2e85bf0c8c16f4f398326069279bc38d09c53cce09681109e63021c0a84f2f8af23d3a672c17119c93c7e0e88f929e37177431f4f17812e3c5633e86869e270ce41a84f079f263c1a786c5f10c953c1e38484489dfb17ec3254ef98ac2190277bc0e9021d3bb62d8852d08e13b9e13282889dcb16ac6f04ee183e23b82771c5f111ad3b5e7d0802c9d9b1614307830909a13b0e19a85229d6b0ad40f8874e9d5714ac3204e858a56378211dc1f7047527ce0a682a88d371624276410382061a6c4f94af3836a3e7250dcf750aa527ce54d895702a6050470a48d79bc23d24325473f829a3a1220ac5850829066e2f4819a8d7b14c4238469b82063ad4330c1531c2906c630284f0820700b40d8869b02062c0c594816195e20f440b08f690ef23c3c297875f15710f6630384e282c30f6439f41038d3606c40818497005a05845828ae3057e17f435e8b010bba192c3b986650cc2378235ec1090bfa0afc501826511ae3fa4144828d08f617ac56986290ac2181c2938afb0ec215d435e48d78ece1dd429385251e1d090e2ba8eab0eea3c3a0b0c1b10d36090c01681610bfa0afc761416195e60f44301897f028611cc3888f690ed6058234dc47f020519862b0847b15a5149e2f28de087b3050c4be43af9e321c3a19dc3db0871058650d82650bca05843a641b18906040a0bdc26913e505862938de0820705842438661165200b42fe82bf161e2c0c46988d708fa25f41a38143030e0ebc59287390eea1dcc3bc8fe91ece1a6c333847308ea05ec0bc8491091e16dc1ec83d7067602e408181b0875f0d1c01682bf081a184439c87790d36199c0bd81790922123c05c8103075d19860b0802d0cc22c1415f87390ee61994764c663140519860b086609d8b18040da821f1f5e0a1a755c4b90c021d321d7c31d075e3f1c22446619d5600b40a98eb51c060afc148c2b1157506c618e83af0dea309c330829103620a1a755c2ad005a3aac2fe8ec39d163ad60a6814312613aae50d897f15760994750c1431d093a460a18e8b8e42192a744c16502d236ba740c2691f3938be2dc841693e709944f94aa38212180c7c74161805a058457b8b0312ae061c3188aa31536054c15881411c052a8e15682c3153627140a0873b0da61a6c0bc8109090a2b8a0b0c47d068e00b40a98e2f1bca3a040a18161161e2a8c78c8e87856239d20b0ce810286380c1588ab902c22ada73ac269054938be01682cb058638bc0a18e75030e377273ac6351ce93a1678c82a49d0704c40884e81926239ee158814d1c0539d658789cb1cea2a8a717c4851c5d39e61dc80cf06d939d678c873a9c5f253447b89311c4f0f44379c1f10ebd05860c381430bba18fc3b0876b1efe1a4c333847502c23f04247833b063a02fc1d786f30cf2)))) (q (q (ReplayFast.packedGroup 6 0x3b8615a8fa88e030ad477046c38d861c0289dc3090c1e16141d54e5f9cbe36fc0b28e0ea2731b3c3ba903c8dfb15c437e5137a1be1d1a875c58121d544d67308d6902ba32a2899c1411bb944c62b283b7220944be1db912d867a0db2895c63f22531ae43b65127829a05044ae51258ad20db2891c60709a14486026804f09c5440e2b79102869f0ce41a7511f8ade13e42f984e0a23b0e9405d85970a5a0d3a88dc4f90be6185a887c4b9221d4466037907c802b1aa400a511788ee445629a82a6a0e73dfc7849072a22701dc03a8522a223442c36784770a621d32887c5ff0e9944362c49100a21718dc38887170e9a3ecc29982aaa2030cf48805109828205344ad440b829a0ce42055107876a441619e836e9b3306d46cc510389f21652880c3b5072d2c8e2818b22a1ff022405145478a72151c1b450fd8a12135630384d4a1f713cc0d084d29e8b3d1423b5067a0ce14847804d998be615bc27c84e11b32185a2bbcf5d07a215da87cc25b21ef159c2d250f584d205341e88f0b1ce943ce27981a10aba178c26450f182863d82877c60509dd43b627b821ea1d707dc2b38552a1d30534326864b0a5e14b42d8840aa1cf179c28190e085f70ce417d4da59b4a3d3a7ebc3c91fad3ea62938fa90e8d439627a821ea1c7099c57a50e1851e17dc30b4009823e00227f5c0d31fd540c628a9030931312e44c450d38ab243821ccc30f07311b9e02386e685e3172c17842438c66090a40fc637103d434619090d08dfb17c437e501582324052286c6010a191dc629d8770a0bb15c482e46dd86421b727e6c04b1f9903d609080f48daf047c36b4f2d839e3cb27d7c1e91f5d273e2f989cea15b078c8694341827642b20fdc34103f504f60f4813c9e73071479c42538bd2094a3a4c5f90e911d162fc87448e7718dc39d5081818e4202028c04100a1154629e8550a1c3369482e4ff782463fda86fcfb30eda18fa86ec6050d95436e7b484749e0b11d47828f4ea1b314942958f6289af17b426b50d78086047461350d58bd2134a869c4cf035943460eb8129184d1b7609486130899002e01b86dd184e002c17350cf81962c72866c0d306c23dca575caeb0a3142f606990bc83b3065c0ec50cb8afe0cf42b285528697158419c834a9f9b04b47e64fcb84d20a2c7e582a2844f089c864c0cb011d10d62e085c90c51107621a8609083a10ca7f9c6390b1613ac2e38552847b01cc7f94235847a152411a50c78ed21ca426642ed825a0bb27a6c56503ce16747a683688dfb177437e41fb813e024e0fd80929f2b045c7ca444b9f261c2422550c380fa430a862c519164315a459050c381660262101c2030aa50d561aa80a2a183032485550bf808e3fba85ec35d0145424e06990929fa701fc85b4f7d82b601fc05f8fd3216d04f609e8f7c885710ac0d650bb86ca028a85cc58b1f7a41c411b50b7817e0d2404c50b580fe0262278c60d090a13c2859c1e900f51b26364868ca163143c2b185a08d3f1a7c0c550af810a031c05150ad866212a42374f97808e3e5a855c019003e01ea0ccc19904d9407e80f80faa15303fc2f580e4a14f1824303830a8733011c16e8d9a8117047c1cc40898112022c2a940098066062c34f86a10d06309c00480f6a12f00cc84b46e58066048c18e90968ceb00e4067807a85fb0c3c16e82fd05ce19d437250a587260cf41c88fdf21031634840422d8bba3782113c227045a154a07ac0df04e203d2851c49b03214286336909f8d920a527fbc0f71fee111a84ec3db08a617ac20346e78dce3e4c00282fc9733103c5cc509b811a3d7a848cbaf09162eaa7f8c0b516b528462c88bc8941f174c2df82e5080d283625d84bd141a284427c8a0e97d742447f88beaa133049c08f8b78a12f3e4c34380f6a12b031c840c085015d28568408a14a1270d84051509183a2072c5ed508f8176030c59d507fa0fe2592846c01d00be028a845cc2f091630e27e7c3271f9d4226616848b186d421e5bc848b16ed42165e4815717552dae5ba840f16d541d662586e9897612f43749075210713e4281896aa10313d450c4aed82562bb21ffc4bb09820ffa83fc4bb097a258427b895ea0fb008c0514bc5898a2f1283dc0a3004603fa83cc5c70ba610e41bd8436a0ef312c61d8613182541d625d84bd12e613dc4b65073855241b629a8476a0d712ec26081e303593fb61e884729f9f12f425f841f06151e1e3c2878700f53e0661d8c3109162f5a5b4c35b06560bd23f7c28117151ba625d84bd0ce325bc4bd84f512e9187619580d306ba0f32282c4bb097a0194031851c89d3034c7f6446d88da0912218c5c70b7e0ccc7e743ff83c206b203cc07700ea147202ac7171f660a92028c04300a2332a029c671088d01465b48b65008e01146868cf900f2139c27483ff00a2189431384250c3901465b28b69008a33e40238d0d00f213a41ff80ed00a23e0468840518862130c0228cf9203234045b28b69008e343403c84e907fe03b42738d1909b6015402986130a0a1ba4384907300a2043a218c04519f240646808b6516d2011c686807909d20ffc07684e71a32039c67a84311a22184c3f7906b1c3709c43f2c0ff197510c60228cf916ca2da40238d0d00f213a41ff80ed1f010ffe0238d0d008a33e403c84e71a3213a45b48b650b8617ac2f6901901ce) (q (ReplayFast.packedGroup 6 0x12fc04680e3005d46d60ef81bc8fdf1fbc5df51b38a86153416982c7046d46c65fa8c1ca35f46bc5e34f3b9e760c8418f8c289e773cec61c4b69897612fc5b44bf5985e13745fa51af977e13745ea51ada35a312a863c55d0bc6431c8094c19897a13048384be3881e112a262cc19098a2f8a8d6cbfb09ba30928d5cc4b183613145f6507d88b611ec83e51a98ba618ba3dac1e90b8e12ec25e85bf102e1ed48d04eef9dde469e0ae815916d92f960f3919497c32f9459a834917c146962a1853b05a616928d1d05b05e946862a1853b0b4908b6116861682fb086c0be4b51970e2d440b58ba08377077c0dd4eef9dde2dba8cfc5c70b7e18a28cec35d05e92fc625e84bf084a0c2a5edcbdb098a2fc28cdc47b05e92f165e28bbc89c317fc2704373866a0dca8ccc26704e9465e5f68c1304e22e0a8c4c1df03d5455625d84bd00e601c428e4f39852e1a9479c51158b223012508cbd514222f02006c00d0dad426e074909aa1bf0cd428e50db866646527e1c3311f85410e7308ed509163b3a815c4530c49406e2b085dd09f2410c4df4fbb8a2a145c03d4fb18bba406a7ccc57f009e012419e8f989ec340ac7334e85864e0cc41c84b278586120c5fe4b258cc644a413d4b01843e1a9a55bc24b042929ae87e856b0a12076486a49d38eb62a324bdc0a30ace0222467c33d05d64552296c269119d13c65808b2509e23da43b5852c89e32adc593897b028a13c44bd8145164e0b0c53589d31e323f8a593c97b164e2adc742918916493a1655b8b271ed21de47dd8a6a9d033dfc7b04b13a22a3c72577c2c31f6114b6296863e94330ac4740452f82ce341a296c5e514310aae1e8852d20da0aac3b9852f1e9d13c623983d109e22bba192c32506152be62fd8f4e92cb259457c4aa582123f2a515c6010e2d25964b28b12941305145154965954a28242f2826712ca051486f8aa5055214d47424cf399e60aa2742d0db1d0946167d9876d0c810d4e0f89184869b0d4c294834ca32b12f425d851e869f15841a7519387a23ad2742c76b154a2be45898a0904ce179474286d3154a464c15442cd8abe0b328c9c14512c93ec60fb8fb0a323325c0ac8e32a31f15842934fb18b163ec279fc087005d27ce0a689f30b6e11ca4e7c3d1029a11da1d8c5f50761204e2ae8f3f202508b6409822c8e8b0bdc27b87448e931da43b38fad0e161d2413e89cea31b2a7c0d38a52a317069c51d5189828a3d828c3c5fb129d461615a82a6933b267415989ae9e7b1934325852f1e791a9635286c68b6705046d285b319f9460e2b8864c9c5f18dc13481090c0638ba467c109119d414e2fe8f40903f3dfc784881ea09b1614826501b8be6156427c90529f6b1564831911e9e87046c8504e8b8be23d0c8a24b1b89f213d458d4ab588c62ace2f58628953317a42be86050eb12a2e1c8892f864e0c2a353c92f15311236353848c93e3091c0e981d50c2d16c62b085b10b5627644c847598ac6143c858901b0eb2167c7da8626925f27c449781431566198c3b08f7f21e211cc55a83d115150c363908f611d1619347b485ab0a4a0c32859c33321652a2e3ad8a8aa2fb054c8be5181867215da8bfc25b0b4d45f60a18e14a2f73f7c1f683d8a2f30f6c2298436a2ef0444086860901d945d627986a8a2e70ce43934f8785723e1a8a0c4bb2281098e23f8262a25f15948974faf866a3eba8a9c5650b411c5e13491531fc514ce38887170e9a3ecc29982a8a2e30f148b7c57d21f14476060911ca2db3d9c39e4af584d20ac457a516b8ade164a876c50312e14116809904521d945a6076810ca2cf0ac48a44fe384d23f8a355c4810d5545760f882a2887b183c21e513983f206e2836cef31ece41b2870c6851f2940fe2b88592943715fc50d4f059de6438a230c4050812118417a4f0384b6458a354c5e121c10a1e13481451e060a1a353c43f08011a262ef903e850f0aac29785351e0909de17284088397113c23f84aa834f1a9c15981a70d523eea0d3c2b304d217dc89c870b1fd21adc7b1828f0bc2438413b827505120a1c0e581a70d123e548ae90e28477163411d41a78326069a874c44109193e1e3878ef521d11aa63b98ef30d5239d23bdc1f70b02093c11b452d9f661dec3698f6907a23d3c2968476940f0f147c346a9940e051448746a78bee17747a041a78d521a9c0db89cf034d45767d9877b1f7510f6184843c9f1b15fc7c650d98ace3f527a0c269056643646f08f4122b908e60fb8238a2cb01c403782a09f0f15947c351638ace40128b0c581077a43e28afc58121f13b9e1478ee6a2bb43646d24f418ec214bc7848f408af707c48ab45078af6183c28384d0a2b743646d2852f22ad45261348635229145662b385a0a2af33cc151513f8af644fa8aac30705c504e609c8190a2a706d43678fe9050d3e361db8f8ca2a303b4089513f8ac644fa8a7c57f0b4941b683682aaa29b378435ec7670ec21d347bf86bc89ff04240a18f8f09fe11ca8a5c1df037d45260a6910b08ee3c2e29a85311e161d3a885c2b104d20534885514789f2137a8a2c5f11f113d762b88f5ca287096c37d5141897a1464625511184ce09ea7c3c2551f0d359e0ab8d669ec70adc2bc81f11ec53ad60a6863722223ad289fc5070b4144f62b382148e9313dc3a44f2f856e3cba586c5031619) (ReplayFast.packedGroup 6 0x422c04b8b47185e030c79d8c23008e00c4335868300120fec0298b81081a1ed436b812f01b6043a04bcc23008e003c60d8c4116d230bc061908b024e3cec1fd8b81006608a2004cc1b18822da479d800f097612fc50a80970012092461c8c2f168e422c06183fb06ca2e0417a80330646308c023822980a619ac3da86830452022c5db42499836310404b8009001e28545b48f3b097612fc1fd8249181e303459b8b730916030c1b2803305ea0c8c605804700a619ac20786831722022c1148ba48493306c6208b6907f61b7404b80090b8e16fc315800f142a3cec1248c4118360fec5b4800f0c2630a45bc8b3d018636dc12c866b21221a0c04546139882306c1fd8b69001e0604309879d0916421c59d83651b6e42bc8429091142222de06f90968f3b310460d83fb16d2003c12c89650186284423d90af16751b762e385bf0c56150c25d853b097a00cc5068b79040e184c2d188c68493306c62080970012171c2df862b16d2150c25d853b097a01041248613116e232c2cf91ba84932cf41248b5c84b331040078c1b0cd6016c34186eb0dba2de459e808b1b6e2eba04bc09703aa075c0e88bff040e2f7a04bc1c3097a130460881c9037a2fe2004cb7f001e02ec60d8c4116d23cec04b825907f600245c04259801e306c0ae83fb1701025e620800f1836025c12c815d07f62dca12ccc1b18822da404b8b7f001e02ec01885c70b7e18ac50a8f3b17a242fc605409796fe003c2e385bf0c56285460d8c4116d23cec04b825907f62de212cc00f017600c460d84bb097e184c4b2825907f63f240238b74812f2dfc00780bb0062171c2df862b142a306c6208b691e7605745e880970c261e747f74097812e307a5e8c4bb097e0c8c17a847b20fd2dfe0078a15183631045b48f3b097a422484591c5210e2dfc60781d7012e307c16f842d202a2e5204bc1d7001e057405d8031008e3e5c335867b0d06025c36b4b7f801e306c6208b6921164714843815d211202ec0188a151e7600fc2458c0d03ae2dfc5cc8c1d008e19ac34185430a963e545c9804b21360e525ccc00f183612f416f842d202a2e4a5bfc00f02ba306c6208b69211202ec04a909116fe30741c68c3e96ff037c0239096918f231c8dd88b2966b2cd41ff8b3696f72ec40ab8b7a96e30c741d68fc7088d0ece25d84bd232a1474308858f07652dbe093811917292d96023804517e528560938a13824a303a508c0c31fe12836019803516e11ed661c8b9918451ba65f791bf18110cae25e8a0d065646ec2818a1284930d94857400f801e09245eb468583d23cd2124cc1b0d0a09242e385d316ca03246238191071a04b421c8c21090d1a1662086818936311a33bc4bb097e0cbc8cd4501a22a312a124c2490952473a124c3ed07ea09242a1854b0a7612f41b7832d093e113c16f8390865b033c8e6432b897a285450642598646466a03ecc030dd1003e0078c1b00fa09645e3832b097612fc19182f5097a0b7c05285430a960e5c2168b8b065a0d945e6432d868e152c29d8b3306de430c1fd867b21c22dba195cbc706f62f4212ccc1b097614ec25f832d06562da406b919d04b20bd2196c0a5183600fc2a1854b097612f4196832f2396013c16f839708fe37cc28f87b51ffd0cb605285430a960e542a1854b0a760e5c7e7859f203a41d203ec00f18360cb403e8c31097612fc19582f5233a035c5b4853b04b3441c5bf8190815312ec25e825880fb12ec25e84bf17920cac5b4919d05ea2ccc1a3803100fa02cc04c867b0cee1a0405482170a0246245df821b178209662ce82588a031a1436c804117aa0c542808bcb07ea2dbc7ca8b8b14222f0c09081d7184d284660c8bd5062a0bdc8d78303081a411a280c3150082174c2df843f21a210145e183ff177a074486b8aed17150cb617b80a50a86152c1ce83948493174c25d84bf0b7e0bd41968404801f306c0a98501186e2f348ce8bc9017201041f683fb1796468c5b78e5902462f54019820d04122f040078a11049130de5998eef07f62f32280c1530a0230da811d07709e231166259115186130de60d80a5188230fc61b4c218b8e150c6104c3f96d200fc2a1854b0ba6175425e804f05be408c1cb83fb085a03ba61bcc41014a152c60d8b690a860e52610c2cb09dd300e2a1853b0b3d2fa60e7805296ff12ec25f807700ea01bc09d8b7f05e914060528c1b0a86152c25d84bd097e033c8ce850106460b7c1cb82f508fe3f3c1b28be9032114062808c1b1882126c1b2847c97d301d45bfc5d30b7e0bbc2028133215603fa280cc1b233a308461691d316fe00cc61f83ed06ca468c61b8c4502460834104847d17d2300c24481cd0b2214028e9c3fb187d47463148be58a8612ec29d84bd0a322f942d2519d897612fc195919c9027178c4094db7897612fc04383651b6e42ea114c04b01d208a28e7c0d7239b04ec0c851cb814a47262a1854b0729471e0678190a347174c25d84bf0b7e0cbc8d151c598360fec6204bf1864e2fc28e1c5c70ba64706025804f087146de09b8f3f866211ba352c049236d0c9625e84bf064908a626084bf00723cfa0f5c1db045207aa0d2c2970d4a06928ddc4f709ea13c25a6d1bb02ca059c5a651bf850a2e428dec4bd0982076c0de47ef8fde2f0a8ddcb8b02e22d528dcc93702862a828dbc03b0982))) (q (ReplayFast.packedGroup 6 0x3da43b585270fe911261e885b91545043e01f803b213a0c0424388ad00d2019c3d38191030e0c0401f803b213a221c00c8069021e412c41343018032005c0a882c31e4211241808555007600fc034848900da11bc2018067032200e401e847d068e2c842c581870cee225c43984411a7632140ad8dd48cef0064034810f007200ec0c390271ff6050c6e68dd51bb205dc6c4838d1ba2103c17e458b807200fc3cd87970f1e17742ae90550a0644bc3cc45558b163daa224c30108923c844b285dd0f2201a403381910072006400b803d00d601b441b814f02821f7c13381f704422adc45385550ad6024467e88a30a46043c2818d7f02da376a180c3011156112601d803f09fa30542dd85c90892125c203430180d2019c01d8039003201b424481911e420b0c3d088df030e0244237810f110a110469d8c851c7a36340ad81771baa0c0467545d79f4e14d44f942fb8ac20bea262c1711b2110262eb8408889300ec01f84478b76172420443b3829a0ce478e43ad9b9a33946c34055829a015423943258212105a191c1251aa50c562ee90548607208c3f9828f11bd0c0600c8f9a85ff09c430b40f59e5a3db407a4229926a0bfc11489370bd624cc2f8864b057e244a17fc7730cca17b4809892c84b317f44894229845224c448085ed0bd624b4499893520261d9c38590e7122508a62be8913120217b42f5892d126624d480987670ace096c38591750b410166354891280af08a402c825900ad0b7600f80fe80af08a405891cd00ae001417285d30b7e100202bc05900ae0d8423e405980ae016400282e50a9614ec1b490af185602e45af405980b208a4058800505ca174c2df8407049304ec045c4a50321016611480570a76152c00282e5016241a401180a306d204cc23d819080af2d2402b824900b202f40458bc10162075407dca0f0009016602c824920f20c94045800505ca12ec25e809701f646f416c8b8b17962f548d78bc7081e2ba41ff8bc481f70164124808b05ba46f42e380970b7e18ac83c8325040e41dc25d84bd14be299c52280fb0f690b768de87ef05ba2e741408bfa85bb46f416886e880b301645a4424980ae02c48e6822981162f5a02bcb490116015c02c84a909462f3202cc0bf1861015e2e385d300ae11fc21b40579692022c114824900b2015c5c584a7172d01665e584a71869015e24480bd0166022c02b8059000a09645aa8bc1178e025c0f582dd081e46bc18086e30e06111a12cc4a7188109265a480bf01162f24615849b185908a65a480b3017e0c945ad838d18590756099819083a304cc851408b811602ec05a8b2b211e0e0c5a1408b8412022a07dc00505ca131426e8bda815317f413482aa812f0ccc054408b81823012004c1d503ae07440048bfe800b306c00283ed188101f605d808b1e2a0c0a02dc3111f25003e18a8f92801b03ec341869e800b003c60d84bb097e31045b48005065e0bd41fd834706ca00340f3807d00b60ecc5bc815d167901f660d8c4116d2001425d800f03023e0433b84f300f9003660d8005065e31045b484bb097a00348d0881680fb257c4098966801b306c6208b69000a0cbc006405b967605745bb400d8b8e16fc8e8400987fe2f72002c00500120ffc60c8bea800b306c62083fb000a2de40079099001200341248c1b18822da461480c31e76184c5d7805b1b6e2cf202dc005001e306c6208b691e7642645bc8c29018600240068249006619ac34190150dae2e5406d8b4e801b00340078c1b18822da40028c29018600241468f3b097612fc19182f507f611ec1a3836521322de41d68b3d05fe057437a8793184d003660d8c4116d2003c0c08f80800b306c6208b69001e096400780050916002460d8c4116d23cec1148249024e12ec25f807d006619ac02d86790d061b6c375800d05ea01cc36e86130892424430880971ee62cea04bcc1d0dae40540098b93060240648d8400d983631045b4800f09160d1c1b28b3b02ba003404c407d801e001460d8c4116d20fec84340058012306c6208b691e7608a41248097001e049c14684bb097e00141a382f507f61b6437382ff00a6103403e904716d501f61248127051a0bfc7e4805300ee184c2068bb900fa057459c840f1dee2cba03ec61100f91b9e6208c1b16d23cec0048229097e12ec002834707f61b6417a807700e6092400781271b6e42bc05180230dce00cc309805317521034207810f170d1b9e5b6816716951b6660d8b69001e2844857908e800b310460d8b691e76002404b822900090c0e0ac90b485ff00d40188b34849330645b24005801e049c60d8b690976092418186dd075a1bd4383844d184a1b647cb800505fe13dc450847b10ad1b76206800f024e306c5b48c1d008e103c5c9812f1dee2eac30983fb16ed184e0ab88b68607306c5b4800f04b302c4508908f010a42ea124c127088e1c0c3718249018603045088c1d18020c0c0f58bf48493111c3848b710dce3072114cc1b18822da400784bb097a12fc19182df05ea10341fd834706ca11ec124908f045109266208c1b097612fc19182f506ca0fec5b4800f2112122c8438b99167508a6093844716e21bac59d8b77006205743c9805a812f003c0938c1b18822da425d84bd097e30bc84580c3012e0c8c16f82f5081a0d1c5b84097801e049c60d8c4116d2) (q (ReplayFast.packedGroup 6 0x130e3b08f090f7a0aa201ec0010f5500e626b85e7098600ec0008039007a01ac03682650aaa1f243e387af0aba159c12d8b89042a147c0f68fbd055a455a2aac4d7007613dc281c8e5109615743248fa889ef15f42618001003601ac036856721f2096c5c4851f0c160eac1bd82e889af00043f987a90f9a017427b87d11fc63ecc26b876d1c3100fe0ae815718d900ee2818555007600fc42387f30bb6177c46f85fb213a22122efc2671ec5176e2f885550a063d8c13387f28aab140c00087c68a07176c2aa87610a36140c2ef8f888bb715543b0851b0a063d747bb88010aaa1d8428d8503007600fc84e9145103915e62ac87730cca19022aad0350a0715542ed84f10bba17c400087bf0af2140c7a589be8bb700042aa87bf0af2140c01d803f213a21fc8c088928aab185c2ed85790aaa140c2b08da50be217ec2fe8801103a00ec01f909c8c2f178c2f284d68bb715542ed85028bbf000401d803f0be217ec3e1909d0f65176e00087a90bca159c2b08039007a096c3d7821504ce07b48ab45558ace140c2b08001007200f42aa82b70f52149c12d8761042a3dfc78481ed0f0a1d8c3db455580021ebc15e87f88a07000428185550f621f542ed82b71055176e2dc88590aba00043d88fa91055155601c803f225d140e01d803d007e21843f48b21116215742aa85030be217ec278909d10fd155600087bf057a2052281c5e500021efc2bc8da489ef17742f287ec89af16e43f1405d8ace0172219c001003621fc89d88c4860309942aa422d9f12088e7a49032821f15c415f90d281373c2428d82b91e79000604d822d000200fc01d909d021e00f440688011642088c3fe88150ae2460440242ff835e3652116c03f000217ac04d803d045a290c45d422d821e17f404d822d10761f8c2f28f40845b00042f5803f007a290a110c6070a16189204dc09b0442404c411422184421dcc809822c850705640ab8c62845b226c01f8001007642744428f6707a211cc0a187a084433e8408741cd887e189204dc001007e00ec84e87610a36043c04d880104423d7440a409b8ec23c2428d810f0bfa026c15982692079026e08785fd0ec2146c1108841057e3d42000c221007a00fc0e680010136043c41981a71009026e087822d01363e1c41d422d821e3e1c420409b821e026c00085030bbe45147458f530605000604d8001021e00ec01f889711be1e6c116888307b6113c20385db137e1d847bf90f0845b17ec1e89181134215c42f184f10b7222d204dc001007600e401e803f00d601b404d8865164211ec11688b481370004087803d007e01ac036809b0506216426b85b910d2148442a8a3704c62142141c039007e11ec1da836a8137000401d8039007a00fc035806d0986026c23d822d88060dac366849d0a463edc76f409b8bbe12dc08785f1013610fc227822d0ea61a241108860845b214408786330a361bdc42a83d11f1e192c33982830ff9026e2ef803b007e21544348a370aba3784428876907b63eb4203826308fe16ec42e874508650006000809b05fe043c3fe81a71055026e04d82ff060213dc279822d0c2e000423e461780d200ec01f806d080611bc766888e84eb0a3c13282748603026c261800100ce01ac03682210a460f3401c803f195a3b041a48ed2845b01a4036809b05fe08b4180846f087e177c08785f1098601ac30b86150ea6146c32188a51d9a088429146439f3e043a30bc4f309ee3b3445243018bbe043c01d803f115626fc51b876110ea146c1ed84070b760c044528f710e92201a180c06900320c243d6422d821e026c17f8301045a088446a43018abe15c428183a10e6e4512116c10f01360bfc2ef85f109861914035806d14723d4c7b28f9f0442148c11642ff813600044b2822110ca130c033803d007e01ac03684f10a460f341d08e6d1da5026e01e803f01360734451409b807a00fc04d81cd8bda290a04dc09b0002088442c806700d601b429186771161026e087803d007e13cc26b88b5101a069c41d4001821e00f4590800109e6026c0e688bb0a060bfc46a41cd821e073400042ff8aca3f520e6c09b09e600f45908645007200fc89781cd146e0bfc43c88b11d9a13e445742ff89e6140c27b822d90fe3b3455841cd9126140c445409b89e600f45908039007e22d446f85e3225e46ec4648ecd1106416444b4001844201ac036803d1642148c087803b007232b46b68001116a13c42ab857111be225c3cd815b0c85000601e806b00da2c84291803b1ada00e4656810f0002235445885dd0aba378444987990ec2056c7404001807a39cc01d8d6d007232b4000830305fd000608785710be20d1c10b85dd0ab208b48198f550ece02f40e682450e161abc35686170d4619e4000809a85ff01a403582a11d5108b62ee82710459043e180810f04421a7c43786d911c200f459088bf0bbe01ac036852311b6238447286d7007600f46b68e7320661d9c38582ff0fe91b66180810f0db2238234fc69f06021fd236cc5f7104d1a7e180822111b6043c47088e50bba1b5c4df87670e161a7a36bc06900ce00f401f806b00da13cc28184d711811a7e180810f11c21aa44134677879a0e8476945b9807a00fc2f68563073d162e19e83708aab12dc7f3410f860200fc01d909d110e043c800847b113e21bc47285611332) (ReplayFast.packedGroup 6 0x1d7445e44f58eba156427a86ed0a2513d678484f48a27313444e85e710d913d6412884915ea1e9226fc2651d8900ee3ae88bd0f0200ec46c42798bd2116430486250c521444289829f04f2013c33986ae84f3182422c81fc848718041a884cd0486118c6b185f9189a09e427a84df00d6213c7b2887c89bf358c626827909ea13cc28884df10fa1dfc23f8fff060619ce36e89fc89bf15d42fc8f890eee1d5c7d6884f09be11fc17b81f289eb00d401b887108fe01ac73884cf1d7d09e613c885311223d743ec87730cca463a13cc3d109ea17e431884b90ff61f4c2f28265221e19cc3ba86b31f121ae4287885e8487090c2f287e0848715d440584631e1e1dcc7b38775111209e417b86e108fe21dc1e8824304d220e2370c88908c607cc43b89991746215a13cc5750bf200d401986b71e8e137c279862d051a09e43f046b9806a00cc23183810c5a0a343e985e504f1193e2f28a388c031334459864f110223746b088630ac2180437787691df1193e26688b311ba3134431889509eb158419c83d10e1e179a266c4f50abe133446e87370e561bc4300c5e71129133627a83510dc213322f3c031006e3c4a266c4cd0c022082266c821099a179c3f844cd88c6157c01b8035099a1cb435c864f0e4a1c8c28d862d09e6087c3e28f210ec6238a327c03500660a3413c87f089eb0d4427a86e110ce20843278f2111c6281c469855709961c942fc851b0ec715d47a782b31089193e327875d11c5193e3e2864f0eee3eb4410821f21ca13cc7c688d28c9f193c15e882084f3099413c46e1806a00dc86344f590c60d4446e855d0e6e1b843b387250e461fac27a87c11036087c27991bb078a45fa3acc0350066444227aca071eae13c2265c035006e13d4265475387420d323a4c035006e179c266435186a223323a2c5af0b5a00c4019814502c641cc347470f987a1bb20d5c5e504ce2c9201dc25b0076143c0d585a70dae1ba414f862c86a300c401b870f10b615841a8888c8e1f1c3c8a188c28e6f00d401b87178bc61332387c58f0d4e22344618559230a1c5c3dd88c30ab200c401b870f10b60d4619c86411eb60d42387c037000a40a431c870f11a11c5e7f1880e800300047e147038002426a37bc0011f751bd60008a988de700043ac45a9800216a2375c00114351ba60008fd68dcf00047e646e38002417a128c00104a11b7600089e28db700043b846d98002409212bc00104ad1b5e000876484c3000413046cd80023dd219fc001067d0f7600083dc8d7b00047af46af80023caa017c001005d01ee000807a8d5b071c0e98cf68d47267415e82b7145909de2e9827700091a7e2e985c90b9e17048a845378a6e05dc0b78d928a5b0ac429646898ab6447202dc04700b50e3e15d8af283b30e3c0ec41b7827606da155c5fb055513fe30184fe8cf717948cc4677825a0642324c5dd1f69190e1578a2a87c30f84467450387b6140a319c135026e18b230bc63721e9185615a8eb489ff0f4427f43f38c6a1af21ccc40d07e50266307904c8037179489b4011806e0e62005c001066a079c7ee40078692002c33d8099000e004400d405b8186016a2edce651d6605bc68b45b98cca3bcc13385270a560a8a1b8c00105e60f7c1ee833f013e0dc22cac14106a5158e6e081711a2515560b38cc68a3f05946e0414f87b6114c0a74503809e012c2298609087106ce68b81b31b8913de1da8b57072642047ef44d79e923d721c7cf250a164362107c201041e0e3a07ac19301e90e3e1c783890aa5130e2118e82825f04bc0868111085e03b223bc38f21910c0e0008f108543000485941b79ef611ba00ac045002a06da0f9c3db0c123f420bdc07300e214820a7c5eb080901b627c911f223618542ca903f038e0c7409480c500a501ae30485eb205501a61d089991efe1c6c8744067806a3c7a02ec6d31f663da43b684770a52190201dc5630a1e435201cc00100962d4a00dc03706920c5c6cd40198d4e418c10f401782d6313a000c03b0002005c3e4884b03e2239402e82670072236c2ac87a70986149a00bc001002e01743e3801b0f8617942c484f721dd005e00d817b0b12017403480670032005c035884711be1d7487788ab06061e840a7910903220b1c0c38dca80d7156403585890a0643ba035c5591dc2210a01ec5591dc1006e02e85e10002006c3e3884704ce0ad43ad8885113617d48c9401b82f6156402e85e10c220004034806700d601b4150851f04ca006c3d782b109ad006e2ac851f051e000400d85e10c2201a40368d99086620f4305913b03e620bc237803d106d147e00087ab1dc21fe2219c2af1f5105ee28f803902f613c400087bf00ba2054132828f0bee21043a387170d9e403c219451f807200043df82bb102905ee2c4817b055a43ba0bdc03911aa2054420817b0e7e224a281c2ad1f521794318875b0ff220bc41982650c060f448a644f7855a00043ad87ab0f5e1ecc3db860307a2452226bccfd02821e1a181c0010f8e017415688230606211c132860503e21d6c44d888507a21d3c30181091d6a105c367405d80ba1f5c00087a90fb60f443e686f30fa1017601d875b0fe900e602e8038807b110475240398072135c01e84f70b7222ea27bc265000216e43dc883b11160abc39f403d8b72203201cc4f7007200f426b803b0a05))))) (q (q (q (ReplayFast.packedGroup 6 0x1fbc0b481651b451fbe6f3816d1ae1148e19a852315d601d43f747bf8f7e34523eac0c10fa90f363ea80c5017a320a01ac033006a00c462d434386620f32193c393064e0d0a3f7c32713a11ea619e839484ef16fc13b43ad8f520eb2204c5c308111af607786bc8fd3335c0b58d74868716241cb839306860c2a3d3c0430fd10eb61d687a7199a05dc6b747ed82ca05b46ff47cf823e1f3a3f5c4c10bb11fa602380451b39005e0b2801683b701340ed807a8fc738c467f816b1b4d1f5e71881651b4d14de29b8d091c8605ac6da47c58fae1f12191c78506451f866bc816d1bf51f7e05f80c319151f2e3e589648f9b030c3e644cf862e133a3eec121023e045c6c247db980e30142ec47d9839238823ebc7d702ce059465747d79a3a05c465947a98f4e1ea40b7816d19790a5e14082968fab1f5405d80c319251f5663c80bf1c551f263e48ce3016631e205cc7d50fae02fc05c8c508faf320c0598ce88fab02ec06180b518a91f4e6ee8cf102e2364a3e8cd0f02d636f23e7c1250232347a3e6c0b51a1d1f2e27c8b0c801b047c00647c9817602d462946178c06185a2c5c33508dd01fe03f8f16879b162c1e6429b83a60a6a3e3ce0b1cb605946de4123823e048a14dc121203e0a6a3e2ccb11a4e05ac68d47c3816e02f462840dd81ba042a3e0cdc702d634623dfc16b1b85048e09181171b191ef608c81271a45003e023800e8f77086410e8cb48f7317a478047b7864e10943dac13108dd1ece207887a8a7b153c29e847d07da39e23d8c3171ef91ebe31c84868f5b14ec2a5836c8d9339f40e38e8c852b1b2414a47ab88822a8a30cc60f08710a4e1498289023a18623d4cd731b9a05ac66a47a78f4e05d40b48173197d1e9e1d6816702ca3302262c7a5098a059466447a59bb2131467747a198ee31646328c7b18ea045c14081c904e23ce23cecc53196e056c668479b839e074c7344007862e001a3ccc1a712fd1e5e175802e8f2317f42ae85e311ad1e3e15889228f130ad415888e88de7120c34d46d78c060f448b3468f8bd21bca12fc68f07920f2c36b830304be0b6a054c14d01511e1e0fb84bb0ad6154a000c04900011e160918127025234ca3c0c5450a9e0e523bfc04f06521a1217ac2f5068e01f2262c16709891de68718ef515f11dc66958dcd02ba31ba3b6ce3f1ab6055c6fe4725804a1c923b2c2af12451d8e08083831caa05947034101820233b40b2816b19b51d660ab8d6a8eaf33146578cc3008e0c3c3094435886a101a3a9c48b1c151d260ad81591a69113618e844c8e8b350469781651a491ce66f284868e6f1cdc495814315291cde0a0814d12a91cb671c8ea509163a8a065c0c901960b6a395c33d0b0a0e52392c02304d909e623f82788e473bd48c14717809a077c03d470f9ad6055c73243058c120c241828cd28de30efc1dd807a857b0af447546e185721b82376c60922f11b8e6f68e0b0b22385a370ca5905622aa236ec6dd1552296415789cc8dbb1b744d482bd144d1b7615b82b313291ae64d982bf13191ace7198e1d04e234d2132ca2104ca27aa357c471067211cc0a189248d2b08c41bc85528cdf0f1433746918bca414a186c2b9029a0c322d4c6591b6911ae0c7818d0d221bdc23584a90b511a460c7818d0dc61bdc1e490608d1f0f2c1e483030c5a167416d467f9b7a3ccc72d467384d228640a6906d0d75193624887e70c8118ce2ec84010c030b9400245e786720e840a181871f7211d22d5c28f0bee18622bac1b903ba077c313455f8c6a3d12292c0771719144e2f18a3889bf158475d89988447088c7ae44dd88a6113c4b2435581120d52269c031017a3e4a267d0b7069219fa183c3070c9619347b48eec86a3181c28485e90c4d0d362db82a4860f1de478683070ed6192c32687390b5614946f08a70860f1de48c1876b069a0d44267864b0c9a16ac2928de1060e29b2267c7791df90d463bc8738869b1de439c87790c9a1de43b58525069a3b94325434d8ef23dc453443079f56291a13dc2df0729090e31a9172835700c401a80370066351462d83651a85058e01d8035006606ac12181630f9e179418385270ece1adc2ba827a860f15648a1883e82c7090c0b187890bca44ac1a64163848600d40198163028a0c1c3ec85e516490c1e13382690f95058e018803302c61a4434786950d6e3c243b6834d1d561cbc3e54243806200d4019879f108a1fc4133824302c61a4435b827b0e8a2262121c145113106ae0d5830708fa090a1a6c5e50eb10c1e45487dd0bce20d2121c35103560d34183855f0486144c26f88d2860f0d4401b8005006200cc2f4856b099e3c042698f25041a323c5a08c61194e13743198ca321520b7c1828307214d133e01a84cf041a39ba267c031006a00dc64684cf19410d3612d8567069a157c2bf90b0869b00c401b85130e561bc41a6839d229d157e30088388a27144c2af87490fe1180645c87e10bcf17948c791290eb106ae01a803310ce1f4c0d588288aeb09943fb4243848640e401880370ea5144e01a803709eb157438b44df96c2404a266c5eb08c6132e30286288487155c265403b86a21334300803b117217a412188e31e4218143e284630c4a18a43f884f3051a208415d84de84870d4401d88210aea3c3c3b98ef3108a2bd43cf403b8c021334121803b09ea) (q (ReplayFast.packedGroup 6 0x171401f420f9da23efc74d41b18d4606c455e82af14e506c635189da82d7055c5d940c78ab21bf205dc033201502763898e64810f398465481591c25004600883f10681009e19a90670a3100467418027002206c404380bb064e0d9c1ac809d212a06ca05dc027010e034400882e9064e0b44170409d97fa08947f940878362009c2c7816b06820b3c00882e90c72163c0439081018e4254170869b0462171c8108f73102a0fb4107408780220ba42c787630176021c04e817b01450d060088eda85a30b441ae844685a31fdc85242cf86c20d0a107c7eb0a320fbc52141b185ae163c0d8801105d20b3c04e820e859f004460a81b1004e42540678f73036e12942b1420f841e06da0d8c011004e06c41678605019e04ec55a8190847b037c6c0408983520e7a013ce8302d60d140448011182a163c174809d0c720e0423d823d036e0b4405782e10b120cf401385c7011e24bc1af839085a30dcc73287f50ce10226008834505a202241da84b081130b4489a8341068a163c0b5801105d202741c08c15047a16240578b1d09d60cf401384471d0a02221a0c2d1226a0d142c7816b00220ba404e838106c50b461a280110b1e05ac174809d06823f7c27682d10fad0d8e3388372868b3a0c193c0110d360b24008816b182a1a6c17085c70b1218e42c7832706860d8c1df834506d602bc01385c90b7615ac230434580220ba40b58c15068a06ca193c01105d205ac60a834505c2171c2c48327182a0ba431c858f02a620540bd85190ad6023a1a2c58906820c9c06480af004e0d14545420f8682083a1bdc1530ec50dce3df8e6286d71a5404743638662202a1a1c3310946202a141d009050620ac69742f58ab2156c4a1420f894a1f5a0fdce131ad2056c654416b8022041a060c4c502d61e9205dc7fd0f821f8c2c880c0816b02d405d8c5683f307c4205410182ba3252008c153002103063e88e5a8023120c008409d866a14840f190c4811319c46568e671ada0bd470b407f813e1af401fc56d040a154a01ac7fd0dc620140ab820e802300d431c88330ca6004401f91b707ea0fdc1f887cb06d240b41b5403f8022203401a833d0b1218e42c7803f06620dec237813101120d8430e836304ee102403f83df01dd022631c88330ca60044406803f07060cc42378131011216fc2ea85d30db1022641982c9002200fc198846f026200d41c1858f06f606dc4198653067a162431c82c30402209c59083ab0a4620bc40e403f906600d41618838802320cc329803f002101fe7f5808903f20b8a01fc63907e21f4a00bcb4d16a1004601a882107720e0c1bd88330ca60cf42c486391d0611a40c884670bd6163c16382c90c4e15b40fd8717007e154c10280c10022005a01fc5050d79005e23481910f8a119c2f586270e2e15b43e78611068e163c1008553104e0d0c13680db01ee1a1c33e809d0f42005c63540118f9e0d1c3fd820116420dcc0e1803f02021f141ad807f0d5a1ec40ae801118e103063e480c10f850d0e2a0854d07ce17641f28342904300d441a8e83104120be3a2882f200d20867908821067a20da41cc33d0b1218e42b68837212a08143ee8552810b012481680850d7920de2b6842b07da0db241ac2cb106736e43028e83036e203a417c74502ae20ae0ae8c72905332b46b68e6700fa385a413c56d104b07e410a4823850a0a0474f427d9b6a368413e8daa904342543b1481d8ce23d8230ac3d10c29206e06485638ac6384a40ac7fd0dc605943e380f50b22371a407c80f1bba364c0b98e428fe70fdc3f94813992a32b42c88ca4901f203c701816d1b01203e0b48a16901b0194030846e900320046a74035806a125c23e480b8a4a11ba400cd6d0b2235923f8c1671a1100d624180350eaf06dc3ab47e98146084c0444035806a0fc401a86050c721f4a3ebcecf1d32164476e47d3826e310485447b199ce1fa40b3816519851d8e3e9857502d51d5e741851e8d5b059c0b286ad0ead05ae670816b1b0115d60b381651995147e28f8e60841f353c2c88d6c80ab0f4402a40f58fae37b201ac4630c0a18e46f284fd058e0b241658e8308fa00d43b18101070636ea01ac46308fa09dc2f5839d02020e34816820f006a03d42ba819d07ce147c71b8e2d03a61ec207ac0f50a3f147c709479d9cb635940ab8e0a8aab2004718403f807e1e746c181711b9104063f881010aaa33b2403cd691cc2055c70948058dc61ff40ab8d649003353c0ab8dec8ffb3ca471847cb8fba1fca3cbce3b1b1605cc6e9403f8f9600fc0ac8c5c86d314ec2a58368867f0cfc3cb82e28d7b17542e986bc8fe304046bd434386860daa3d8cd3d190e38dc72a8dd71c92393c09080470f6103d669e8e1f190e38dc6eb8e2502b603d23e5c03f1a5101fe3f887fd0f96056c03f8f788f9737246e78dcb0f9637423fecd311a7234cc3e58d368fe331fc6408c7b18f21f2e0e98010892b1fc43e58559092a19023fdceef16661fe68d38b2d02ae2cc23fbc2df088d1f767e791c88ce3163c33847cf8f9e1f72338d0830ce108061008a6e8feb061c3e547f3826e0412215c56d06dd084636683948407084410142e3805e0f7417141ad885617b40d647f196362c8c58b4613823e184a3f5c3351f211f562158f850fd50f363ea83cc8f930e0c3e447dd8fba347408d8d328fdf) (ReplayFast.packedGroup 6 0x117c72983191c89117e18e83171c8d0c7e18e831e823f047c3c2845e89d7049c275426d84da1762389c31d1f91117e71a8121024a34ea18fc317063e3af2190c31906423ae222ec45f08ba01ea387c5090f7110de57683f1086d014e18e805283ff07fc8104357880a0d5c20345ab826642a21d8c4410b550c561d883150eaa14a48b643f387a20fca0d3c1a71535088e2ee82228e071794116462b887e18aa36ac6d51fd914462f485111b2d0c063018300878b07147e4436f878a15941b741a7834e293a37ecfd908a11bde2e484068dc71cc4332901286e315b41b8434d8a5627620a2c145069a445a29acde10ec23dfc0a2847508e614d42db8cf2840715b4101836c85f7179417d41a183422c82155c267055514ce31b85328c03171c30046e18b02093c85843878bc60e1a36cc5dd20a23c6a130c25d0afe159c35e826120624562366cb7b17990b865e682e11761098613086bd9f324232356c7710e9231f40ab8c5e8d471c3c70a469b8dc61ff40ac881285c71b3417146958bc64162291c03f0fd1083e400820f1025131626285231c811a1e1b181231a7519f60e481d31ced02ce05a80b319e119c612d91588c3b001417287ac8c0316fc2ea85d30c6514f629e879687230e446828db102e237f21c8c39119b605cc66345b38ada363c300836c8a3f147c6ea8e3d02e636322d1c7531bb9141e28385a31c7904f609e8e648b47141c6ea817519d5131629184c48b23341c6ff81711b6508ae11582c48a5f16440b4852e8b2337fc0b78cdc8a47148c3f68d7c8a9f187c30d85d88a83377467881751c8514f629e816902ca36b229ecdf902da35da291c16902ca36ca28fce890fc1141e2838dfb02ce340a283c16902de3362282c5e5021d02262b580888a031b8455482bf144d13b62bf90f889d704740948d848233049408c8da889a3121c76d44c59bb205cc6c844b1857e0ae448941db8bf617f448a40eb81d6076a148c58d0f0d076e148802c81d70afc016408383b603aa040c08301021c9a251c11b1b191256541918b15b90b067ec82c088c3177477142c1858226c222ac6f70c490f0e1e383c300f50ede1db90cb226215240ff90f688a327747f08abe881737fc6ae815b1939089e2bf83b7044e1bea204c4f112621e6448e43f79c2a32ac0ad8d6a867f027c19f40e781ce141c79243ef9232069c49541db8572076a10cc3ef0432087466743ef99aa086c6f143ed8f76352410d8cb8872f150c29d8be50b3d0e561c18762872305d40bb8d7a84db09b40cc882486bf0cd419885a286bb2c1c8c68b0a864f007c00e80490096054400b4227844e0e5212bc57f0f5109460c3848f0fce198a0edc2c1135903ae55d82b513ad032e0ed8e64804f11f4043400980120b4c16b82c908a2115401380eb0092032c1288b1d08fa398475881691c2503ae23e8e611d6205bc68940278012115422880270092095a013c00905920b5c1938027067a00240758396864f108c29b4323881240220edcd6b02ba32aa09ec1691d6503ae104917a81b315643a1903480fb15647c5402782a6009c00482c905ae02741c183ac804f0c9c2c78009066240441ad835f09d20b5c1a380d9073a10fc1f7845308aa0fc40ed83f71ede0e041914009881601f42e38027188a0cc41f8858f09d2140400284bb097a16fc21f80eb027a312c5a4800906360d7424a846117ad0d765ce9015170504f62a1854b08462fc41ae839a81d7163c03e8027188a0cc420584e90a0212ec25e843f08a60fc407587f9092a4502075c4bb097a163c3389140804f163c205807d07da16fc29d84bd08a6009a03ec15308160f6c229813d00fa163c16591cd1be605ec761860f08fa0fbc8e683910bb20324590819901d60cb2223ceff0432087467c441f9abe327c0ad8e02873f37e464c815b1aad0cb6196839f02e605d4665439f99c205dc6c0432d9a1236d40b88e02827b054c205847d08160fb422a83ef0b1e01f41968453083e0e7c09e82db088e1d8a1f3c3090e550cb6196847d08150cb6196840b07da114c03e858f07ce0cf4892441f8a3215a4013432d8b1e114c03e840b08fa0f9c1f6845507de0cd42b4832d004d10263ac8e14820304046a743e5869231ca196cf6f07721c5a03ec07d08aa279c205832d08f90e7e2118427189245a2196c58f00fa0cc42058453073a13a41f8834707020cb2191c32310510cb621f8ecd0646054c4144323864619c203ec40b08fa0e7c03e832d02a60f92107c15b0dc501f62058813041e107c210834708a60e041f683f102a60f6440086e309a201f40ad87fd0ce24734064840888c30b54313440b82a6114c20591cd019211848e785630f6e0e4a230c4230816206c8e64447a12a08cc7b7440b9db6054c211851e8813371c68c81711c2d0fde01387171edd0f9e28c8ec303be3dba1f2c815073f108c10743238fea1252003c0bf000d047e08f83228723129429e40a9856602a20b1c61102c503e608b80f8855f1f7415743738906443206ec11701b90d9e09991c686c7047c3de435d80921c0a1a2c1f7156d0d0e15c85b2834b073c0d243418ade406a193c4231db505ae5be816b179d0a9615c82a485fb0b0415c86b885c3056459f42a58e460a92168ce5105fa3932167c5450a9e0e6a157c54b0a860e5a118cdc11d6205cc70942258b8e))) (q (ReplayFast.packedGroup 6 0x8c22d405781f6195c7c0800505ca152c29d80d306da09ec07d83ff04fa021425d8aed120e24f44af879300ae04745f081a305c1034e07d827d1f02310425e808512c216fc2e3862504da04d43ca845512c615bc4b384bb12be15743bf84f30ba62bb41c384390e62252427081af01a50c5e00282e50b8e174c2e684bb0b7e07843ea427da33e09f42e384bb0a7612f42df86250862025c802881684fb16fc2e3827d0c510b8600280370cd63fbc33c8bc917423f4c59942df97da07145fd427d84fa09ec24483ff0c22001401b84bd09822bb402b811d20e209fc16f8bcb177a0f145df42df810a1844002803703163fbc35087071fea2f9c0e28bf684db150c29d80d104d904765b7811c824f049c5098bca85a3011c0208b5884f7001418b8319185102161688085050a09ec8e742d1810a0b5c2a1853b0b4a0214142827b0b8e12ec25e85bf1be60b5486f8626810b021417082848543025c313408584ee0b44142827b010a0cc4274846904c1021614282df054201ac16885c70b7e0a84313828502a60abc2e6904701090b861f88c408543311c14282a105bf0b7c1f882e10d4a0aba18dc1e321bd0b7e142800505ca0fc41b490af055d0a8615082d182a61fea150c2850c463ffc142827b0b8e150c24382af09de42541198aee850b467c1ff854d0a760a141698214850b173430080fb0b8e16fc3128c1901a704d406991a52366455414240d386c2034c84682a0850b42543bf91c8824f04a40938bc284f709ec623411d979604745c5427f808a010c5c7427d800a0b948d4427b8b8e16fc13d8c410932125c312862901f646948aa907c84f709ec0a982e1092e171c2df86250c5207a416986da84f7171c2e985d50b9a16fc24d849f0c6509b62d2915484bb074c3ec41ff81a207fc4bd423ba25e11f20cfc5430a76067a031c06500c646520aecbd7170605741048b48844b380c7218159193d0866756848b1d5d083e3e3831d1cbd081613e827f0509067e211819e837f19f4364416f8a8205bc0b48ce083632d245eb8159177106ae8c88dee833f0d7c3da417b8afe154c1bb85a482d7168c70741579cfe208c6da41198432055c1f640d5892a2b7a03fc4eb0232128c71a407180e201d483d4027867e11f200bc02705ae005a01ac0090021009e01381530506082400b4027802e009c06a81d4804f005c013820902a6082c0438aed02a611f41fd83ad070644b2013c2c9002d0096897833d05be089a00bc027002e00940a98deb0505005e0128153002e11f40fd807f004a005c23e815315da00d203fc025002e11f40a981fb004a005c23e815303aa021a00bc07f002e06ac039817b01ae0324165819f02d63f0421084ee8357005c03f802502f6473461082cb03563f946dc41aba39a15b431c81ab02d6067c1c485b3011d06ae1ad8db90b761bda0cfcfbd02d613bc2dd85c90c1a0d5c13d840682f7009400b81530505020e1ee8716802f0094017807f0c7200940a981d505b6194c04381d515da054c136861d0706005a03fc02502a6009c03f847d03f501fe0138487004a054c8a1807f07720a0c06483e702f60b2c107841f0476020a03fd143004e00940a982830cee47341658153083e0a0c7bd8df30302121c1ed86190a4201fc1ce8383047606c203fc20f01d5009e012815315da009c017847d006b021c16580c9065900be2b683b9220a0fec8964027804a054c0ea802703aa2bb40a9856d010e0fec1ca912c804b00bc0a9803505aa01fc01a82d5005e054c4038025058e0d640cf816b0049067e11284ee82d719446dc4035804a00d40678c21059619dc31c902d023f054c1964035805e009431c815305b6195401a807f88fa201a01ac205042608340a9880706c240842d2832a805f0d9c576802502a6081401782c708b600a485c9095075900be012836705b60b0c84a815306ce2bb43b14025804a033c0c880610cee473409c83671be6121c0a982cb041a081401a832b0dfa08c404f836507b60f847e28619005e16f42e1819f205206fa01ac6fb08fa42bc1c84025890e10340a9820d042608141aa8025100e11f41b28347067a047c16380350092420484a838d046e0b4480c816b00fd00d60a98213040a0094403847d06c21e741a3848707b60d942aa840d0a6e0f9c11d8423085a406437682d1088e00d436e89ca823f201c23e834706ca121c206832b023e0e3481682d102d72e140ab8bba823f1c6c3cd8555100e11f41b0879d018a2c840d5834706ca121c028876307ce108c28c811f006a0c6c26c40258df61af412e847d004a008c0b586cd0dd50d5624383db15da054c3b190af21020e341c4822506aa10e2376cfaf0e2e146212ec25d0df6028a136c47d07fa0fac2b680e504d900be1ee802f20b6170c07746198612186201cc6ed00d607cc19480388e3b416c23e4285850a39f238dcd551c710cae8a0919706551c5e17985ed080d1bf623e82308dbb122c6b38e0e8d0f2e145dd815717b10d561f88c4106a9139e12d82da88a3114c806443795da0a0a1aacc430fe6201a190c3db086d06ee27381ba863f034c1aa41b18dba124438d83210362146c2ee831e86c7074c38b412386c6048a190c71d0e36199428d863f063f29d437e84511eee26c2091c1230d0e047468e431b863e0c84765831b1d6d1c5e0e38d4688bf) (q (ReplayFast.packedGroup 6 0x15e47c4403b84be00ea06ac5590ac224fa03ec07d01ae03540a6892480a70474029812280773fe401d812f02ba2544054c93512b602a4490415d807613b40ae418b85660af20aec12f047624744a68957015224c2093c5dd021d035604280d480a7057408e80530ee63e22091c571024504764ab84f112fa28dc4a640538cca3d9c0c5873500a501f6244806d00fa255c06a893e80fb01f4130410d9df20472036c97d12b601b44c040d784c2255a069d0af01a500ee01d84b280c7018c569403b80760fec1f483f9000a054c10a86870506049c21785d901da04340378725014501165288803147a011406b41958286442454f405380a624ea0c5c94112b226644a7414b8be2177477490f0828f196429b40d381a60eb201dc4ed0075040e0d38b0480a7251451b8938808b177481987670e161da438c85591f6219241a09103223601140e383a500a50356278897f146e115c7a9894d079e3e7c23f904112e5018e27885dd137e1d8428d8ed68077040c01d80d5047a097c4ad8981130a15c409191450eee15c417a894306721dcc7b384710b6a090c23a83d70b6e16b40a58147027e1dd43858fe90e321bbc2bb85f10f3e1e8c2448921057e018c23f826d0d1205940c5828b0d3a065432f423d847a098412f895c84c325642ee810f122d08f611e825f890612ca11ec23d0bba40cc3b0851b04be45144a2425f84be0214491425f847a097c2ee810f04c109b622f84711cba392c72b83d71fee133c69f8c8915da42bc0604261829a24da12fc3390bba337c819423d928202144c1406d881a15c42f891450eee1dd43b98fad0e321c2c7b3847308ea16b4294833910d6219c820806d15b1035e8208a4c80a704a402940d58076035c06a84b309060d7206ac4b308fe12cc2418153024e41bc11e80d4845741bc09340d7896608ac23f84b3090608ec0a98ad71542449c7058e050692035c639422b8456050c03e422b8966120c115423d82861d8c3e38e05215e0f92115c143047902e60a18fec807702e4115803a847b156481a87611efe11d423983390b5a14d4542422b8bd618e4302820f099900ee05c85eb007618247ff8153041e2f645dd816515da2e7a107c005026a041201dc0b920de17ac0a984b30c2212243b1880f1cbe083c3e390af071a0b1411587df04660b1c3d3862909d606fc303803b1f9104be4c2894512a6257432789108247256c07bc9432302254205cc0050bd602e4259862f0b92173c55a812f0c2212240a981230f8e397c22687050d061d1407b8f95047902e6259862f0b92173c2f58ab50c4a02e41ef82151f360b1c29b423ba06a1d8428d8f891eba17f451880851479085614190af0ec508462b791468363191417e419f81de0c8a0b7cd7d18d205646c8415d8be2461a095c12b0a5e37640ba8cee825714bc72041278506035e85780d6823b40d449f40fb8f1e24da077d0af01a6030206bc76301a7044488c81128173001430f812e807300e47ff40b3855a05ba04bc46b04bd02561789122805f0284017408b812a02ca01bc11b006d02167a985b11f1101c6301844880c717dc14940578562185a01bc1c9052d009e2f5843480170ae43bc400787de2592002cc41000a0184003805f011600148e1800b00c6013c026804b097a30ec5ce91ad0f663092003c327000b311c01382d7004e001c005801700ae00dc16983f1040e002c00282e5097641dc8d5896e806f009c0038057006e082400282e50475015e25e84bb004e002c12d8518804f001c01380850016005c2a1853b00ae169483590db0a9a14ec10a836100e102160058017097612f428c8056804f009c003800b002e015e00585430a76168483a4027801603ec19a919503c6175400384bd097614640cf8fcf0ba6054c07780070a9a14ec26080270429001e0038499188d00de005815d20e9001e069868104f61224259805701f6021410382d3024e001c07186a50172035c0958ef7081a10b404b8005006e30ec5f68be91825035e2a18207001614ec26091bd04fe035c2cf83970652084206bc27b0016001401b84bb097a146483b8beb1f9230ea003c057010a0b4c8de8207024e06c40028c3116920b7c00340858a9a14ec04283ff0429015e02b80fa810b002c2a184bb0a7612f42d285192045015e0058543097614ec25e82090b4a146462284f120ee459483e400b850a015c04284a90016018402f8190810b002c02482af0509002e02b8285001612a406b808503aa09da042c261050a002c19880570276035c03d85c70b7e0b5c31381e30109002e2e385bf00160984313400b850a015c311800b023a3104042c3f10109098616a805683d7018416e411d8b8e150c25d853b097a16fc2d2831b0c4d015e620805707e2171c2df811d03d60a842e385bf023a189c835811d00ae07ac13683310a9a14ec2348261042909b62e385bf0c4e015c25d84bd21be078c04241eb823a171c2df862703d609b400282e50a9614ec104836d08f909b6231805683d7015c08e80850a8612ec29d84bd040e078c2d290de810b021430885c70ba617542df87db1706304c8cb829a823b12f425f805708a624bc3118317010a001417284bb183246b48d5896a81a7125c623405780ae467a04bc2d103d62d9202bcc4101f6015c06983ff0b8e153429d85bf0c4a025c10a40d3a126) (ReplayFast.packedGroup 6 0x7ce74b831d01c2353c06d840d1fed07962618e9a8187030c1c18e9483b72bb46a741d98b0a3dbc0e3865b2271057615985fd050d003622c860903b23f6c2e091c10c5a00342d383c907960c0a006c15d08b2076431681e50c123f6c2e091c1053e003437481da82bb11640ec862d05b211640ec85a7094205720ecc4590a061aac0f4855108d600ec1e5859d0b36166404b82c504f609dc11c81d9068905760ae846a83d311ec2a8827e83bb012c3b1403b807612d20edc62d05b212d20e2d127154106ee67c8281199506e683686f88367005c70a419f84d207c43af85ad029a207c1c587610da637847b485291f4d06760768732832718143ad819283371d6c24180110315064e0088ab283170034257416f9f4a09b201cc49b092e00e20aec04b202d05560768112827b2b2c0ae8ac70ab229dc4fd8155159a04f47708b27136905764fd816f159205740aa8acd14ee18e43058a31158a0a3c32189b500db0b0c036415d93f605545668a7704ce0574386416f82aa2b342be8a7704ce43bc0aec2ad15823a8449c4155827a05547818ac682ab28c449c843b0ee63d9c8788ac082930034256413d92722b0c0c38ac108fa050c0a98e111bae0b2c39c8016825f0ae404dc09b0b721d843b98efa824f07c42ff81b5154904362798670812b3da433386ff1fda123c0b28f8e80e323ec00a88fd11ce23ac82988e8802b1d6c47588e904d20434478863711ce23b4084801511f2110404a8e83173601c44774095802a23e408688f111da110447488eb04d218dc47388ef02a605345d68070802b23a447688eb0f1217ac00a88f5097202541e888ee812b042430188eb04d218dc473874b1c5e1aec21f8148802b23b42f5860511d2042430188eb04d218dc4738583024e025427182f7002a1d2c37c841a802b239c47588e90f1223b42c181270c06042409788f30bd6025426a8d9511ee00442ab813d09e6136c134878307a60f5400a814985120a3426540158d7e1aec3948ef3099207140c9801503ea0524397413d89e617ac302860304d218e431b8a190d7e1aec394874b098e0f3c1728407041e132a04ac5830c0a042430182690c6e06bc50c86bb0d821d2c37f83cf1e4e067404a81b903760bdc0ee862b083104be2c18a6a824f23a4084860311d612dc2da88f3033643f417b81af08361b0c50c410d91de043447688eb11ce1b5c474410d91d623bc0a68153021a23f42408e14821b23ac7c388ee81ef11f470940ef867a0ed423d842b021a14e42a2854908f60ed42a382ef05d603bc23d83b509ee12ac227821481df03bc84a8373189a03da086d09506e603bc626910101ef11fc4d389ab136226cc34a89a481a311ec19e80d106dd03be077847b076a0cf44e3814d0856054c84a837313ba0b0407b40d188f60cf42b2857f1f32401482b80d11e9a11940c6866e81df03bc23d8153029a384a07bc2c51c0503be23d83b5067a03bc1b99095085503be4e48c4d1386178c2ae80ef138a15fc19e847b06de4254880847f137a17ec15c88d681df15c41a188ee81c7054c70a80d9a24e46e206bc4970019035609e8e14813b003424b81531d060272065c1f1014d023e04788fd0eca24da047c18b12260adc474408d88c6003203ec5610aba2b3a036d15f04860de423c4053861210540fe83930a7e01bc04740458bee3b9a006c03b077a054c01c800d00761d7424c8c15013a0ba41dd8589076a0efc3ad90470222044c03a802b0046148418580af008a0cdc1cd4045933626042788975126623e44a7895901aa15cc25c814d03e20f442af4039801a00ec24c875b076a01b2006c045001a256c01d83b500a600e403e8045001a00ec1ce83bd04c62c1c56a8b0315fa156c27c903f0e82146c09740398076014c24c80390782035a029c03b001a0114572849914a604240a9847b00a501f6022800d1615018e576809c808b00ec1de847b0076126403e80d707b60234006848900c61034022812714a214145024045808a28ca046c07d001a00ec24c839d15ae2c1404680d7161102361a0826315fd01f623d808d00fa00344a3895709ae0432046c07d001a257203ec03b093201b603690cd0cb206cc046815101c6032a036c22b0139014e077819f20de05ba01cc06b1ffe07a401c400d80760ef423d815d00a6261401d8499091201f41ed80d7130217c44be894300da04fc09e8e65228a027415681650eee1dd457689210dde1c647f48d6b0d123b9c006407d92fa15c407b405380760ed40ae803b0932014c0ff83bd07b601f406bc5eb03e63ffc13c830480a707fc1de805303b6035c14e829f0de1035e06c82ad01ae24c44a6814d02a907fe0a98937029a385206cc62d05b613cc11f80d9127e2534327890a800b00140ff4297800a0c7a012c005004905ee002817a852700142d54105800a0412145c0050a45080e0028202850b00142a7427f800a0eda113c005044d09f600287f2807f001401f427b800a43fa13bc00506d509b6002902e840300141004261800a11da12fc00522ed090e00290ea847b001485440ed800a03b211dc005205908560028620811f001404740e5800a03920e3c0050aa5069e00285d882bb00ec24c917c807711ec01d412f9f423e7c5389145163d040e08184f08247050c1d740d98ae2036208ec1531bb9002e2b8800a81af)))) (q (q (ReplayFast.packedGroup 6 0x276493809d12a62544055894d01da253c48a857d0ce213cc48186a9051e1d5433286b50e6a404c33d813d0342252a076c927013a254c4a880ab129a1c54156891504d21cfc4a340ab81da02ac03840ed813a254c49382c3122a251c0a98e7a81572544055894f0bba249c4a3881f0ec240ca055c9510ab2027449380ab00e2240c219891481573c844a9409d92a2249c18689468133093c0fb913c812f005c3304053953e18d455c805f155a181438682c9145e1d6c37d8a9115060f444cc8711060227da015cf21068e00ac54e81531266050c59380f6805700ac04c809d02a6014c04b409d81322904015409980a62c9c54a4097881a28bc49a8aa70212050c27f84831afa10fc799816c80a700ac0a98347091211f4220840d0eae3b52015c09115222c9c0158091151d00ae2ee809109fa2a1c2f787350ece1dac38586670056061c493402b906220b410b848f0922111422183a1074627c45468255008d00568378e830226044434f8405080600ac03b8d9e800b014c4d48015134a01c40028441131a13fc4d34053934e00544d2800501de268c52089b0802b00544d840258b0618e430784850612000404c81fd01da014a00ac0150eb626ca00ac005134e052c0384005935e00544d880051366118c4c682c50d7200944d6905d01de268c7a989a6804b00340558097013900564d789b1000a26cc01289ad002a15e48c14025935e001416289af002a26c400289b31d6626347d087730cca046c80989aa802b1ae4002c75b000a26b44d389a5002a26c47ab8986800b269c4d2805f135600147c68025134500164d280051346269c02f89ab004b144c4d840058a1643742c486390aca0cf411386fb004a00143a840158ec23dfc7f681430029062615c9182819b033413b409d813a12d20b8c57f1ff900061848000823715fc24386090235035e2ee83148007000c06b416d8006062a0b4c0030335052600181488073000c01c409d80060272046c0030119020e001808282cf000c22e415180060b8a098c0030785046e001868e812f000c04b40ab800611aa03dc00306e10186001868480bf000c37a404b800619d2024c00300f500de0018302803f36fc6c9848b1b7900762b784f9042241242c940039eb2018402f8003032200da001c0ab0006126c00f801d0092012c0a885628007007400f81510005042e24f84a51db50406775864681f317c48ad40038092012c0018dc502e23852055cf59006f01240ee40019d9a0cd47b781df0c1e161489083db087a04c403d8001072602ac04c400187b610f40988ecd08a6183c2c29121066a3dbc0ef807b0782000476182cf0bda00da07ac5f70db103b62e785c11d9a3dbc2c291130a4a0cf42b4839b038e08bc0ec40e98c060fca06eca1d140a037450f89f501d2262c04882c313ca27fc0a682b1021216a470140e993ea0ad44f289f504d23a8448640dd8cd23e8a06bc49b01ad030e36887771e7902d66ff82cb1bb1028e10c8e428117390c3f88e0280b703240ea404f9c5233ec0b38de6809b295c799860d01d900de0ce84271d0500862298010802714c4832400f88b6078401481ac8007003c67880031a02012c66582c702da3422007c00305aa3402001c00f000632ec0258ccb006e01340dd80dd023633e40e482948007016c01b804d009606ec67c81c91996046c0278d0d00be007402880a300420d1c045868d0dbe042c00180130cda0b9c0618d0b19e242f43e6408b801e013402581bb19f20724665811b213d016e007804d009606ec67c81c91996013c686805118ae00c4010805b1e8602f4032c2d7008d016e018800f009a012c0dd8cf90392332c08d805101164282010c30f0626342c1fa8d10801f03a467a820d004203a467a8037009a012c0dd8cf90392332c08d804f1a1a014462b803103d632ec06e868b040e011c05e84d3001e0c3c68c90ad1a1500de030801f0fca0184206805b0096332c0278d0d081e344468b849d1e7e184402681bb10120e743be80370822104c08d828d16c62d9c028827104e609bc67a874d04821c7c1a88207041a124c4088047016a0be41f1405b809e34346878311006e012c6658d17009a33e40e4806100be07ac65d827119ea083462b90151a26428c67840378096332c0278d0d1a2e103c688840d009a33e4030806501ea016c36380370c2211bc24b8d1280b7013c6868d0f0622013402581bb0efa332c68b840f1a2233e40e4811b00a2016c7c98cf1093e20241d483a31032095c3ff40f5809a012c665804f1a1a345c2078d11081a33e4030849d1e7e184401b86c50d0603e465d83f11a2503a6030801f1c35038618e81290cd9030e09980cf032211ec6894047808e38c40618da702a637b40b982cb1d1d037e2298e828187030c33b82cb1d1e0bb46f680c902ea33fa061c0c3008e38c2061ce9b09363a62023c181008e054c07a40479d360604061804715da15547988100808f011c0e040db8332069a023c1e501b610b4749842f081a030c0b3816919fe3a3c5a780e103b63a5c189804701be062430940df9d2e0c4c06f8ff681c33a340e181bf03ae1e6c0cb81bd04663a7427283aa81b7044c061c1e51d2e060401180db01c203a42aa8ded02ce05a467f8e8f01860e0c1c68e951d26122c02381f3208e04446a78e9700de02bc11981bf0dc9) (q (ReplayFast.packedGroup 6 0x16e435d804481ef0f4478589cf07a2442a006ca61001a298c48d858714510036530800d0242297400c8a5f01ee13cc06b8a4a801b2954530812114ba003453181270032297a093c5dd024229740068a63024e28d451c8a4a824f04848b88a5c812b02543b541218242298c093875b0021049e0908a63024e0b0c4cb8a2902562982093c12714aa0484531858f1f7a296c0988a5f0a3213e476c84410eb628fa098c1211bca298a093ca610242298c09382c3132e28a4095c5591dc22782093c1210de6298a090ca291f0e292a006ca610242297c0068a3f03d228d452583d113223da43b5918f13c104865258a610242177451a8a391ea628fc7cf826314b5048652581e914be052c48d40fb84761d8a059c4b101f5022e059808a82372bb44034119a19e176a08bc49f1db5044e231803a8197048412340bb8d52248a053c14d1e36029678c807d8ec23dfc2eb406d8e06017e480805f12222414186890e80bf23fc02f860b1f7a0ab448284fd121e24040cf807080bf017c038890512020ac4134875b120604241e8814d02a641b434c817902fe060405282c30115017e484875b12060aec0da89051202014e1e88672803301f405d801900be2a5c512858f00a63c84002863d0dc6032a00cc58f00fa014c02f8019014e28a403685e31472288a053c58f00fa014c00c80bb1e42001405382cd0ed23eb431e80cb89e6142c5804019822601f42c7805300be29f42ae85e314423c84002857d04b6159c8ac900309e6006205dc2c70e29029e02f89ef00da179451c8a8880fb029c03e80bb00da2b9205dc07d014e044c0a680bb0e021b4c7b4847500da0ce409e40bb9e4201b44e0407d82261c541568f2100fa053405d8f1906a639d44c7407d814e044c38a82ad00be3c8403e806d147a2b844de82690bc615ea05dc5610765029e790805f0e2a0ab408980a7019616dc1348117017607e44cf4117819609a42d78f2100be1c541568113014e15846f08a390ec2264c7848595122d032e08986050d961c54156805f1e42096c2a88055017601f406589c30bc6455c0f6856702f5032e02a81f122ba455c36785e3064a292a05dcf21138e294c08486050e2a0ab40f88fe3021a02ec36781af082e365436b8afc814f029c51d89bb1c4e2b52053c0a7131e032c51940a7814e26e44db85e30dad029e08481f1021a029c05d82ff15a1045612d857d09e64562089c25b0afa15942d283c722a6145401b86050a2e352c098410d8576049a082c5e104e9013631c804c81ef15f433840018002410201fc03f04f503be2e8820081db119c234804881bb43b44c140d3840a055a05fc00300cd02f60a18141153902ee3018fca80cf019c621823a80cf021c16580668157050c0a08a9a80eb2ad42318607236a18b2033c1fb15da08c2027c4a713cd009e234802680970ccc1dc8048801f02ac077800f0096013c3048292809f03bc025873901d9012e02780ef0156012c11d859101ba1ce2025c04b009e35cc69581170066010c00780ef0c2231bc16a82d71bde379c0e980bd00ce03248e68dfb0c5a01d46fb80bb1bc60a0414c831d06fe37e205dc63b071a114203ac1170066010c1898be280cf0cb4027c0ef001e02ac05d400f809603bc30880ab000e37340c28183001e2bb469586ad0eda00cc11d8cd50256010406e84c301a6411c08881130a0e0cf41b2807500de00a46fa828b04120c6432e8de706c63f22007c0071b9a060c0c28611015613141d68d73047631bc35680311bfa003c0d58067009e0e0c1f8853d063a147a033c1d3039e1fbc1038dde809f010c14c810908960fc428f400f9ae6010c30883fd026a0fc41f583fb017e147c1428df5001e380418c8ff51bbe019c384404b809e001c02586ad15da390c0b2815918cd02fe2e58104809f012c07780ab009e02ee09685eb04bd013e3088007065a03240ea81910272473408a840b07060e7c0278043017e317c64b8c9b00660c7416b8c9103a6031407b80ba817f010c018815b017e35646a882d7063a35341f181d301ef0424225404f9a42056c633404b800e050402780ab047637cc7bd804b025a0cb2027c0ab047603dc003812b075a037482381110226034c03a80290412083419e803f009e197411a800513da046435940f795da0d9c1d640ef800e005c00380ed01de03dc0958df31ef604b4025840a81ef03b400380f70d5a37cc7bd812d2182295a07bc0ab047503be2c88c170476102a076caed098a0754064859081bb001c06e80ed002e0eb421184290bd61c740a740ed81ba0a0c00340dd81ba3dec6f985eb065a10b409686e70f02097a06ec017000d02ae39b8ba680db121486e405794921d847848af4800f241c4b3800712c63d5c3b08f091256246439b8e86800f001c02b8070800f001c4b4806b8c7201b202bc00712d22464495826912ce015c4b08fbd059244fc4af85e300d62524301861512a901ae003875b12d1015e495800712d2246402b875b1291015e13482b10afa0424086850c800f24ac00386110572259c02b89490bf6192c3b985b9120d015e4b286090aa217ac1ed84dd1ffe01ac110829f09e6258412f89888027027405585f50bba037448c826912aa1cdc1e880570a66004a06ec5f50afa19c427984410db102ae04e80ab0bca0372055c63f123e09a430183f312b1) (ReplayFast.packedGroup 6 0xb5c877803b006a130c79180d2808b0b246f289648077181426581470c5a410c2f481e70a3a0cbc10483d908f900c600b8980802b092c06a4009821604ec16581910192047c00a8423084a0b2c09d810b13ce064406482d5019e02c4004806500a232ac7538eb31da23b1c68b8aed0062074c188821d019635aa00ac011021606dc00a802585961ce200ac153021604ec0c880cf00e60fda008c09d0022096c8b1803a80230094008897f002a260c4c2805f1eae1d9c02280dd0ad604544914045802200944c2805f1eae1d9c38580bb002b005401dc011004a103424380e2802b0094008840d002a248c79981090022009406c81531b010056046840d08c6044c0b683b5070600541bd4025815217ec008801d00be099c2f280b322b5006e00e85df00bd004e624823a80230074009801100363c84012401b8022004c00e801b000e1bcc161802580e20094490401b80260044490891f012a245a008c01d0036004c0088071004b00f402f401b8022042400e82b104d23c8400d804500bd006e02a89588023042400e82b1081a004c008801b1e420b0c4c086f3000e11046d78659221237ea00dc01d00e207c415882690035004e00e801312fa248413482b100d601c40f8801b92b6442436a874e8027103400e8637003601c479080250c06004c27889570bba03da012c01b00e201ac016401385861bcc79080130039006e00d80250036001c00e82b503e200b44ab814d00a614b410d814a80370074244840d0076006c009403b856a255c0cf802c80371814006c551003a096c006801b0b0200ec04e856722be090c04c837501ce08e4066877a8077017c00c898512420acc098895a803700644c289210bfa096c00e80711e5e1ddc2b38fad200625dc0b8821e801b006400e800d00e2023c00d805e801b003404e858104b6154486c85150a2e142c2b3915f04860264126837501ce00dc0b3823907061072006c019001a01344b8855d1246154400e805900e2157402f852716c200ea02cc43300bd013600c892304b600742f486e10a1e44fc038862712f20a34321400d8032007402680590ee63bcc3329013001a1b84038808f0e8e017a02cc5fb0572192a026c69100bd00ee04c90f321b1007600e8007009a118c00e8007009a019c04e80590c221e343c5803b0302063416b82d5122604440848dab0cfe011c1cc812903a60314389406780b20074003804d04521164304847f02920b543144059803a001c026875d126e24d41de83b5126224940428928809b0164498804d126e019c04e8929003a001c49a8085024e0412033c0591262013449b8933044624d2026c05912620074003822909061d6c0b48913013a01347c1405980b224d4499801d000e24dc06889250ac202cc2304059803a00960338006803b016449b801d1262009400c8932804b24d4012806909e6035c494406980d2041400e8f8d126101a6012806d126a28e4494402580b2022449b401d92520204034893300b224dc49a855900da12248198769003a025404e401d8e323eb42c785890122121401286a70be60072034c93300b224dc2c78489126a0cf4494892500d20e84015809d0682053a040c081125a24d449490130ec212dc0368059126e18c40808485013a0f4402f904f1225040602c8107126d0206494806d126a40cc3b586670ec23dfc3b487190dde016449b85590b1218e424486310452040408d847d0d5e0e84090834b069e0f3c2da83d70ae6020409c4101867a2c841c082f304a6080c27986a7073a45aa036c9350bca017a02cc06d126624d402c89250e6a1d8428d815a80db01b449a8059124a15fc08089290ec23d4c19c8f7f1f3e1cf43538fab0139040649a8059124a01b41668133125901b6498810100da24ca080c0c7126901b649a806d02ae24b42b8822904a6181c28489251d9a0e8404e85fb039a040202cc93500b224c4063893302ae24b42b482f30e1e01b635385f900d9055e49a85e304b208b202cc929126a055c49685e3202641643b0809d0a363e7c3538fab00b1055e81b80599266056c02f87730cca1dd4385815700b1056e322892901660c1a02cc92d070213cc02c4157a02624d2044c75b013901ee2f682f3011201ec200414f804a1a9a08cc2bb021205f47ce40d585ae0b2408c80d48297011c16486f2828f18b4314833303dd04f60a3808a821f3ccc19640998b02159c0fb915f052e026205dc0bb1305041651080e9150a0afc54181050f2229f2082c1051502043c53f857f0267096c858410f950627ac2f280e9021e2a12082c56b13d617b4082877501d23e8454241158bda0412074c0e9022a019c53d41159506046c540875b027a29e408a809514fd045608d8a810eb604f45418a79022a035a08dc01901d329fc53c8a8313d617947ab875b027a288413280e8822f08ec21b4073822e01cc099811b031e11ba08dc3f10236310c13e411b88c60fc430284d0822f092408b91cc81cb2ae41348a6c80cf0ef48b7403981ca00e4033856281cb00e408d8e1300ce344c0ba82cb1d6102562ee85f50882025481940db81ca036a09cc2e5099e123209ac0ab1c29041638586b70d5243ec0824131829a0aaa095c14313b23fb2093c47b076a072a069c0d30059017631f86410b5a16bc295805d05510486015800481ef09a415880f6808b))) (q (ReplayFast.packedGroup 6 0x160048001010e00240008005086e004a002c003000e000400b8009030e00440068a0b070600540078283000a064c7ff8b1500162b9a007c019006e1404162800e802b1a6c015401380060004004801322660042009c00900020a0c00180070002005c00483f1070605ac1e6801f008605cc05182c700fe1cb43168013002a00a407e85eb047a0fec265860708be0b140b191b5042e09742368046802b18b407f806f156602bc1c48607006e0a4401a40138bd6132c05682c48013004c00e801505aa06040108df119ba010416b8009016a37a47068177043a074c05b8d7d048a2bb409686b11a5a013c01980e11c110086009801505963acc0ba8d168027005400982d7002a000401183f6803b3b6c00ac01508fe0b2c0878001017e005600082d5002e3ffc0124011954e00360068001152a280402b8662801b0054006875b02a600040a180110ab240d43b08f7f017211cc54385ad0a6900560008187001a054c0a18011002a18140108ddd05aa2aca00ac0010286025a008c019036500360008143001a048c87887211ed23e843b5866313bd00360a980010286003400880a5206900462ac814310922aa442689f91eae179c0c385e50ed21dac08280150c9a04ac3948693087e0e9c1d48a9302be0f6c07880f30e2e2abc0d98611213a3c1c17281a309e9003600689f90002050c17d802f020900360068027056227a2006c0010286179478c8a09069a175a000c01d00be099c0068001005a00442f2803b025e029c4c1403b92b2257415c80f88023004401d848512b600747c38984801b017c00e8011001a00ec0978f57007a1d840388f7f1e12175c619895c807700740a991091c29003600e805f002212140069127130a257478c807d1ead0036133812f22120a92000c0110c12003400040198032000201bd15f000100d62c78078805f450c000402b8b4e0002013c14d004d001630f8004804f3c64153852b1625001630d820e800300bc01d804b0286009c0228035000a013402487610bc63dfc0958473151a0f3c0488000804f00bc0258027006e2aec3b08f7f1e1203ac0a24005806a01343b08f7f005e00ec01584df13222a341e78001890a0004002404d8c8200ea022c02f029a011401d404b805e00ec498814d008b029402e4035807615742b0804501d100b63ad8010800b00b400286390d4e06d44e9840d0212012c27886050bd605bc01a8da0809700bc01d8a41208a0122013c04b005a00bc01d8fa10ee63d4c332893f2026009c4b6404b805a17f415f802f1d2200ea01bc03b20263be401b40499556009c0824045804e2aaa01bcadb004e2c62017c04509e200ec0248af70bba00dc5718a4f005e1d9c38583b11405012654d8a4f008a040c01b8ae30de60b0c4e2810d20762bea022c03b1d9217ac01b8ae3149e1d9c3b08fe90a363c2434b8fa1160a18e430281551bca3c8454d82c9138a3e0c1348a190e76011c1c78655023206bc2ba8f3715f500de3ad8a4f160a3e847a4802f9d9200ea013c045004e0cf40178b210702078c2f6803700ee14842c2801102a6016405582010b9e17440294037964206a4626838103c60bcc2b4858b0096020c04f912c804f00bc590838103c60bcc2b485110092009c03780368093012402580a12259009e1798026805f2c841798569009a054c02a8b210702078c01780ed00f60d84028804901fa01840d4833d05e617b402d82010b8a18a202dc37d070a024c0a8405587022c840f180510a42161419e805902a6015202cc5c5040101561c08b2103c601442908585008a0cf42f6802f0092004409b807b01560fac07780539776069a028c2f307022c842b48333009b08348964045808a0e0459085ed05e63584026843f09e213cc01d80f5005901361ed8407009a18e430680da809b10240a98017026901161ed82f3164217b43048453213a2994576832101b60cec0a9802f071a07443b7403b957225f45818a6d007605743ad8b28807729b40288b29008a2c3c55c803b009a13c2028c16116050136016826915e22c0c15883d10f5605340dc4045805a2bc437982ad20762ae458f8b0300a606d416189d480772bc46f28ab9005a0ac40728b03029a1b54161838b13a900d68a58e2309f500c603180238596016c37980c905aa41a40148023015e45840fb858d046e01d470a8143015606540e280c70179006e5e98bb502b22d1200acabf155209444fc400785ae0b2416984e7000e00d400a801b12fe26142ac805f04963b84038401b85ae0b2401a8007002a050416984e7023a061c58a8b110ab219043b08f0915ea296200acaa9126e061c5ec8153101e045c045400785920b5c003801d049608240d881530449001e00a80070c22005c2f8801a800f005401d803105720b4c1648e9f05ae390c092803b09ce001c0c3897d008a099c1358269034a081c73540458572030c38c823f031215c41528773027e3bcc40782a30a56165c1ce80df0145001e16b82c905a6139c01d82b9161e460c3b980071e0a282a01dc2b91de2050404d805e8037092c00d8070806b0b24022860d09de00d401d4045806a18e400a82c905ae04f41058260806b005401a8611002e024400840358496096c1648015008a00d400b803b09de1834008403b802a18e416482d70a7209840a9808a806b0b247de801505a6) (q (ReplayFast.packedGroup 2 0x1a8a002c0010072000c0048001000a2bb407d80170b8a173c3d7845308720e343b740058002005c0018009100e084c23e835906ca028484e87af090e162401f4003800200241418aed00121d8c0048001000a17142e78c430036000c00b87af071a114c21b8438800b0024000800506462bb426282c90061) (ReplayFast.packedGroup 0 0x153001200140018001001608ec003400b800a3122003c0c115da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23314 : (runProg 6 (evenMask 217) (s23314,get4 s23314 0) p23314).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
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
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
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
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h46 h47 h64 h78 h79 h86 h91 h94 h96 h103 h106 h109 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u86 Z1528 86) 94) 96)
  have u90 := (R u96 (R u94 (R u86 Z1537 86) 94) 96)
  have u126 := (R u96 (R u94 (R u86 Z1541 86) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23314 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4334 u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u94 (R u86 Z1107 86) 94),(R (R Z5390 u90 90) u109 109),(R u94 (R u86 Z1107 86) 94),(R u94 (R u86 Z1107 86) 94)⟩,⟨(R u106 Z2183 106),Z6470,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z3014 57),Z7368,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u1 Z181 1),Z4609,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1349,(R Z5529 u93 93),Z1349,Z1349⟩,⟨Z2433,Z6786,Z2433,Z2433⟩,⟨Z3382,(R (R Z7617 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z493,(R (R (R Z4785 u78 78) u90 90) u93 93),Z493,Z493⟩,⟨Z1789,(R Z5832 u109 109),Z1789,Z1789⟩,⟨Z2675,(R (R Z6991 u64 64) u128 128),Z2675,Z2675⟩,Z3724⟩,⟨⟨Z758,(R (R Z4901 u78 78) u126 126),Z758,Z758⟩,⟨(R u103 Z2011 103),Z6162,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2836 117),(R (R Z7187 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3970⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4361 u91 91) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1154,(R (R Z5419 u91 91) u93 93),Z1154,Z1154⟩,⟨Z2221,(R Z6642 u47 47),Z2221,Z2221⟩,⟨Z3094,Z7411,Z3094,Z3094⟩⟩,⟨⟨(R u86 Z270 86),Z4649,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R (R Z1444 u90 90) u91 91),(R (R Z5565 u93 93) u109 109),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2489,(R Z6859 u46 46),Z2489,Z2489⟩,⟨Z3471,(R (R Z7717 u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4811 u78 78) u91 91) u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u4 Z1838 4),Z5865,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2717,Z7044,Z2717,Z2717⟩,Z3762⟩,⟨⟨Z864,(R Z5221 u91 91),Z864,Z864⟩,⟨Z2044,Z6234,Z2044,Z2044⟩,⟨(R Z2907 u128 128),(R (R Z7226 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩,(R (R Z4042 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4406 u93 93),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1189,(R Z5476 u91 91),Z1189,Z1189⟩,⟨Z2248,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2248,Z2248⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7458 u47 47),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z351 4),Z4692,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u15 Z1573 15),(R Z5672 u109 109),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6908,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3578,(R (R Z7817 u64 64) u128 128),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z602 15),(R Z4846 u78 78),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u117 Z1907 117),(R Z6016 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2741 117),(R (R Z7081 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3826⟩,⟨⟨(R Z969 u91 91),(R Z5283 u126 126),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u103 Z2066 103),Z6302,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u121 Z2933 121),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4241⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4498,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u96 Z1228 96),(R (R Z5497 u91 91) u126 126),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2279 106),(R Z6744 u46 46),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3321,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z415 65),Z4726,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1698 65),(R Z5790 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2635,(R (R Z6931 u64 64) u128 128),Z2635,Z2635⟩,Z3641⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4884 u78 78),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1965,(R Z6092 u47 47),Z1965,Z1965⟩,⟨(R u53 Z2761 53),Z7145,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3873⟩,⟨⟨(R u68 Z1010 68),(R (R Z5321 u90 90) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u121 Z2123 121),Z6370,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2950 57),Z7321,(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4289 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4344 u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u94 (R u86 Z1116 86) 94),(R Z5400 u90 90),(R u94 (R u86 Z1116 86) 94),(R u94 (R u86 Z1116 86) 94)⟩,⟨(R u106 Z2187 106),Z6498,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z3028 121),(R Z7385 u47 47),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4625 u109 109),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1364,(R Z5553 u93 93),Z1364,Z1364⟩,⟨Z2454,(R Z6790 u47 47),Z2454,Z2454⟩,⟨Z3418,(R (R Z7632 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4794 u78 78) u90 90),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u103 Z1808 103),(R Z5836 u109 109),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2694,(R (R Z7008 u64 64) u128 128),Z2694,Z2694⟩,Z3729⟩,⟨⟨(R u15 Z767 15),(R Z5204 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u103 Z2018 103),Z6172,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7194,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,(R (R Z3985 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4373 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1161,(R (R Z5425 u91 91) u93 93),Z1161,Z1161⟩,⟨Z2228,Z6654,Z2228,Z2228⟩,⟨(R Z3101 u128 128),Z7425,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4665 u126 126),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R Z1472 u30 30),(R Z5571 u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2498,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2498,Z2498⟩,⟨Z3505,(R (R Z7732 u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4818 u78 78) u93 93) u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u68 Z1854 68),(R Z5871 u126 126),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2724 53),Z7056,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3780⟩,⟨⟨(R u86 Z897 86),(R Z5228 u93 93),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z2050,Z6266,Z2050,Z2050⟩,⟨(R Z2911 u128 128),Z7243,(R Z2911 u128 128),(R Z2911 u128 128)⟩,(R Z4190 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4417 u93 93),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R Z5481 u91 91) u109 109),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R Z2266 u42 42),(R (R (R Z6708 u47 47) u64 64) u128 128),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3233 u64 64),(R Z7464 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),Z4698,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z5677,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2582,(R Z6914 u47 47),Z2582,Z2582⟩,⟨Z3586,(R (R Z7832 u64 64) u128 128),Z3586,Z3586⟩⟩,⟨⟨(R u15 Z613 15),(R Z4869 u78 78),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1937,(R (R Z6026 u64 64) u128 128),Z1937,Z1937⟩,⟨(R u117 Z2745 117),Z7098,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3833⟩,⟨⟨(R u4 Z978 4),(R Z5291 u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2073,Z6326,Z2073,Z2073⟩,⟨(R u121 Z2937 121),Z7295,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4250⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4506 u126 126),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1248 57),(R (R Z5501 u91 91) u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2284 106),(R Z6761 u47 47),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3341,(R (R Z7511 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4769 u78 78) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1738 u42 42),Z5802,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2659,Z6940,Z2659,Z2659⟩,Z3647⟩,⟨⟨(R u15 Z708 15),(R Z4888 u78 78),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1971,(R (R Z6100 u64 64) u128 128),Z1971,Z1971⟩,⟨(R u117 Z2785 117),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3877⟩,⟨⟨(R u68 Z1016 68),(R (R Z5326 u90 90) u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u106 Z2167 106),(R Z6390 u47 47),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2974 121),(R Z7340 u47 47),(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R Z4298 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4352 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u86 Z1121 86),(R Z5405 u90 90),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2204,Z6526,Z2204,Z2204⟩,⟨Z3052,(R (R Z7392 u46 46) u47 47),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z214 65),(R Z4633 u109 109),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1403,(R (R Z5557 u93 93) u126 126),Z1403,Z1403⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6820,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3454,(R (R Z7666 u64 64) u128 128),Z3454,Z3454⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4798 u78 78) u90 90),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u4 Z1825 4),Z5849,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2706,(R (R Z7030 u64 64) u128 128),Z2706,Z2706⟩,Z3737⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z5213 u91 91),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u103 Z2024 103),Z6190,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2878,(R Z7199 u47 47),Z2878,Z2878⟩,(R Z4022 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4387 u93 93),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1169,(R Z5445 u91 91),Z1169,Z1169⟩,⟨Z2235,(R (R Z6670 u64 64) u128 128),Z2235,Z2235⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7433 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z334,Z4678,Z334,Z334⟩,⟨(R u15 Z1565 15),(R Z5577 u93 93),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R Z2504 u128 128),Z6885,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3550,(R (R (R Z7793 u46 46) u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4822 u78 78) u93 93),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u68 Z1862 68),Z5966,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2731 53),Z7070,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3786⟩,⟨⟨Z919,(R (R Z5233 u93 93) u126 126),Z919,Z919⟩,⟨(R Z2055 u39 39),(R Z6278 u46 46),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u57 Z2921 57),(R Z7261 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z4206⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4478,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u96 Z1213 96),(R (R Z5485 u91 91) u109 109),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2270 106),Z6716,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3254,(R (R Z7473 u64 64) u128 128),Z3254,Z3254⟩⟩,⟨⟨(R u68 Z372 68),Z4705,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1640 96),(R Z5682 u109 109),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2607,Z6920,Z2607,Z2607⟩,⟨Z3594,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3594,Z3594⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z4874 u78 78) u126 126),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R Z1949 u46 46),Z6038,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2750 117),Z7119,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3854⟩,⟨⟨(R u4 Z986 4),(R Z5305 u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u57 Z2095 57),(R Z6338 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2941 121),Z7300,(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R (R Z4258 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4589 u109 109),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1302,(R (R Z5506 u91 91) u126 126),Z1302,Z1302⟩,⟨(R (R Z2316 u46 46) u47 47),Z6772,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3355,(R (R (R Z7565 u47 47) u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z440,(R Z4777 u78 78),Z440,Z440⟩,⟨Z1750,(R Z5812 u126 126),Z1750,Z1750⟩,⟨Z2665,(R (R Z6945 u64 64) u128 128),Z2665,Z2665⟩,Z3677⟩,⟨⟨(R u15 Z716 15),(R Z4893 u78 78),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1975,Z6114,Z1975,Z1975⟩,⟨(R u53 Z2808 53),Z7176,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3881⟩,⟨⟨(R u53 Z1038 53),(R (R Z5335 u90 90) u93 93),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u106 Z2175 106),Z6418,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z3000 57),(R Z7350 u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R (R Z4305 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4356 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1134,(R Z5412 u90 90),Z1134,Z1134⟩,⟨(R Z2214 u47 47),Z6602,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3075 u64 64),Z7398,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z250,(R (R Z4641 u109 109) u126 126),Z250,Z250⟩,⟨(R Z1419 u32 32),(R (R Z5561 u93 93) u109 109),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2482,Z6850,Z2482,Z2482⟩,⟨Z3462,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4806 u78 78) u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u4 Z1833 4),Z5859,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2713,(R (R Z7036 u64 64) u128 128),Z2713,Z2713⟩,Z3756⟩,⟨⟨(R u65 Z845 65),(R Z5217 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u103 Z2028 103),Z6226,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2891,Z7215,Z2891,Z2891⟩,(R Z4034 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4397 u93 93),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1178,(R Z5451 u91 91),Z1178,Z1178⟩,⟨Z2239,Z6682,Z2239,Z2239⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7443 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4685 u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u15 Z1569 15),(R (R Z5582 u93 93) u126 126),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6892,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3570,Z7806,Z3570,Z3570⟩⟩,⟨⟨(R u68 Z589 68),(R Z4840 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u53 Z1879 53),Z6002,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2737 117),Z7075,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3797⟩,⟨⟨(R Z964 u91 91),Z5252,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u103 Z2060 103),(R (R Z6290 u64 64) u128 128),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u57 Z2929 57),(R (R Z7277 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4230⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4490,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z5493 u91 91),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2274,Z6733,Z2274,Z2274⟩,⟨(R Z3259 u128 128),Z7477,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u68 Z379 68),Z4717,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1649 96),(R Z5700 u126 126),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2611,Z6927,Z2611,Z2611⟩,⟨Z3620,(R (R Z7848 u64 64) u128 128),Z3620,Z3620⟩⟩,⟨⟨Z654,(R (R Z4880 u78 78) u109 109),Z654,Z654⟩,⟨Z1959,Z6074,Z1959,Z1959⟩,⟨(R u53 Z2755 53),Z7140,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3861⟩,⟨⟨(R u68 Z999 68),(R Z5310 u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u57 Z2102 57),(R (R Z6348 u64 64) u128 128),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2945 121),(R Z7304 u47 47),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R (R Z4281 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4598,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1312,(R (R Z5524 u93 93) u109 109),Z1312,Z1312⟩,⟨(R Z2321 u47 47),Z6781,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3373,Z7581,Z3373,Z3373⟩⟩,⟨⟨(R Z464 u42 42),(R Z4781 u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1773,(R Z5820 u109 109),Z1773,Z1773⟩,⟨Z2671,(R (R Z6970 u64 64) u128 128),Z2671,Z2671⟩,Z3718⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z4897 u78 78),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u103 Z2007 103),Z6150,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2821 53),Z7183,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3885⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R (R Z5339 u90 90) u93 93),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u106 Z2179 106),Z6442,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z3010 57),Z7364,(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R (R Z4314 u91 91) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4337 u91 91) u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u86 Z1108 86),(R (R Z5393 u90 90) u109 109),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u106 Z2184 106),(R Z6482 u47 47),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z3015 57),(R (R Z7369 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u1 Z182 1),Z4610,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1353,(R (R Z5530 u93 93) u126 126),Z1353,Z1353⟩,⟨(R u103 Z2435 103),Z6787,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3413,(R (R Z7622 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z499 15),(R (R Z4790 u78 78) u90 90),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R Z1790 u39 39),(R (R Z5833 u109 109) u126 126),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2677,Z7004,Z2677,Z2677⟩,Z3725⟩,⟨⟨(R u15 Z759 15),(R Z4902 u78 78),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u103 Z2012 103),(R (R Z6166 u64 64) u128 128),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2843 117),Z7190,(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z3981 u78 78)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4362 u91 91) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1155,(R (R Z5422 u91 91) u93 93),Z1155,Z1155⟩,⟨Z2222,Z6646,Z2222,Z2222⟩,⟨Z3098,Z7412,Z3098,Z3098⟩⟩,⟨⟨(R Z276 u78 78),Z4650,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1469 u30 30),(R Z5568 u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2491,(R Z6865 u46 46),Z2491,Z2491⟩,⟨Z3491,(R (R Z7722 u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4812 u78 78) u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u68 Z1848 68),(R Z5866 u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2718,Z7048,Z2718,Z2718⟩,Z3763⟩,⟨⟨Z879,(R Z5223 u93 93),Z879,Z879⟩,⟨Z2045,Z6236,Z2045,Z2045⟩,⟨Z2908,Z7229,Z2908,Z2908⟩,(R (R Z4043 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4410 u93 93),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1192,(R Z5477 u91 91),Z1192,Z1192⟩,⟨Z2259,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2259,Z2259⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z7460 u64 64) u128 128),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u4 Z352 4),Z4693,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1588 96),Z5673,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2560,Z6909,Z2560,Z2560⟩,⟨Z3579,(R (R Z7822 u64 64) u128 128),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z603 15),(R (R Z4847 u78 78) u126 126),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6018 u47 47),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2742 117),Z7087,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3827⟩,⟨⟨Z970,(R Z5286 u109 109),Z970,Z970⟩,⟨Z2068,Z6306,Z2068,Z2068⟩,⟨(R u121 Z2934 121),(R Z7290 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4242⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4501,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1235,(R Z5498 u91 91),Z1235,Z1235⟩,⟨(R u106 Z2280 106),(R (R Z6747 u64 64) u128 128),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3325,(R Z7486 u47 47),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z418 65),(R Z4729 u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1706,(R Z5792 u109 109),Z1706,Z1706⟩,⟨Z2639,Z6934,Z2639,Z2639⟩,Z3642⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4885 u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1966,(R (R Z6097 u64 64) u128 128),Z1966,Z1966⟩,⟨(R u117 Z2780 117),Z7150,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3874⟩,⟨⟨(R u68 Z1012 68),(R (R Z5323 u90 90) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u121 Z2125 121),Z6374,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2951 57),Z7323,(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4290 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4345 u91 91),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u94 (R u86 Z1117 86) 94),(R (R Z5401 u90 90) u126 126),(R u94 (R u86 Z1117 86) 94),(R u94 (R u86 Z1117 86) 94)⟩,⟨(R u106 Z2188 106),Z6506,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z3036 121),(R (R Z7387 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4626 u109 109),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1367,(R Z5554 u93 93),Z1367,Z1367⟩,⟨Z2472,(R (R Z6792 u64 64) u128 128),Z2472,Z2472⟩,⟨Z3427,Z7641,Z3427,Z3427⟩⟩,⟨⟨Z517,(R (R Z4795 u78 78) u90 90),Z517,Z517⟩,⟨Z1815,(R (R Z5837 u109 109) u126 126),Z1815,Z1815⟩,⟨Z2697,(R (R Z7015 u64 64) u128 128),Z2697,Z2697⟩,Z3732⟩,⟨⟨(R Z784 u32 32),(R Z5205 u90 90),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u103 Z2020 103),Z6174,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2847 117),Z7196,(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R (R Z3993 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4374 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1163,(R (R Z5427 u91 91) u93 93),Z1163,Z1163⟩,⟨Z2230,(R Z6658 u46 46),Z2230,Z2230⟩,⟨Z3102,Z7428,Z3102,Z3102⟩⟩,⟨⟨(R u103 Z317 103),(R Z4666 u126 126),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1473,(R Z5573 u93 93),Z1473,Z1473⟩,⟨(R Z2501 u128 128),(R (R (R Z6882 u47 47) u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3540,(R (R Z7781 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4819 u78 78) u93 93),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u68 Z1857 68),Z5954,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2725 53),Z7059,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3782⟩,⟨⟨(R u86 Z903 86),(R Z5229 u93 93),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R Z2051 u39 39),Z6270,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u57 Z2914 57),(R (R Z7247 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4194 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4418 u93 93),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R (R Z5482 u91 91) u109 109),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2267,(R (R Z6710 u64 64) u128 128),Z2267,Z2267⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7465 u47 47),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z366 68),Z4699,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5678 u126 126),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2583,(R (R Z6916 u64 64) u128 128),Z2583,Z2583⟩,⟨Z3589,Z7835,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z614 15),(R Z4870 u78 78),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R Z1945 u46 46),Z6030,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2747 117),Z7099,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3835⟩,⟨⟨(R u4 Z980 4),Z5294,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2076,Z6330,Z2076,Z2076⟩,⟨(R u121 Z2938 121),Z7296,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4253 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4507 u126 126),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u57 Z1253 57),(R Z5503 u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2285,(R (R Z6763 u64 64) u128 128),Z2285,Z2285⟩,⟨Z3351,(R (R Z7538 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4770 u78 78) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u106 Z1743 106),Z5807,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2660,Z6941,Z2660,Z2660⟩,Z3651⟩,⟨⟨(R u15 Z710 15),(R Z4889 u78 78),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1972,Z6102,Z1972,Z1972⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z3878⟩,⟨⟨Z1018,(R (R Z5328 u90 90) u93 93),Z1018,Z1018⟩,⟨(R u106 Z2169 106),Z6394,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7341,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩,(R Z4301 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4353 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u94 (R u86 Z1122 86) 94),(R Z5408 u90 90),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨Z2209,(R (R Z6530 u64 64) u128 128),Z2209,Z2209⟩,⟨Z3072,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z225,(R Z4634 u109 109),Z225,Z225⟩,⟨Z1404,(R Z5558 u93 93),Z1404,Z1404⟩,⟨(R (R Z2479 u47 47) u64 64),Z6823,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3456,(R (R Z7672 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R (R Z4799 u78 78) u91 91) u93 93),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u4 Z1827 4),(R Z5850 u126 126),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2707,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2707,Z2707⟩,Z3738⟩,⟨⟨(R u1 Z814 1),(R (R Z5214 u91 91) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 Z2025 103),Z6210,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z2880 u64 64),(R (R Z7201 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4023 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4390 u93 93) u109 109),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1172,(R (R Z5446 u91 91) u109 109),Z1172,Z1172⟩,⟨Z2236,(R (R Z6672 u64 64) u128 128),Z2236,Z2236⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7435,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4681,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1566,(R (R Z5579 u93 93) u126 126),Z1566,Z1566⟩,⟨(R Z2505 u128 128),Z6886,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3563,(R (R (R Z7795 u47 47) u64 64) u128 128),Z3563,Z3563⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4823 u78 78) u93 93),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u68 Z1863 68),Z5970,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2732 53),Z7071,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3787⟩,⟨⟨Z924,(R Z5234 u93 93),Z924,Z924⟩,⟨Z2056,(R Z6280 u46 46),Z2056,Z2056⟩,⟨(R u57 Z2922 57),(R Z7262 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z4218⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4481 u109 109),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u96 Z1216 96),(R (R (R Z5486 u91 91) u109 109) u126 126),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2271 106),Z6719,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3256,Z7474,Z3256,Z3256⟩⟩,⟨⟨(R u68 Z373 68),(R Z4713 u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R Z5683 u109 109),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2608,Z6921,Z2608,Z2608⟩,⟨Z3595,(R (R Z7842 u64 64) u128 128),Z3595,Z3595⟩⟩,⟨⟨(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),(R Z4875 u78 78),(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109)⟩,⟨(R Z1950 u46 46),Z6040,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2752 117),Z7123,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3858⟩,⟨⟨(R u4 Z987 4),Z5307,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u57 Z2097 57),(R Z6340 u47 47),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2942 121),Z7301,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4265 u90 90)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4590 u109 109),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1304,(R Z5507 u91 91),Z1304,Z1304⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z6778 u64 64) u128 128),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3357,(R (R Z7566 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z452,(R Z4778 u78 78),Z452,Z452⟩,⟨(R u106 Z1755 106),Z5813,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2666,Z6946,Z2666,Z2666⟩,Z3690⟩,⟨⟨(R u15 Z717 15),(R Z4894 u78 78),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1976,Z6126,Z1976,Z1976⟩,⟨(R u53 Z2810 53),Z7179,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3882⟩,⟨⟨(R u53 Z1039 53),(R (R Z5336 u90 90) u93 93),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u106 Z2176 106),Z6422,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z3001 57),(R (R Z7352 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R (R Z4306 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4357 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1135,(R Z5414 u90 90),Z1135,Z1135⟩,⟨(R Z2215 u47 47),(R (R Z6626 u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3087,Z7399,Z3087,Z3087⟩⟩,⟨⟨(R Z251 u22 22),(R (R Z4642 u109 109) u126 126),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R Z1420 u32 32),(R (R Z5562 u93 93) u109 109),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2484,Z6851,Z2484,Z2484⟩,⟨Z3465,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4807 u78 78) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u4 Z1834 4),(R Z5860 u126 126),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2714,Z7037,Z2714,Z2714⟩,Z3758⟩,⟨⟨(R u65 Z849 65),(R Z5218 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 Z2029 103),(R (R Z6229 u64 64) u128 128),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2897,Z7216,Z2897,Z2897⟩,(R Z4038 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4398 u93 93),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1179,(R (R Z5452 u91 91) u126 126),Z1179,Z1179⟩,⟨Z2240,(R (R Z6686 u64 64) u128 128),Z2240,Z2240⟩,⟨(R (R Z3179 u46 46) u64 64),Z7455,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4686 u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u15 Z1570 15),(R Z5583 u93 93),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6900 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3574,(R (R Z7807 u64 64) u128 128),Z3574,Z3574⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4841 u78 78) u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u53 Z1891 53),Z6006,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2738 117),Z7077,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3806⟩,⟨⟨Z966,(R Z5256 u126 126),Z966,Z966⟩,⟨(R u103 Z2061 103),(R (R Z6292 u64 64) u128 128),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u121 Z2930 121),(R Z7279 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4233⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4493,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R Z5494 u91 91),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2275,Z6734,Z2275,Z2275⟩,⟨(R Z3260 u128 128),(R (R Z7478 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z387,Z4718,Z387,Z387⟩,⟨(R (R u96 Z1657 96) u128 128),Z5704,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2613,(R Z6928 u46 46),Z2613,Z2613⟩,⟨Z3633,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z3633,Z3633⟩⟩,⟨⟨Z657,(R (R (R Z4881 u78 78) u109 109) u126 126),Z657,Z657⟩,⟨Z1961,Z6078,Z1961,Z1961⟩,⟨(R u53 Z2756 53),(R Z7141 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3862⟩,⟨⟨(R u68 Z1002 68),Z5311,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6350,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2946,Z7305,Z2946,Z2946⟩,(R (R Z4282 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4604,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1313 u30 30),(R Z5525 u93 93),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u106 Z2385 106),Z6782,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3375,Z7582,Z3375,Z3375⟩⟩,⟨⟨(R Z466 u42 42),(R (R Z4782 u78 78) u126 126),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1779,(R Z5828 u109 109),Z1779,Z1779⟩,⟨Z2672,Z6973,Z2672,Z2672⟩,Z3719⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z4898 u78 78),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u103 Z2008 103),(R Z6154 u46 46),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2833 117),(R Z7184 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3886⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),(R Z5354 u90 90),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u106 Z2180 106),(R (R Z6446 u64 64) u128 128),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3011 57),Z7365,(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R Z4321 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4338 u91 91) u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R (R Z5394 u90 90) u109 109),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨(R u106 Z2185 106),(R (R Z6490 u64 64) u128 128),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z3026 121),(R (R Z7376 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4614 u126 126),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1358,(R Z5531 u93 93),Z1358,Z1358⟩,⟨(R u103 Z2444 103),Z6788,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3415,(R (R Z7626 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z500 15),(R (R (R Z4791 u78 78) u90 90) u109 109),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u103 Z1796 103),(R Z5834 u109 109),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2690,(R Z7005 u46 46),Z2690,Z2690⟩,Z3726⟩,⟨⟨(R u15 Z760 15),(R (R Z4903 u78 78) u126 126),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u103 Z2013 103),(R (R Z6168 u64 64) u128 128),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7191,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4365 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1157,(R (R (R Z5423 u91 91) u93 93) u109 109),Z1157,Z1157⟩,⟨Z2224,(R (R Z6650 u64 64) u128 128),Z2224,Z2224⟩,⟨(R Z3099 u128 128),(R Z7419 u46 46),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z281,Z4654,Z281,Z281⟩,⟨(R Z1470 u30 30),(R Z5569 u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2493,(R (R Z6873 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3493,(R (R Z7726 u64 64) u128 128),Z3493,Z3493⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4814 u78 78) u93 93),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u68 Z1851 68),(R Z5869 u126 126),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2721 53),(R (R Z7052 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3775⟩,⟨⟨(R Z885 u22 22),(R Z5226 u93 93),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z2046,Z6250,Z2046,Z2046⟩,⟨(R Z2909 u128 128),Z7236,(R Z2909 u128 128),(R Z2909 u128 128)⟩,(R Z4045 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4413 u93 93) u126 126),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5478 u91 91),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2261,(R Z6702 u47 47),Z2261,Z2261⟩,⟨Z3211,Z7462,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z353 4),Z4694,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u93 93),Z5675,(R (R (R Z1605 u79 79) u91 91) u93 93),(R (R (R Z1605 u79 79) u91 91) u93 93)⟩,⟨Z2576,Z6910,Z2576,Z2576⟩,⟨Z3582,(R (R Z7826 u64 64) u128 128),Z3582,Z3582⟩⟩,⟨⟨Z609,(R Z4848 u78 78),Z609,Z609⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6020 u47 47),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2743 117),(R Z7091 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3829⟩,⟨⟨(R u4 Z973 4),(R Z5288 u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2070,Z6318,Z2070,Z2070⟩,⟨(R u121 Z2935 121),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4245 u126 126)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4502,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u57 Z1239 57),(R Z5499 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2281 106),Z6749,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3331,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z421 65),(R Z4730 u126 126),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1712,(R (R Z5794 u109 109) u126 126),Z1712,Z1712⟩,⟨Z2646,Z6937,Z2646,Z2646⟩,Z3644⟩,⟨⟨(R u15 Z706 15),(R Z4886 u78 78),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1968,(R (R Z6098 u64 64) u128 128),Z1968,Z1968⟩,⟨(R u117 Z2782 117),(R (R Z7162 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3875⟩,⟨⟨(R u68 Z1013 68),(R (R Z5324 u90 90) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u106 Z2163 106),Z6378,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2953 57),(R (R Z7331 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4291 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4346 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u94 (R u86 Z1119 86) 94),(R Z5403 u90 90),(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,⟨Z2189,Z6510,Z2189,Z2189⟩,⟨(R u121 Z3037 121),(R Z7389 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4629 u109 109),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1394,(R Z5555 u93 93),Z1394,Z1394⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6802 u46 46),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3428,(R (R Z7642 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4796 u78 78) u90 90),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1818,Z5838,Z1818,Z1818⟩,⟨Z2701,(R (R Z7021 u64 64) u128 128),Z2701,Z2701⟩,Z3733⟩,⟨⟨(R u96 Z803 96),(R (R Z5208 u91 91) u93 93),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u103 Z2021 103),Z6176,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7197,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,(R (R Z3995 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4385 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1165,(R (R Z5428 u91 91) u93 93),Z1165,Z1165⟩,⟨Z2233,(R Z6662 u47 47),Z2233,Z2233⟩,⟨(R Z3103 u128 128),(R Z7430 u46 46),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u103 Z323 103),Z4670,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1553,(R (R Z5575 u93 93) u126 126),Z1553,Z1553⟩,⟨Z2502,(R (R Z6883 u64 64) u128 128),Z2502,Z2502⟩,⟨Z3546,(R (R Z7786 u64 64) u128 128),Z3546,Z3546⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4820 u78 78) u93 93),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u68 Z1859 68),Z5958,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2728 53),(R Z7065 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3783⟩,⟨⟨(R Z914 u90 90),(R Z5231 u93 93),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z2052 u39 39),Z6273,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z2917 57),Z7259,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4196 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4419 u93 93),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1211 86),(R (R Z5483 u91 91) u109 109),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R Z2268 u42 42),(R (R Z6712 u64 64) u128 128),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7467 u64 64) u128 128),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4701 u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1637 96),Z5679,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2585,Z6917,Z2585,Z2585⟩,⟨Z3591,(R (R Z7836 u64 64) u128 128),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z615 15),(R Z4872 u78 78),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1946 u46 46),Z6034,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2748 117),Z7109,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3837⟩,⟨⟨(R u4 Z982 4),Z5297,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2082,(R Z6334 u46 46),Z2082,Z2082⟩,⟨(R u121 Z2939 121),Z7298,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R Z4254 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4509,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R Z5504 u91 91) u126 126),(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93)⟩,⟨Z2287,Z6767,Z2287,Z2287⟩,⟨Z3352,(R (R Z7556 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z428 65),(R Z4775 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u106 Z1746 106),(R Z5809 u126 126),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2661,(R Z6942 u46 46),Z2661,Z2661⟩,Z3671⟩,⟨⟨(R u15 Z711 15),(R Z4890 u78 78),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1973,Z6106,Z1973,Z1973⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z7172 u64 64) u128 128),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,Z3879⟩,⟨⟨Z1023,(R (R Z5333 u90 90) u93 93),Z1023,Z1023⟩,⟨(R u106 Z2173 106),(R (R Z6398 u64 64) u128 128),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7342 u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩,(R Z4302 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4354 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1125 86),(R Z5409 u90 90),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R Z2210 u47 47),(R (R Z6532 u64 64) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3073 u64 64),(R (R (R Z7396 u47 47) u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z228,(R Z4637 u109 109),Z228,Z228⟩,⟨(R Z1415 u32 32),(R (R Z5559 u93 93) u109 109),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6828 u64 64) u128 128),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3458,(R (R Z7677 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨Z546,(R (R Z4804 u78 78) u91 91),Z546,Z546⟩,⟨(R u4 Z1828 4),(R Z5852 u126 126),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2709,(R Z7034 u47 47),Z2709,Z2709⟩,Z3739⟩,⟨⟨(R u1 Z823 1),(R Z5215 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u103 Z2026 103),Z6214,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R Z2881 u64 64),Z7202,(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4024 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4393 u93 93),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1176,(R Z5448 u91 91),Z1176,Z1176⟩,⟨Z2237,(R Z6674 u46 46),Z2237,Z2237⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7439,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4682,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u15 Z1567 15),(R Z5580 u93 93),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R Z2506 u128 128),Z6888,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3564,(R (R Z7796 u64 64) u128 128),Z3564,Z3564⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4824 u78 78) u93 93) u126 126),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u68 Z1864 68),Z5974,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2735 53),Z7073,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3789⟩,⟨⟨Z935,Z5249,Z935,Z935⟩,⟨(R u103 Z2058 103),(R Z6284 u47 47),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u57 Z2926 57),(R (R Z7264 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z4220⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4482 u109 109),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u96 Z1217 96),(R Z5488 u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 Z2272 106),Z6725,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3257,(R Z7475 u46 46),Z3257,Z3257⟩⟩,⟨⟨(R u68 Z377 68),(R Z4714 u126 126),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R (R Z5685 u109 109) u126 126),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2609,Z6923,Z2609,Z2609⟩,⟨Z3596,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3596,Z3596⟩⟩,⟨⟨(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),(R (R Z4876 u78 78) u109 109),(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109)⟩,⟨Z1954,Z6042,Z1954,Z1954⟩,⟨Z2753,(R (R Z7127 u64 64) u128 128),Z2753,Z2753⟩,Z3859⟩,⟨⟨(R u4 Z989 4),(R Z5308 u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u57 Z2099 57),Z6342,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2943 121),Z7302,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4594,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1310 u30 30),(R (R Z5508 u91 91) u126 126),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6779,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3359,Z7576,Z3359,Z3359⟩⟩,⟨⟨Z461,(R Z4779 u78 78),Z461,Z461⟩,⟨Z1761,(R Z5814 u126 126),Z1761,Z1761⟩,⟨Z2667,(R (R Z6958 u64 64) u128 128),Z2667,Z2667⟩,Z3691⟩,⟨⟨(R u15 Z719 15),(R Z4895 u78 78),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u103 Z2004 103),Z6142,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2817 53),Z7180,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3883⟩,⟨⟨(R u53 Z1043 53),(R (R Z5337 u90 90) u93 93),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u106 Z2177 106),Z6426,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3002 57),Z7362,(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R Z4310 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4358 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1137,(R (R Z5415 u90 90) u126 126),Z1137,Z1137⟩,⟨Z2219,Z6630,Z2219,Z2219⟩,⟨Z3088,Z7402,Z3088,Z3088⟩⟩,⟨⟨(R Z254 u22 22),(R Z4645 u109 109),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R u96 Z1438 96),(R (R Z5563 u93 93) u109 109),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2485,(R Z6853 u47 47),Z2485,Z2485⟩,⟨Z3469,(R (R Z7687 u64 64) u128 128),Z3469,Z3469⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4809 u78 78) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u4 Z1836 4),Z5863,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2715,Z7038,Z2715,Z2715⟩,Z3759⟩,⟨⟨(R u65 Z851 65),(R Z5219 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2030,(R (R Z6230 u64 64) u128 128),Z2030,Z2030⟩,⟨Z2904,Z7220,Z2904,Z2904⟩,(R Z4039 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4402 u93 93),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1180,(R (R Z5473 u91 91) u109 109),Z1180,Z1180⟩,⟨Z2241,(R (R Z6688 u64 64) u128 128),Z2241,Z2241⟩,⟨(R (R Z3180 u30 30) u64 64),Z7456,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z346 4),Z4689,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1571,(R Z5585 u93 93),Z1571,Z1571⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6901,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3575,Z7810,Z3575,Z3575⟩⟩,⟨⟨(R u68 Z592 68),(R Z4842 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6010,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2739 117),(R Z7078 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3808⟩,⟨⟨(R Z967 u91 91),(R Z5277 u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u103 Z2064 103),Z6294,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u121 Z2931 121),(R (R Z7282 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4234⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4494,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u86 Z1224 86),(R Z5495 u91 91),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2276,Z6736,Z2276,Z2276⟩,⟨(R Z3261 u128 128),(R Z7480 u47 47),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4721 u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1663 1),(R Z5705 u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,(R Z6929 u47 47),Z2623,Z2623⟩,⟨Z3635,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3635,Z3635⟩⟩,⟨⟨Z663,(R (R Z4882 u78 78) u109 109),Z663,Z663⟩,⟨Z1963,Z6082,Z1963,Z1963⟩,⟨(R u53 Z2758 53),(R Z7142 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3866⟩,⟨⟨(R u68 Z1004 68),(R Z5312 u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6354,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2947 57),(R (R Z7306 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4285 u90 90)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4605,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1346,(R Z5526 u93 93),Z1346,Z1346⟩,⟨(R (R (R Z2398 u78 78) u109 109) u126 126),Z6784,(R (R (R Z2398 u78 78) u109 109) u126 126),(R (R (R Z2398 u78 78) u109 109) u126 126)⟩,⟨Z3376,(R (R Z7587 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R u106 Z470 106),(R Z4783 u78 78),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1787 u39 39),(R (R Z5830 u109 109) u126 126),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2673,Z6980,Z2673,Z2673⟩,Z3721⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R (R Z4899 u78 78) u126 126),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u103 Z2009 103),(R Z6156 u46 46),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2834 117),(R Z7185 u47 47),(R u117 Z2834 117),(R u117 Z2834 117)⟩,(R Z3914 u91 91)⟩,⟨⟨(R u86 Z1103 86),(R Z5386 u90 90),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u106 Z2181 106),(R (R Z6448 u64 64) u128 128),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z3012 57),(R Z7366 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R Z4322 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4342 u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u94 (R u86 Z1113 86) 94),(R (R (R Z5395 u90 90) u109 109) u126 126),(R u94 (R u86 Z1113 86) 94),(R u94 (R u86 Z1113 86) 94)⟩,⟨(R u106 Z2186 106),(R (R Z6492 u64 64) u128 128),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z3027 121),(R Z7384 u46 46),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z206 65),Z4618,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1363,(R Z5552 u93 93),Z1363,Z1363⟩,⟨(R (R Z2450 u79 79) u109 109),(R Z6789 u46 46),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3417,(R (R (R Z7631 u47 47) u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z506 15),(R (R Z4792 u78 78) u90 90),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u103 Z1802 103),(R (R Z5835 u109 109) u126 126),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2693,(R Z7006 u47 47),Z2693,Z2693⟩,Z3727⟩,⟨⟨(R u15 Z762 15),(R (R Z5194 u90 90) u93 93),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u103 Z2014 103),Z6170,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2845 117),Z7193,(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4366 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1158,(R (R Z5424 u91 91) u93 93),Z1158,Z1158⟩,⟨Z2225,(R (R Z6652 u64 64) u128 128),Z2225,Z2225⟩,⟨(R Z3100 u128 128),(R (R Z7422 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u15 Z289 15),Z4658,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R Z1471 u30 30),(R (R Z5570 u93 93) u126 126),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2495,(R Z6879 u46 46),Z2495,Z2495⟩,⟨Z3495,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4817 u78 78) u93 93),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u68 Z1853 68),Z5870,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2722 53),Z7053,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3778⟩,⟨⟨(R Z887 u22 22),(R (R Z5227 u93 93) u109 109),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2047,Z6260,Z2047,Z2047⟩,⟨(R Z2910 u128 128),(R (R Z7237 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩,(R Z4046 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4414 u93 93) u126 126),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1207 u32 32),(R (R Z5479 u91 91) u126 126),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2264 u42 42),(R (R (R Z6706 u47 47) u64 64) u128 128),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7463,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z361 68),Z4697,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 (R u94 Z1633 94) 96),Z5676,(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2581,(R Z6913 u46 46),Z2581,Z2581⟩,⟨Z3585,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3585,Z3585⟩⟩,⟨⟨(R u15 Z612 15),(R (R Z4868 u78 78) u109 109),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1924,Z6022,Z1924,Z1924⟩,⟨(R u117 Z2744 117),Z7096,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3830⟩,⟨⟨(R u4 Z976 4),(R (R Z5290 u109 109) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2072,Z6322,Z2072,Z2072⟩,⟨(R u121 Z2936 121),(R (R Z7292 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4246 u126 126)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4505 u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 Z1242 57),(R Z5500 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2282 106),Z6755,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3337,(R (R Z7488 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4768 u78 78) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1734 u42 42),(R Z5800 u126 126),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2649,Z6938,Z2649,Z2649⟩,Z3645⟩,⟨⟨(R u15 Z707 15),(R (R Z4887 u78 78) u126 126),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1970,(R (R Z6099 u64 64) u128 128),Z1970,Z1970⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z7166 u64 64) u128 128),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,Z3876⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z5325 u90 90) u91 91) u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u106 Z2164 106),Z6382,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2955 57),Z7334,(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4294 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4349 u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u94 (R u86 Z1120 86) 94),(R Z5404 u90 90),(R u94 (R u86 Z1120 86) 94),(R u94 (R u86 Z1120 86) 94)⟩,⟨Z2198,Z6514,Z2198,Z2198⟩,⟨(R u121 Z3039 121),(R (R Z7391 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4630 u109 109),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1398,(R Z5556 u93 93),Z1398,Z1398⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6814 u46 46),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3451,(R (R Z7659 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4797 u78 78) u90 90) u126 126),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u4 Z1822 4),(R Z5848 u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2703,(R (R Z7026 u64 64) u128 128),Z2703,Z2703⟩,Z3735⟩,⟨⟨(R u96 Z804 96),(R Z5210 u91 91),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u103 Z2023 103),Z6182,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2859,(R Z7198 u46 46),Z2859,Z2859⟩,(R Z4014 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4386 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1167,(R (R (R Z5429 u91 91) u93 93) u126 126),Z1167,Z1167⟩,⟨Z2234,Z6666,Z2234,Z2234⟩,⟨(R Z3104 u128 128),Z7432,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z328 u79 79),Z4674,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1564,(R Z5576 u93 93),Z1564,Z1564⟩,⟨(R Z2503 u128 128),Z6884,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3547,(R (R Z7790 u64 64) u128 128),Z3547,Z3547⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4821 u78 78) u93 93),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u68 Z1860 68),Z5962,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2729 53),(R (R Z7067 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3784⟩,⟨⟨Z917,(R Z5232 u93 93),Z917,Z917⟩,⟨(R Z2053 u39 39),Z6274,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u57 Z2918 57),Z7260,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4198 u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4477,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1212 86),(R (R Z5484 u91 91) u109 109),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u106 Z2269 106),Z6715,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3237 u47 47),(R Z7470 u46 46),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4702 u126 126),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1638 96),(R Z5681 u109 109),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2602,Z6919,Z2602,Z2602⟩,⟨Z3593,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3593,Z3593⟩⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R Z4873 u78 78),(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨(R Z1948 u46 46),Z6036,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2749 117),(R (R Z7117 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3840⟩,⟨⟨(R u4 Z984 4),Z5304,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2083,(R Z6336 u46 46),Z2083,Z2083⟩,⟨(R u121 Z2940 121),Z7299,(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R Z4257 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4510,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1291,(R Z5505 u91 91),Z1291,Z1291⟩,⟨Z2293,Z6770,Z2293,Z2293⟩,⟨Z3353,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z436,(R (R Z4776 u78 78) u109 109),Z436,Z436⟩,⟨(R u106 Z1749 106),Z5811,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2663,(R Z6943 u47 47),Z2663,Z2663⟩,Z3675⟩,⟨⟨(R u15 Z713 15),(R Z4891 u78 78),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1974,Z6110,Z1974,Z1974⟩,⟨(R u53 Z2807 53),Z7173,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3880⟩,⟨⟨(R u53 Z1036 53),(R (R Z5334 u90 90) u93 93),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u106 Z2174 106),Z6406,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2999,Z7344,Z2999,Z2999⟩,(R Z4303 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4355 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1129,(R (R Z5410 u90 90) u126 126),Z1129,Z1129⟩,⟨(R Z2212 u47 47),(R Z6592 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3074 u64 64),(R (R Z7397 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z249 u22 22),(R Z4638 u109 109),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1418,(R (R Z5560 u93 93) u109 109),Z1418,Z1418⟩,⟨Z2481,Z6830,Z2481,Z2481⟩,⟨Z3460,(R (R Z7681 u64 64) u128 128),Z3460,Z3460⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u4 Z1831 4),(R Z5855 u126 126),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2710,(R (R (R Z7035 u47 47) u64 64) u128 128),Z2710,Z2710⟩,Z3741⟩,⟨⟨(R u65 Z840 65),(R Z5216 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z2027 103),(R Z6218 u46 46),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2883 u64 64),(R (R Z7214 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4026 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4394 u93 93),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1177,(R Z5450 u91 91),Z1177,Z1177⟩,⟨Z2238,(R Z6678 u47 47),Z2238,Z2238⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7440 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4683,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1568,(R Z5581 u93 93),Z1568,Z1568⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6889,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3566,Z7803,Z3566,Z3566⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4825 u78 78) u93 93),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1871,Z5986,Z1871,Z1871⟩,⟨(R u53 Z2736 53),Z7074,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3792⟩,⟨⟨Z940,(R Z5250 u109 109),Z940,Z940⟩,⟨(R u103 Z2059 103),Z6286,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u57 Z2928 57),(R (R Z7271 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4222 u109 109)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4489,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R Z5490 u91 91),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2273,(R (R Z6730 u64 64) u128 128),Z2273,Z2273⟩,⟨(R Z3258 u128 128),(R Z7476 u47 47),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4715 u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5686 u109 109),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2610,Z6924,Z2610,Z2610⟩,⟨Z3613,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨Z653,(R (R Z4879 u78 78) u109 109),Z653,Z653⟩,⟨Z1955,Z6044,Z1955,Z1955⟩,⟨(R u53 Z2754 53),Z7139,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3860⟩,⟨⟨(R u4 Z990 4),Z5309,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u57 Z2100 57),(R (R Z6346 u64 64) u128 128),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2944 121),(R Z7303 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4278 u90 90)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4597,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1311 u30 30),(R Z5523 u93 93),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2320 u46 46),Z6780,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3372,(R (R Z7577 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨(R Z462 u42 42),(R Z4780 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1765,(R Z5819 u109 109),Z1765,Z1765⟩,⟨Z2668,Z6960,Z2668,Z2668⟩,Z3716⟩,⟨⟨(R u15 Z722 15),(R (R Z4896 u78 78) u126 126),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u103 Z2005 103),Z6146,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2819 53),Z7182,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3884⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R (R (R Z5338 u90 90) u93 93) u126 126),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u106 Z2178 106),Z6430,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z3003 57),Z7363,(R u57 Z3003 57),(R u57 Z3003 57)⟩,(R (R Z4313 u91 91) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4359 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1151,(R Z5416 u90 90),Z1151,Z1151⟩,⟨Z2220,Z6634,Z2220,Z2220⟩,⟨Z3093,(R Z7407 u46 46),Z3093,Z3093⟩⟩,⟨⟨(R u86 Z264 86),(R Z4646 u109 109),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u96 Z1439 96),(R (R (R Z5564 u93 93) u109 109) u126 126),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2487,(R (R Z6855 u64 64) u128 128),Z2487,Z2487⟩,⟨Z3470,(R (R Z7704 u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4810 u78 78) u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u4 Z1837 4),(R Z5864 u126 126),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2716,Z7042,Z2716,Z2716⟩,Z3760⟩,⟨⟨Z859,(R (R Z5220 u91 91) u126 126),Z859,Z859⟩,⟨Z2042,(R (R Z6232 u64 64) u128 128),Z2042,Z2042⟩,⟨(R Z2906 u128 128),Z7225,(R Z2906 u128 128),(R Z2906 u128 128)⟩,(R (R Z4041 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4405 u93 93),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1182,(R Z5475 u91 91),Z1182,Z1182⟩,⟨Z2242,(R (R Z6690 u46 46) u47 47),Z2242,Z2242⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7457 u46 46),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z347 4),Z4690,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u15 Z1572 15),(R (R Z5586 u93 93) u126 126),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6902,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3577,(R (R (R Z7816 u47 47) u64 64) u128 128),Z3577,Z3577⟩⟩,⟨⟨Z599,(R Z4845 u78 78),Z599,Z599⟩,⟨(R u117 Z1903 117),(R Z6014 u46 46),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2740 117),(R Z7079 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3823⟩,⟨⟨(R Z968 u91 91),Z5281,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u103 Z2065 103),Z6298,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u121 Z2932 121),(R (R Z7286 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4238⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4497,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u96 Z1226 96),(R Z5496 u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2278,Z6739,Z2278,Z2278⟩,⟨Z3317,(R (R Z7482 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z392 1),(R Z4722 u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1689 65),(R Z5707 u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,Z6930,Z2634,Z2634⟩,⟨Z3639,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3639,Z3639⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4883 u78 78),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1964,(R Z6086 u46 46),Z1964,Z1964⟩,⟨(R u53 Z2759 53),(R (R Z7144 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3868⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z5313 u90 90) u91 91) u93 93),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6358,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2948 57),Z7311,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4606,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1347,(R Z5528 u93 93),Z1347,Z1347⟩,⟨(R u103 Z2432 103),Z6785,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3380,(R (R Z7604 u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z4784 u78 78) u90 90) u91 91),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1788 u39 39),(R Z5831 u109 109),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2674,(R (R Z6981 u64 64) u128 128),Z2674,Z2674⟩,Z3722⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z4900 u78 78),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u103 Z2010 103),(R Z6158 u47 47),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7186,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,Z3958⟩,⟨⟨(R u86 Z1105 86),(R Z5387 u90 90),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u106 Z2182 106),Z6450,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z3013 57),(R Z7367 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R Z4324 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23314 ok23314)
