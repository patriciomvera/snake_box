import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s32286 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3391803) (lf 548869) (lf 548869)) (node (lf 88859811120685952419553286) (lf 116559910174766) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8412670172896167501956) (lf 1044959920468590648) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16175145191) (lf 7969786155846221561878) (lf 16175145191) (lf 16175145191))) (node (node (lf 1138699) (lf 3285391) (lf 1138699) (lf 1138699)) (node (lf 97318524510375) (lf 138550948364346) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040648847) (lf 1153003977374351372) (lf 16040648847) (lf 16040648847)) (node (lf 17114718383) (lf 140752387293210) (lf 17114718383) (lf 17114718383))) (node (node (lf 47832447049751) (lf 1835015) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916265447603) (lf 1035951074228093018) (lf 103916265447603) (lf 103916265447603)) (node (lf 122609976533143) (lf 738668409583337486) (lf 122609976533143) (lf 122609976533143)) (node (lf 17249001657) (lf 140748494864420) (lf 17249001657) (lf 17249001657))) (node (node (lf 52231030431771) (lf 98966650126366) (lf 52231030431771) (lf 52231030431771)) (node (lf 1126004373065261226) (lf 140754333909014) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14967070879) (lf 96762392346644) (lf 14967070879) (lf 14967070879)) (node (lf 3260681) (lf 855787288662622268) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597575) (lf 3260743) (lf 1597575) (lf 1597575)) (node (lf 3825541159) (lf 1144037462332391470) (lf 3825541159) (lf 3825541159)) (node (lf 4899528773) (lf 140750105829436) (lf 4899528773) (lf 4899528773)) (node (lf 614443) (lf 972859988790345750) (lf 614443) (lf 614443))) (node (node (lf 13758472331) (lf 3375485) (lf 13758472331) (lf 13758472331)) (node (lf 8781442908838841073806) (lf 15034122324) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107603027) (lf 1153018271025725452) (lf 6107603027) (lf 6107603027)) (node (lf 1153054011731837104) (lf 8560081971703559094304) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1677910037) (lf 963882479369502796) (lf 1677910037) (lf 1677910037)) (node (lf 105015777091763) (lf 1130491476929937422) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709622509769) (lf 1153024868229808142) (lf 123709622509769) (lf 123709622509769)) (node (lf 1007707) (lf 1044926379995037734) (lf 1007707) (lf 1007707))) (node (node (lf 999887088878010510) (lf 139648580960286) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 34638576148527) (lf 1130511269347491872) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859683) (lf 140750239547412) (lf 1859683) (lf 1859683)) (node (lf 3277077) (lf 972881979022901310) (lf 3277077) (lf 3277077)))) (node (node (node (lf 188423) (lf 3342681) (lf 188423) (lf 188423)) (node (lf 15637815465) (lf 125356405981236) (lf 15637815465) (lf 15637815465)) (node (lf 1663051) (lf 1022435875957178438) (lf 1663051) (lf 1663051)) (node (lf 9224444023323630321834) (lf 140748226035738) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 6420178585566483398790) (lf 123155906600990) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131953275027624) (lf 138553095848026) (lf 131953275027624) (lf 131953275027624)) (node (lf 5973385285) (lf 675618010907705358) (lf 5973385285) (lf 5973385285)) (node (lf 2056419) (lf 891800692518862880) (lf 2056419) (lf 2056419))) (node (node (lf 972878685320454294) (lf 981902375571374166) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 9076653869361651925142) (lf 124805575901204) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825607806998102042) (lf 828744798566531092) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544902398014) (lf 8191237171017337569328) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1008894837821472912) (lf 1144009971319816236) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 140200551833775) (lf 1022424878559035428) (lf 140200551833775) (lf 140200551833775)) (node (lf 130307766132901) (lf 720658405899059222) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277089) (lf 1044943972181082182) (lf 3277089) (lf 3277089)))) (node (node (node (lf 79791760605869320014184452) (lf 3424613) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538393350157) (lf 119858981978166) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436448837) (lf 140754334449752) (lf 5436448837) (lf 5436448837)) (node (lf 16980484301) (lf 140749836845082) (lf 16980484301) (lf 16980484301))) (node (node (lf 11879456909) (lf 12214902838) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 8412670172889455689804) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151174) (lf 1153003977508569102) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800631) (lf 8560081973902582349860) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302559) (lf 125359359058020) (lf 1302559) (lf 1302559)) (node (lf 12416622761) (lf 17181925396) (lf 12416622761) (lf 12416622761)) (node (lf 69825364451359) (lf 1044923081459761172) (lf 69825364451359) (lf 69825364451359)) (node (lf 17249067233) (lf 1153024871048380472) (lf 17249067233) (lf 17249067233))) (node (node (lf 88255274414891845003001860) (lf 123159530078252) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 1044959919260631078) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394310) (lf 8191075027137100775446) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522861)))) (node (node (node (node (lf 155659) (lf 3522875) (lf 155659) (lf 155659)) (node (lf 100617059360931) (lf 125356003328046) (lf 100617059360931) (lf 100617059360931)) (node (lf 98531217821732469624815622) (lf 882808887701962812) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241481) (lf 8560117995003019984918) (lf 15638241481) (lf 15638241481))) (node (node (lf 9597722763) (lf 3457393) (lf 9597722763) (lf 9597722763)) (node (lf 97318524477583) (lf 9372026955618059157562) (lf 97318524477583) (lf 97318524477583)) (node (lf 130855441318030) (lf 738667310071709708) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129722695761) (lf 8560027928508030550048) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 84023517546408279848181766) (lf 15436144742) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 103366442524850) (lf 1144040764222718054) (lf 103366442524850) (lf 103366442524850)) (node (lf 8191327264458147414166) (lf 6789194530728616263694) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248887001) (lf 792724799251415078) (lf 17248887001) (lf 17248887001))) (node (node (lf 52231030431759) (lf 102265185058846) (lf 52231030431759) (lf 52231030431759)) (node (lf 33539064504365) (lf 124807723647002) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202699579551) (lf 140749299908628) (lf 140202699579551) (lf 140202699579551)) (node (lf 3195149) (lf 1153025970828460092) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3211601) (lf 1335443) (lf 1335443)) (node (lf 7046766629) (lf 9298239972726016966702) (lf 7046766629) (lf 7046766629)) (node (lf 5436416069) (lf 1022435875420307518) (lf 5436416069) (lf 5436416069)) (node (lf 2056429) (lf 8560262110191096102934) (lf 2056429) (lf 2056429))) (node (node (lf 81604190059559036492267526) (lf 3473789) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1450033) (lf 138552693194836) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 7010609501709550452748) (lf 14295916739) (lf 14295916739)) (node (lf 958547) (lf 8560118000500578123808) (lf 958547) (lf 958547))) (node (node (lf 2214797333) (lf 123158993608780) (lf 2214797333) (lf 2214797333)) (node (lf 135802505339063) (lf 846754801915494414) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709622493385) (lf 891790796914212878) (lf 123709622493385) (lf 123709622493385)) (node (lf 2056411) (lf 7010591507102250238000) (lf 2056411) (lf 2056411))) (node (node (lf 1318945) (lf 1008926173902356510) (lf 1318945) (lf 1318945)) (node (lf 69823216705583) (lf 1022435873407041568) (lf 69823216705583) (lf 69823216705583)) (node (lf 811043) (lf 108857020432404) (lf 811043) (lf 811043)) (node (lf 3211543) (lf 891820483728162884) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1237127) (lf 3539291) (lf 1237127) (lf 1237127)) (node (lf 3154485291) (lf 139650057355316) (lf 3154485291) (lf 3154485291)) (node (lf 1679563) (lf 140754334302278) (lf 1679563) (lf 1679563)) (node (lf 7584194637) (lf 792724797103849498) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288473615) (lf 1144001175831429150) (lf 3288473615) (lf 3288473615)) (node (lf 1466419) (lf 16107962480) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 78070694445070) (lf 64327135043605) (lf 64327135043605)) (node (lf 1859763) (lf 999887084515360800) (lf 1859763) (lf 1859763))) (node (node (lf 10404224882845061103626) (lf 1144031962157006934) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1515577) (lf 103360737280020) (lf 1515577) (lf 1515577)) (node (lf 137453853434058) (lf 140747554865172) (lf 137453853434058) (lf 137453853434058)) (node (lf 141304358953151) (lf 8191246178216592326704) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 11208532131) (lf 1135007169977434156) (lf 11208532131) (lf 11208532131)) (node (lf 1144019321196298414) (lf 1044959919126413348) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1062977070778040484) (lf 882787994900316182) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3227941) (lf 1153043563685855302) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1646727) (lf 3408231) (lf 1646727) (lf 1646727)) (node (lf 90673421184014633310388236) (lf 139650191573046) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 112713566560397) (lf 6493893502061884063756) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584210991) (lf 999903577189629978) (lf 7584210991) (lf 7584210991))) (node (node (lf 1543675923) (lf 1135009369605242938) (lf 1543675923) (lf 1543675923)) (node (lf 6863008549520194945170) (lf 1035951073288568908) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441748167) (lf 882783596853805070) (lf 119311441748167) (lf 119311441748167)) (node (lf 2089207) (lf 8560118002699601379364) (lf 2089207) (lf 2089207))) (node (node (lf 52229017165851) (lf 1080990363332509798) (lf 52229017165851) (lf 52229017165851)) (node (lf 34638710399003) (lf 1022407285433204758) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101321435) (lf 90165322481684) (lf 15101321435) (lf 15101321435)) (node (lf 17248952545) (lf 882806687403638840) (lf 17248952545) (lf 17248952545))) (node (node (lf 125906229436579) (lf 1080989262411497516) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681115943860034904068) (lf 1022424879364341808) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1908841) (lf 6493992586751244533782) (lf 1908841) (lf 1908841)) (lf 3375413)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 139649654702126) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15503794375) (lf 1022425979681292348) (lf 15503794375) (lf 15503794375)) (node (lf 8855486620552901755048) (lf 8560136009401529499670) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13624270987) (lf 3391859) (lf 13624270987) (lf 13624270987)) (node (lf 105015105904807) (lf 15034056780) (lf 105015105904807) (lf 105015105904807)) (node (lf 62127843418185) (lf 6789194529629104635916) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510795824) (lf 8560036935707285307424) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 118209782145171) (lf 16912523388) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 1022424876948422668) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 792711605111881742) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140753999036632) (lf 828753596270444582) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 105014166282383) (lf 112160789856286) (lf 105014166282383) (lf 105014166282383)) (node (lf 1423171021246464044) (lf 1022407286104293408) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 123710025179297) (lf 882808885621522452) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162383) (lf 972880879511273532) (lf 3162383) (lf 3162383)))) (node (node (node (lf 106501) (lf 3342673) (lf 106501) (lf 106501)) (node (lf 11342766245) (lf 7527091336166825705524) (lf 11342766245) (lf 11342766245)) (node (lf 7047094345) (lf 138001863278660) (lf 7047094345) (lf 7047094345)) (node (lf 2056431) (lf 1153049058022850582) (lf 2056431) (lf 2056431))) (node (node (lf 9961448981879698046982) (lf 3408255) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 62125695672361) (lf 126458199326806) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134419) (lf 1153030365653811212) (lf 14430134419) (lf 14430134419)) (node (lf 974899) (lf 8191201133424225517600) (lf 974899) (lf 974899))) (node (node (lf 5972959257) (lf 1144026464464650316) (lf 5972959257) (lf 5972959257)) (node (lf 105015642841255) (lf 137998239399950) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368537) (lf 140747018469390) (lf 14564368537) (lf 14564368537)) (node (lf 141304224653501) (lf 8560118009296671146032) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 158331889238032) (lf 9372026940224896368670) (lf 158331889238032) (lf 158331889238032)) (node (lf 69823216607263) (lf 140752723378208) (lf 69823216607263) (lf 69823216607263)) (node (lf 1859747) (lf 122052099571732) (lf 1859747) (lf 1859747)) (node (lf 3326231) (lf 1044942872669454404) (lf 3326231) (lf 3326231)))) (node (node (node (lf 139269) (lf 3342685) (lf 139269) (lf 139269)) (node (lf 12550791339) (lf 1008926175378751540) (lf 12550791339) (lf 12550791339)) (node (lf 1663171) (lf 127558583386192) (lf 1663171) (lf 1663171)) (node (lf 7315693613) (lf 855780690384781338) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957261) (lf 11678031918) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 138553766936676) (lf 3959873587) (lf 3959873587)) (node (lf 118761551708356) (lf 5903633721598635327502) (lf 118761551708356) (lf 118761551708356)) (node (lf 8389566549) (lf 1153043561135718432) (lf 8389566549) (lf 8389566549))) (node (node (lf 10404369013426299748362) (lf 1026940570868416602) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 11511025036863824265240) (lf 124807723646996) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8389353557) (lf 101158828064788) (lf 8389353557) (lf 8389353557)) (node (lf 9445881521099734106302) (lf 999895880608383024) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12013854883) (lf 14362001452) (lf 12013854883) (lf 12013854883)) (node (lf 1597507) (lf 1022420480646676518) (lf 1597507) (lf 1597507)) (node (lf 57731273252903) (lf 6493974572352735019030) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211559) (lf 140752387293264) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1646725) (lf 3211625) (lf 1646725) (lf 1646725)) (node (lf 1433647) (lf 112162668904506) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 792710503452540940) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194343) (lf 108857020432410) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161207443) (lf 14227767303) (lf 14161207443) (lf 14161207443)) (node (lf 33538930286613) (lf 1035951073825439828) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110881943) (lf 6493974567954688507918) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114783975) (lf 1153024869706203172) (lf 17114783975) (lf 17114783975))) (node (node (lf 34636831121423) (lf 123155905871902) (lf 34636831121423) (lf 34636831121423)) (node (lf 94905178115550791936065562) (lf 855766399216762902) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 140202833862871) (lf 91264834125844) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260675) (lf 972878680488017976) (lf 3260675) (lf 3260675))) (node (node (lf 8412526037914533249156) (lf 9371756733043346669614) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 117111747322053) (lf 140752723509296) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129454243881) (lf 1153011674626949142) (lf 62129454243881) (lf 62129454243881)) (lf 3424567)))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 8855419035764380090414) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023044291) (lf 999902478013808700) (lf 127008023044291) (lf 127008023044291)) (node (lf 909387) (lf 1153025968278323222) (lf 909387) (lf 909387))) (node (node (lf 9887652990688889487364) (lf 3252619) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131403384938639) (lf 138552156323916) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513271052884049936) (lf 792710505600253964) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 141303419314353) (lf 7305703374689027883040) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 7896026202252887867526) (lf 17046741118) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638307581975) (lf 124804099375118) (lf 34638307581975) (lf 34638307581975)) (node (lf 1549287205854838808) (lf 1153018271159943182) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 140753059381432) (lf 1153024869840420902) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 122606218043535) (lf 15033679902) (lf 122606218043535) (lf 122606218043535)) (node (lf 16980091067) (lf 1022418281220735008) (lf 16980091067) (lf 16980091067)) (node (lf 123709958062240) (lf 882809985133166612) (lf 123709958062240) (lf 123709958062240)) (node (lf 3326223) (lf 1153040264479834172) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1155205) (lf 3211609) (lf 1155205) (lf 1155205)) (node (lf 11879653541) (lf 116560312827956) (lf 11879653541) (lf 11879653541)) (node (lf 15638012103) (lf 1044959921273897028) (lf 15638012103) (lf 15638012103)) (node (lf 1859755) (lf 882793492458504218) (lf 1859755) (lf 1859755))) (node (node (lf 96217938911371) (lf 783713199668314119) (lf 96217938911371) (lf 96217938911371)) (node (lf 11216124826914795094032) (lf 15034171482) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1744981) (lf 140746884251660) (lf 1744981) (lf 1744981)) (node (lf 2056439) (lf 8560145022098342395936) (lf 2056439) (lf 2056439))) (node (node (lf 14563877015) (lf 123159530496084) (lf 14563877015) (lf 14563877015)) (node (lf 135802505322647) (lf 140752723230734) (lf 135802505322647) (lf 135802505322647)) (node (lf 1794139) (lf 82465117093908) (lf 1794139) (lf 1794139)) (node (lf 139105000063164) (lf 8191201142220318539824) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 10805829777) (lf 981880382318559276) (lf 10805829777) (lf 10805829777)) (node (lf 105015911243935) (lf 1022418281489170468) (lf 105015911243935) (lf 105015911243935)) (node (lf 107598678076773038304280612) (lf 140751984590868) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277083) (lf 1153043563551637572) (lf 3277083) (lf 3277083)))) (node (node (node (lf 598033) (lf 3318163) (lf 598033) (lf 598033)) (node (lf 837765199679471754) (lf 1008908583326662710) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14698504331) (lf 1022439175700070488) (lf 14698504331) (lf 14698504331)) (node (lf 16980517101) (lf 1044931877552914458) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731956877) (lf 12080701492) (lf 9731956877) (lf 9731956877)) (node (lf 12550840499) (lf 138554572243056) (lf 12550840499) (lf 12550840499)) (node (lf 52232775721031) (lf 7231799294908138962958) (lf 52232775721031) (lf 52232775721031)) (node (lf 7852433461) (lf 1153012775078117412) (lf 7852433461) (lf 7852433461))) (node (node (lf 1540256) (lf 1135026961791287386) (lf 1540256) (lf 1540256)) (node (lf 101717107974297) (lf 124809065988116) (lf 101717107974297) (lf 101717107974297)) (node (lf 191323345469516) (lf 792721498568917012) (lf 191323345469516) (lf 191323345469516)) (node (lf 17249067261) (lf 1153040263674527792) (lf 17249067261) (lf 17249067261))) (node (node (lf 29140078370853) (lf 15435874348) (lf 29140078370853) (lf 29140078370853)) (node (lf 14161584323) (lf 124805710479398) (lf 14161584323) (lf 14161584323)) (node (lf 135805324288199) (lf 7231844335302459260950) (lf 135805324288199) (lf 135805324288199)) (lf 3326247))) (node (node (node (lf 1384601) (lf 3342697) (lf 1384601) (lf 1384601)) (node (lf 34637770711055) (lf 15033909306) (lf 34637770711055) (lf 34637770711055)) (node (lf 14966939847) (lf 140746883760140) (lf 14966939847) (lf 14966939847)) (node (lf 17114718439) (lf 127550328799258) (lf 17114718439) (lf 17114718439))) (node (node (lf 83418980840614172431630340) (lf 14630469639) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538661720085) (lf 1135030265761988694) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976631495) (lf 8191075022739054264334) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577781943) (lf 1153030367264423972) (lf 16577781943) (lf 16577781943))) (node (node (lf 34636696870935) (lf 8412499010814847860766) (lf 34636696870935) (lf 34636696870935)) (node (lf 103916399648939) (lf 1022435872735952918) (lf 103916399648939) (lf 103916399648939)) (node (lf 140202833862815) (lf 140748628738068) (lf 140202833862815) (lf 140202833862815)) (node (lf 3383707) (lf 8560289150480558047288) (lf 3383707) (lf 3383707))) (node (node (lf 56628540203047) (lf 1008908582789791790) (lf 56628540203047) (lf 56628540203047)) (node (lf 7822338331541218279556) (lf 1022424879901212728) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282160193960348811304) (lf 6936768487716607623190) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3227961))))) (node (node (node (node (node (lf 90119) (lf 3440955) (lf 90119) (lf 90119)) (node (lf 127004935774371) (lf 117659421818926) (lf 127004935774371) (lf 127004935774371)) (node (lf 1630279) (lf 1130531062167699512) (lf 1630279) (lf 1630279)) (node (lf 15638257865) (lf 8191147084731138834454) (lf 15638257865) (lf 15638257865))) (node (node (lf 1006739467) (lf 3375473) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155307) (lf 139650460008506) (lf 105015240155307) (lf 105015240155307)) (node (lf 16040845455) (lf 792710503452590092) (lf 16040845455) (lf 16040845455)) (node (lf 1958063) (lf 140753058463770) (lf 1958063) (lf 1958063))) (node (node (lf 84022336846697872777953286) (lf 1835143) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103915996995749) (lf 1135030266030424154) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804653068439) (lf 1153011674090078222) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577798361) (lf 1153040262869221412) (lf 16577798361) (lf 16577798361))) (node (node (lf 34636696838159) (lf 1008905283181117470) (lf 34636696838159) (lf 34636696838159)) (node (lf 1126003273486450858) (lf 124805575901210) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 140202699612319) (lf 972874282441244692) (lf 140202699612319) (lf 140202699612319)) (node (lf 3293449) (lf 7969849227131725791292) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3293511) (lf 1204363) (lf 1204363)) (node (lf 7046766631) (lf 8855464071760653877294) (lf 7046766631) (lf 7046766631)) (node (lf 5436416071) (lf 140754334220348) (lf 5436416071) (lf 5436416071)) (node (lf 109412288176133264657432618) (lf 999881586957221910) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13758505101) (lf 3391869) (lf 13758505101) (lf 13758505101)) (node (lf 8781505959783715651726) (lf 125358553464916) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107619411) (lf 828739302619283468) (lf 6107619411) (lf 6107619411)) (node (lf 1153054011731804336) (lf 1153018272367902752) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 2214797335) (lf 963882479503720524) (lf 2214797335) (lf 2214797335)) (node (lf 101717107957911) (lf 1022407284896333838) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101272279) (lf 8191210130727875624974) (lf 15101272279) (lf 15101272279)) (node (lf 1007675) (lf 140748629082150) (lf 1007675) (lf 1007675))) (node (node (lf 999903581619609750) (lf 8043699237328807100446) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 34638576148511) (lf 1022425977802244128) (lf 34638576148511) (lf 34638576148511)) (node (lf 827491) (lf 107757508788244) (lf 827491) (lf 827491)) (node (lf 3293461) (lf 1044939574134571070) (lf 3293461) (lf 3293461)))) (node (node (node (lf 319495) (lf 3391835) (lf 319495) (lf 319495)) (node (lf 15637881001) (lf 126455917625396) (lf 15637881001) (lf 15637881001)) (node (lf 6107537483) (lf 1022439174492110918) (lf 6107537483) (lf 6107537483)) (node (lf 1941613) (lf 792723697592205338) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 123155906617374) (lf 1187857) (lf 1187857)) (node (lf 131953275027600) (lf 139652607492186) (lf 131953275027600) (lf 131953275027600)) (node (lf 5973385237) (lf 78067070566414) (lf 5973385237) (lf 5973385237)) (node (lf 2056403) (lf 8560181050895361425440) (lf 2056403) (lf 2056403))) (node (node (lf 50031738740763) (lf 123159664697430) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076626847213796245654) (lf 124805710135316) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066955) (lf 82468740972564) (lf 122610245066955) (lf 122610245066955)) (node (lf 14093884496544365527102) (lf 8560172052492199690288) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1335331) (lf 12080021548) (lf 1335331) (lf 1335331)) (node (lf 140200551833759) (lf 1022425978070679588) (lf 140200551833759) (lf 140200551833759)) (node (lf 128108474179749) (lf 792716001010728982) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326241) (lf 140750776565830) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1106053) (lf 3457381) (lf 1106053) (lf 1106053)) (node (lf 33538124849165) (lf 15033876534) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388872717) (lf 1044959923018727518) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135039063399366860) (lf 855787287454646298) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 11879587985) (lf 1135007170581987382) (lf 11879587985) (lf 11879587985)) (node (lf 12282388627) (lf 1008926176989364300) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 720654007852548110) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798679) (lf 1153018272636338212) (lf 7986798679) (lf 7986798679))) (node (node (lf 18144022454295) (lf 138553498591356) (lf 18144022454295) (lf 18144022454295)) (node (lf 12416622745) (lf 124804636295190) (lf 12416622745) (lf 12416622745)) (node (lf 69825364418591) (lf 140748226035732) (lf 69825364418591) (lf 69825364418591)) (node (lf 17249050865) (lf 855785089639366712) (lf 17249050865) (lf 17249050865))) (node (node (lf 88255274414894044227608580) (lf 1080981565829988396) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 55531042086981) (lf 140752723427366) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394278) (lf 8560009908611962896406) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457327)))) (node (node (node (node (lf 286731) (lf 3309885) (lf 286731) (lf 286731)) (node (lf 127005338427555) (lf 126455514972206) (lf 127005338427555) (lf 127005338427555)) (node (lf 12027736550504451858438) (lf 1022424880169648188) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15638241449) (lf 1153022669743390742) (lf 15638241449) (lf 15638241449))) (node (node (lf 11476770955) (lf 3482023) (lf 11476770955) (lf 11476770955)) (node (lf 105015240155279) (lf 116561923440716) (lf 105015240155279) (lf 105015240155279)) (node (lf 130856783528078) (lf 8560027917512914272268) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129454063665) (lf 1153011675298037792) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 100615985504407) (lf 16107217008) (lf 100615985504407) (lf 100615985504407)) (node (lf 101167217918116) (lf 124805576613924) (lf 101167217918116) (lf 101167217918116)) (node (lf 9076798002144061571222) (lf 7010555459613533536270) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17248886969) (lf 8191147093527231856678) (lf 17248886969) (lf 17248886969))) (node (node (lf 88521357582479) (lf 1008908581716049950) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570860085) (lf 15234367514) (lf 68723570860085) (lf 68723570860085)) (node (lf 17114587295) (lf 101160438923284) (lf 17114587295) (lf 17114587295)) (node (lf 3244301) (lf 7969876248729490063420) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3244369) (lf 1597587) (lf 1597587)) (node (lf 3825606697) (lf 9372026949020989390894) (lf 3825606697) (lf 3825606697)) (node (lf 5973286981) (lf 140754334236734) (lf 5973286981) (lf 5973286981)) (node (lf 1941707) (lf 1153040261929697302) (lf 1941707) (lf 1941707))) (node (node (lf 9961376916589078724614) (lf 3539325) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 26941189365777) (lf 139652204838996) (lf 26941189365777) (lf 26941189365777)) (node (lf 14295916691) (lf 1153024868095590412) (lf 14295916691) (lf 14295916691)) (node (lf 958515) (lf 1153022670414479392) (lf 958515) (lf 958515))) (node (node (lf 3825410069) (lf 123158993625164) (lf 3825410069) (lf 3825410069)) (node (lf 101717107859607) (lf 1022424877082640398) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272277) (lf 1153030365788028942) (lf 15101272277) (lf 15101272277)) (node (lf 2056379) (lf 828759093828583472) (lf 2056379) (lf 2056379))) (node (node (lf 1297054836638023696) (lf 1026943870946803742) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 69823216705567) (lf 1130522264463933472) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876195) (lf 972886377069330452) (lf 1876195) (lf 1876195)) (node (lf 3227927) (lf 8560181070686570725444) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1368199) (lf 3178845) (lf 1368199) (lf 1368199)) (node (lf 3959791659) (lf 8412634130898297126964) (lf 3959791659) (lf 3959791659)) (node (lf 13758980291) (lf 124809065988176) (lf 13758980291) (lf 13758980291)) (node (lf 7584194605) (lf 828753594659684378) (lf 7584194605) (lf 7584194605))) (node (node (lf 5435957263) (lf 1089580) (lf 5435957263) (lf 5435957263)) (node (lf 3691421747) (lf 16913268860) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530437) (lf 1044913185855012878) (lf 119311307530437) (lf 119311307530437)) (node (lf 1728691) (lf 1044923081460154400) (lf 1728691) (lf 1728691))) (node (node (lf 10404368998033136959498) (lf 123159933132890) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 31339772813353) (lf 124807186710548) (lf 31339772813353) (lf 31339772813353)) (node (lf 137453652033738) (lf 87963077918740) (lf 137453652033738) (lf 137453652033738)) (node (lf 141304358887647) (lf 8560181059691454447664) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11476967587) (lf 12482723884) (lf 11476967587) (lf 11476967587)) (node (lf 1144019321196298398) (lf 140752723410980) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1044961022799544484) (lf 82468741005334) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3260709) (lf 1153049061244076102) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1187973) (lf 3424615) (lf 1187973) (lf 1187973)) (node (lf 90673421238059478307651596) (lf 1008918478931460150) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886822541) (lf 639588118269378572) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735143) (lf 1044939574134423578) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812111379) (lf 13691297868) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 1135030265090900044) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 78070694494222) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023655) (lf 1153022670682914852) (lf 2023655) (lf 2023655))) (node (node (lf 18144022421519) (lf 783713199668428830) (lf 18144022421519) (lf 18144022421519)) (node (lf 94905178124558541550665770) (lf 846759199962005526) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140202833862875) (lf 1044925280483049492) (lf 140202833862875) (lf 140202833862875)) (node (lf 1157564759124345056) (lf 8560172056890246201400) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 125906229469349) (lf 1135039055815114796) (lf 125906229469349) (lf 125906229469349)) (node (lf 117111747289283) (lf 124806381568048) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129454243941) (lf 7305649325995941199894) (lf 62129454243941) (lf 62129454243941)) (lf 3424565)))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 1138821) (lf 1138821)) (node (lf 8486285992611741450374) (lf 8043744282121173909550) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023060679) (lf 103360737443900) (lf 127008023060679) (lf 127008023060679)) (node (lf 909421) (lf 1153024868766679062) (lf 909421) (lf 909421))) (node (node (lf 909820592747806859) (lf 3424627) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 96218744414351) (lf 125358016593996) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843418129) (lf 7010555458514021908492) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419363505) (lf 6789194540624220913696) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 118209782210711) (lf 16912449543) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638441930791) (lf 124803965648908) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777753) (lf 7969786151448175050766) (lf 1777753) (lf 1777753)) (node (lf 140753999036600) (lf 8560118003799113007142) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 122606352326799) (lf 116558836432926) (lf 122606352326799) (lf 122606352326799)) (node (lf 1423205656064065580) (lf 1022408385615937568) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 141302345490593) (lf 972880879511109652) (lf 141302345490593) (lf 141302345490593)) (node (lf 3211535) (lf 999902477678149692) (lf 3211535) (lf 3211535)))) (node (node (node (lf 172037) (lf 3408215) (lf 172037) (lf 172037)) (node (lf 11879653543) (lf 1008906384169156660) (lf 11879653543) (lf 11879653543)) (node (lf 7047159881) (lf 1022435875822960708) (lf 7047159881) (lf 7047159881)) (node (lf 1958091) (lf 792721498568917018) (lf 1958091) (lf 1958091))) (node (node (lf 96216999387275) (lf 3441023) (lf 96216999387275) (lf 96216999387275)) (node (lf 62125695672337) (lf 131955757547606) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569923) (lf 972854491232206860) (lf 14698569923) (lf 14698569923)) (node (lf 811059) (lf 1153024869437767712) (lf 811059) (lf 811059))) (node (node (lf 5973155865) (lf 1144026464598868044) (lf 5973155865) (lf 5973155865)) (node (lf 105015642841239) (lf 1022435872199081998) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272265) (lf 8560289127390813863950) (lf 15101272265) (lf 15101272265)) (node (lf 140754468946156) (lf 1153022671488221232) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 1297054836638023696) (lf 810743593928343596) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 105015911309487) (lf 140754333990944) (lf 105015911309487) (lf 105015911309487)) (node (lf 1876069) (lf 127550328799252) (lf 1876069) (lf 1876069)) (node (lf 3162395) (lf 140750642348100) (lf 3162395) (lf 3162395)))) (node (node (node (lf 204805) (lf 3162463) (lf 204805) (lf 204805)) (node (lf 11745452171) (lf 1026943872423198772) (lf 11745452171) (lf 11745452171)) (node (lf 1794251) (lf 138004279394384) (lf 1794251) (lf 1794251)) (node (lf 8389500973) (lf 96762392346650) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288604689) (lf 11678048302) (lf 3288604689) (lf 3288604689)) (node (lf 3959840803) (lf 139653278580836) (lf 3959840803) (lf 3959840803)) (node (lf 14295908548) (lf 6124994650483552600078) (lf 14295908548) (lf 14295908548)) (node (lf 8389566517) (lf 1153049058693939232) (lf 8389566517) (lf 8389566517))) (node (node (lf 12684894349) (lf 1035947769988956250) (lf 12684894349) (lf 12684894349)) (node (lf 1405154423445192728) (lf 124807857881108) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 8389353549) (lf 5368922132) (lf 8389353549) (lf 8389353549)) (node (lf 9445881521099733975230) (lf 1044931877553176624) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12013887651) (lf 14630469676) (lf 12013887651) (lf 12013887651)) (node (lf 4765294659) (lf 1022421580158320678) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 6789122477532624715798) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227943) (lf 140753058463824) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1253521) (lf 3228009) (lf 1253521) (lf 1253521)) (node (lf 34637904994343) (lf 116560715481146) (lf 34637904994343) (lf 34637904994343)) (node (lf 129756131049612) (lf 828739301008375820) (lf 129756131049612) (lf 129756131049612)) (node (lf 17114734831) (lf 140750776483866) (lf 17114734831) (lf 17114734831))) (node (node (lf 115460667523219) (lf 14228185172) (lf 115460667523219) (lf 115460667523219)) (node (lf 64325524332597) (lf 1135030265627770964) (lf 64325524332597) (lf 64325524332597)) (node (lf 135804250415303) (lf 7010483402019495477262) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783959) (lf 1153025969217847332) (lf 17114783959) (lf 17114783959))) (node (node (lf 52229017165839) (lf 6641611579735509680158) (lf 52229017165839) (lf 52229017165839)) (node (lf 94905178124557991190806554) (lf 1022424877619511318) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123710025162911) (lf 972868784883023892) (lf 123710025162911) (lf 123710025162911)) (node (lf 3293443) (lf 999900278654894136) (lf 3293443) (lf 3293443))) (node (node (lf 1026919682161262724) (lf 100067235512366) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125907840344261) (lf 140754334122032) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454227529) (lf 6494001593950499291158) (lf 62129454227529) (lf 62129454227529)) (lf 3473719)))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 9298140893534214635566) (lf 1384489) (lf 1384489)) (node (lf 15503909063) (lf 1044938474623098940) (lf 15503909063) (lf 15503909063)) (node (lf 909355) (lf 882787995705966614) (lf 909355) (lf 909355))) (node (node (lf 9887797105876965343236) (lf 3449251) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131404458745999) (lf 139651667968076) (lf 131404458745999) (lf 131404458745999)) (node (lf 12396716465226405969936) (lf 7969786150348663422988) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1153054011731837160) (lf 792721500716531744) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7896026205551489900678) (lf 17046683655) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 93696104730989123407855654) (lf 1022399588314824718) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1549287205720621080) (lf 828740402130911246) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 2056315) (lf 7231979452087373643814) (lf 2056315) (lf 2056315))) (node (node (lf 122608365592727) (lf 125354929586206) (lf 122608365592727) (lf 122608365592727)) (node (lf 16980091061) (lf 846764697520144416) (lf 16980091061) (lf 16980091061)) (node (lf 1153045214564909216) (lf 104458973855764) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3178773) (lf 1153043563014766652) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1351813) (lf 3227993) (lf 1351813) (lf 1351813)) (node (lf 12416524453) (lf 117659824472116) (lf 12416524453) (lf 12416524453)) (node (lf 14564270277) (lf 140752723673156) (lf 14564270277) (lf 14564270277)) (node (lf 2056395) (lf 87966299193370) (lf 2056395) (lf 2056395))) (node (node (lf 10671480971) (lf 10604290078) (lf 10671480971) (lf 10671480971)) (node (lf 132503030849705) (lf 125358956118106) (lf 132503030849705) (lf 132503030849705)) (node (lf 5973385299) (lf 8560262104693537964044) (lf 5973385299) (lf 5973385299)) (node (lf 2023651) (lf 1153025968949411872) (lf 2023651) (lf 2023651))) (node (node (lf 12416458905) (lf 1135023663390621780) (lf 12416458905) (lf 12416458905)) (node (lf 135801968320663) (lf 140754333843470) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376087579) (lf 720658405899026452) (lf 6376087579) (lf 6376087579)) (node (lf 2089087) (lf 1153024870511509552) (lf 2089087) (lf 2089087))) (node (node (lf 15100813471) (lf 1035923578652311596) (lf 15100813471) (lf 15100813471)) (node (lf 140200551866543) (lf 846766896543399972) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598382910851810972958756) (lf 1044957166320730132) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3178785) (lf 1153049061109858372) (lf 3178785) (lf 3178785)))) (node (node (node (lf 335897) (lf 3342687) (lf 335897) (lf 335897)) (node (lf 26941055131685) (lf 112162400469046) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 1044959922616074328) (lf 1679437) (lf 1679437)) (node (lf 16175177933) (lf 140749299908634) (lf 16175177933) (lf 16175177933))) (node (node (lf 10805715087) (lf 918833288956182580) (lf 10805715087) (lf 10805715087)) (node (lf 12148170915) (lf 139654083887216) (lf 12148170915) (lf 12148170915)) (node (lf 52232775720983) (lf 7305586271203111387150) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023543) (lf 6789194542823244169252) (lf 2023543) (lf 2023543))) (node (node (lf 12617777292) (lf 1135026961925505114) (lf 12617777292) (lf 12617777292)) (node (lf 12416639157) (lf 127558583386132) (lf 12416639157) (lf 12416639157)) (node (lf 1826911) (lf 828750296124751892) (lf 1826911) (lf 1826911)) (node (lf 141304359002353) (lf 1153043562209460272) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 55528894341157) (lf 16107044908) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 137999850012710) (lf 14161600707) (lf 14161600707)) (node (lf 135805324288167) (lf 7305631311597431685142) (lf 135805324288167) (lf 135805324288167)) (lf 3375405))) (node (node (node (lf 1646745) (lf 3359083) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122169894) (lf 125356808634426) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13624729743) (lf 6493929530858903093260) (lf 13624729743) (lf 13624729743)) (node (lf 1958119) (lf 17180524570) (lf 1958119) (lf 1958119))) (node (node (lf 10182981059645083369476) (lf 14630838362) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93091568025198314593337380) (lf 1144037465016746070) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976631447) (lf 8560009904213916385294) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577650871) (lf 972867685371740196) (lf 16577650871) (lf 16577650871))) (node (node (lf 52228882915351) (lf 8855220868584682405918) (lf 52228882915351) (lf 52228882915351)) (node (lf 105015911276715) (lf 1130522263792844822) (lf 105015911276715) (lf 105015911276715)) (node (lf 14967070935) (lf 828759092217905172) (lf 14967070935) (lf 14967070935)) (node (lf 3178761) (lf 1153043562746331192) (lf 3178761) (lf 3178761))) (node (node (lf 88858040197222780681601030) (lf 8855274920576303972398) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412634141899923931268) (lf 1022425979412856888) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282160193960214593576) (lf 7010555464011580047382) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3277113))))) (node (node (node (node (node (lf 155655) (lf 3473723) (lf 155655) (lf 155655)) (node (lf 127005338443943) (lf 119858445107246) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027664485213765386246) (lf 140754334187576) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638257833) (lf 1153018271696814102) (lf 15638257833) (lf 15638257833))) (node (node (lf 1812045835) (lf 3408241) (lf 1812045835) (lf 1812045835)) (node (lf 97318524510351) (lf 1026943872825851962) (lf 97318524510351) (lf 97318524510351)) (node (lf 130856783528134) (lf 76971182866444) (lf 130856783528134) (lf 130856783528134)) (node (lf 1974385) (lf 6493992592248802672672) (lf 1974385) (lf 1974385))) (node (node (lf 84023517438318590189256710) (lf 15301910628) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103916265447589) (lf 1144037465285181530) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116066455) (lf 6494001589552452780046) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577798329) (lf 1153049058962374692) (lf 16577798329) (lf 16577798329))) (node (node (lf 52228882882575) (lf 100066161770526) (lf 52228882882575) (lf 52228882882575)) (node (lf 1126004372998078634) (lf 124806918242330) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 17114587351) (lf 999895880608120852) (lf 17114587351) (lf 17114587351)) (node (lf 3326217) (lf 8191210156016643063868) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3342663) (lf 1335435) (lf 1335435)) (node (lf 3288670245) (lf 9371972905825460846638) (lf 3288670245) (lf 3288670245)) (node (lf 5973286983) (lf 1022424880303865918) (lf 5973286983) (lf 5973286983)) (node (lf 1958125) (lf 1044917583902015510) (lf 1958125) (lf 1958125))) (node (node (lf 918813498284261508) (lf 3416479) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959783715618958) (lf 126458065109076) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430150867) (lf 8560117989505461846028) (lf 14430150867) (lf 14430150867)) (node (lf 1153054011597586608) (lf 7231952427191074488352) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 3825410071) (lf 981896877879017548) (lf 3825410071) (lf 3825410071)) (node (lf 105015777091751) (lf 1022408384407977998) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384969) (lf 1153025967741452302) (lf 14564384969) (lf 14564384969)) (node (lf 2072827) (lf 8560262118987189125158) (lf 2072827) (lf 2072827))) (node (node (lf 999903581619609742) (lf 1008918477320847390) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 69823216705591) (lf 124805307826208) (lf 69823216705591) (lf 69823216705591)) (node (lf 843875) (lf 1044942872669356052) (lf 843875) (lf 843875)) (node (lf 3326229) (lf 140750239694910) (lf 3326229) (lf 3326229)))) (node (node (node (lf 581639) (lf 3440987) (lf 581639) (lf 581639)) (node (lf 8560118009301034123428) (lf 131953475846196) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6107521091) (lf 1044959921408114758) (lf 6107521091) (lf 6107521091)) (node (lf 7584194661) (lf 1044925280483049498) (lf 7584194661) (lf 7584194661))) (node (node (lf 1140973581) (lf 1134993976442454046) (lf 1140973581) (lf 1140973581)) (node (lf 1080961229026295952) (lf 15302656100) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 48933972254741) (lf 720654007852498958) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056371) (lf 1153030366995988512) (lf 2056371) (lf 2056371))) (node (node (lf 50031738707987) (lf 1026938371845161046) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653869361651826838) (lf 124806381305876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021967331868874) (lf 972859988789870612) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 115457101795695841518534718) (lf 1153029268558086192) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2617548835) (lf 918833285130780716) (lf 2617548835) (lf 2617548835)) (node (lf 140200551768223) (lf 124805576261668) (lf 140200551768223) (lf 140200551768223)) (node (lf 130307497435301) (lf 846759197344481302) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178789) (lf 8560262136579375169606) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1187975) (lf 3539301) (lf 1187975) (lf 1187975)) (node (lf 90671650296583557193433100) (lf 131953610063926) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5436448781) (lf 140753059471464) (lf 5436448781) (lf 5436448781)) (node (lf 7584211047) (lf 999902477677985818) (lf 7584211047) (lf 7584211047))) (node (node (lf 792721505079378060) (lf 12483338298) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 12550824099) (lf 8412697194487219961932) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038389123694614) (lf 792711602964217870) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986798647) (lf 6936804524210208047140) (lf 7986798647) (lf 7986798647))) (node (node (lf 18144022454287) (lf 139653010202750) (lf 18144022454287) (lf 18144022454287)) (node (lf 833265998702641304) (lf 1022405086409916438) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1576312102422495262) (lf 792723697592205332) (lf 1576312102422495262) (lf 1576312102422495262)) (node (lf 17249050849) (lf 8560145035292481929272) (lf 17249050849) (lf 17249050849))) (node (node (lf 99517145063587) (lf 123159932780588) (lf 99517145063587) (lf 99517145063587)) (node (lf 97926090784102505085681668) (lf 1022418282294476848) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076843046387410583718) (lf 1153009475603660822) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3211569)))) (node (node (node (node (lf 548875) (lf 3350935) (lf 548875) (lf 548875)) (node (lf 127005875298467) (lf 131953073193006) (lf 127005875298467) (lf 127005875298467)) (node (lf 12027736550504384708614) (lf 1130511271226540092) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175145161) (lf 7010609507207108591638) (lf 16175145161) (lf 16175145161))) (node (node (lf 13624254603) (lf 3539313) (lf 13624254603) (lf 13624254603)) (node (lf 131404458762415) (lf 117661435084876) (lf 131404458762415) (lf 131404458762415)) (node (lf 130856783495310) (lf 1153011673955860492) (lf 130856783495310) (lf 130856783495310)) (node (lf 13577312605488510992464) (lf 6494001599448057430048) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 100615985488019) (lf 16107233392) (lf 100615985488019) (lf 100615985488019)) (node (lf 103366241173668) (lf 138001326563388) (lf 103366241173668) (lf 103366241173668)) (node (lf 9076770979996205891734) (lf 7231916388498450808846) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17248755897) (lf 8560081975002093977638) (lf 17248755897) (lf 17248755897))) (node (node (lf 105014166282391) (lf 8855274911780210950174) (lf 105014166282391) (lf 105014166282391)) (node (lf 68723570860077) (lf 138003205521434) (lf 68723570860077) (lf 68723570860077)) (node (lf 9371954918371161194654) (lf 1044936275599491092) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3260685) (lf 1153029269363392572) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597603) (lf 3260753) (lf 1597603) (lf 1597603)) (node (lf 7046832169) (lf 9372080992216517935150) (lf 7046832169) (lf 7046832169)) (node (lf 7047028805) (lf 1022425980218163268) (lf 7047028805) (lf 7047028805)) (node (lf 1941675) (lf 8560289131788860375062) (lf 1941675) (lf 1941675))) (node (node (lf 9961448974183116652550) (lf 3359103) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 62125695688749) (lf 119861129461846) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698602707) (lf 8191237151226128269324) (lf 14698602707) (lf 14698602707)) (node (lf 974947) (lf 7010609512704666730528) (lf 974947) (lf 974947))) (node (node (lf 5972893717) (lf 1026932874152804428) (lf 5972893717) (lf 5972893717)) (node (lf 135802102669479) (lf 1022425976594284558) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622493337) (lf 972855590743834638) (lf 123709622493337) (lf 123709622493337)) (node (lf 2072701) (lf 7969822198936891752496) (lf 2072701) (lf 2072701))) (node (node (lf 1297054836638023696) (lf 1135030262003892254) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 69823216672815) (lf 1044959918857977888) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892579) (lf 140750776483860) (lf 1892579) (lf 1892579)) (node (lf 3277079) (lf 972885277557784644) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1630343) (lf 3195229) (lf 1630343) (lf 1630343)) (node (lf 3959808043) (lf 1008923976355463220) (lf 3959808043) (lf 3959808043)) (node (lf 14698520779) (lf 138003205521488) (lf 14698520779) (lf 14698520779)) (node (lf 8389501029) (lf 828759092217905178) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214731789) (lf 1105964) (lf 2214731789) (lf 2214731789)) (node (lf 3959857203) (lf 17047486590) (lf 3959857203) (lf 3959857203)) (node (lf 118761551708356) (lf 140747017977870) (lf 118761551708356) (lf 118761551708356)) (node (lf 1126035161941164210) (lf 140748226428960) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10404369013426501148690) (lf 123159933149274) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 31339772813337) (lf 138001326243860) (lf 31339772813337) (lf 31339772813337)) (node (lf 1126021967331868874) (lf 91262015455252) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 141304358756543) (lf 1153030368069730352) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12013838499) (lf 13690830892) (lf 12013838499) (lf 12013838499)) (node (lf 1144019321196232862) (lf 1022413883576811558) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1062975421309026468) (lf 1044917583901573142) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3309861) (lf 1044953867785797712) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1253509) (lf 3457383) (lf 1253509) (lf 1253509)) (node (lf 90673421238057828838834188) (lf 8486421108292781178934) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 129756131049668) (lf 1152999579327774732) (lf 129756131049668) (lf 129756131049668)) (node (lf 7449927727) (lf 140750239547418) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812127763) (lf 14227767301) (lf 1812127763) (lf 1812127763)) (node (lf 33538661834789) (lf 1008926177526235220) (lf 33538661834789) (lf 33538661834789)) (node (lf 122610110881991) (lf 999877188910268430) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023639) (lf 7010609514903689986084) (lf 2023639) (lf 2023639))) (node (node (lf 34636831121431) (lf 10603560990) (lf 34636831121431) (lf 34636831121431)) (node (lf 94905178124558541550665754) (lf 1022420479572934678) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025195679) (lf 140748494503956) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162371) (lf 1153029269094957112) (lf 3162371) (lf 3162371))) (node (node (lf 810740302977712260) (lf 98967723868206) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 125907840311491) (lf 1130525564072607792) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273498697) (lf 738672807629848598) (lf 57731273498697) (lf 57731273498697)) (lf 3473717)))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 1204357) (lf 1204357)) (node (lf 8486322021408760414342) (lf 9298122879135705120814) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14430036163) (lf 972880880249536572) (lf 14430036163) (lf 14430036163)) (node (lf 892971) (lf 855766397941694486) (lf 892971) (lf 892971))) (node (node (lf 1155085) (lf 3473779) (lf 1155085) (lf 1155085)) (node (lf 105015105904783) (lf 126457528238156) (lf 105015105904783) (lf 105015105904783)) (node (lf 1513254010118275088) (lf 7231916387398939181068) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 132507057856689) (lf 7010555469509138186272) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6715326495144419672198) (lf 16912539772) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638441930775) (lf 140752723214348) (lf 34638441930775) (lf 34638441930775)) (node (lf 12691760790363645214744) (lf 8191147080333092323342) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 140753998905528) (lf 1153022670817132582) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 122608365609119) (lf 117658348077086) (lf 122608365609119) (lf 122608365609119)) (node (lf 12685107381) (lf 1130494776672829472) (lf 12685107381) (lf 12685107381)) (node (lf 141302345441441) (lf 1044938474622779412) (lf 141302345441441) (lf 141302345441441)) (node (lf 3244303) (lf 1044938474622943292) (lf 3244303) (lf 3244303)))) (node (node (node (lf 303109) (lf 3424599) (lf 303109) (lf 303109)) (node (lf 12416524455) (lf 102266661453876) (lf 12416524455) (lf 12416524455)) (node (lf 13490512069) (lf 1130522266879852612) (lf 13490512069) (lf 13490512069)) (node (lf 1958059) (lf 846764694902669338) (lf 1958059) (lf 1958059))) (node (node (lf 10671497359) (lf 3473791) (lf 10671497359) (lf 10671497359)) (node (lf 11215841098488869093392) (lf 138552827412566) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569875) (lf 999876089399083020) (lf 14698569875) (lf 14698569875)) (node (lf 679987) (lf 855771895499833376) (lf 679987) (lf 679987))) (node (node (lf 10805780631) (lf 963886877550231636) (lf 10805780631) (lf 10805780631)) (node (lf 100617327796375) (lf 1130522263255973902) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272217) (lf 1153043559927758862) (lf 15101272217) (lf 15101272217)) (node (lf 1153060609606910140) (lf 7010609521500759752752) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 158331889188880) (lf 11677319212) (lf 158331889188880) (lf 158331889188880)) (node (lf 105015911309471) (lf 1022408385884373028) (lf 105015911309471) (lf 105015911309471)) (node (lf 57731139018789) (lf 17180524564) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195163) (lf 8560262135479863541828) (lf 3195163) (lf 3195163)))) (node (node (node (lf 204817) (lf 3244383) (lf 204817) (lf 204817)) (node (lf 12550758563) (lf 1144037462735044660) (lf 12550758563) (lf 12550758563)) (node (lf 1663115) (lf 17181728848) (lf 1663115) (lf 1663115)) (node (lf 7315497005) (lf 972874282441244698) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436088337) (lf 12080685108) (lf 5436088337) (lf 5436088337)) (node (lf 3959840787) (lf 138553901154406) (lf 3959840787) (lf 3959840787)) (node (lf 14497259716) (lf 6493929531958414721038) (lf 14497259716) (lf 14497259716)) (node (lf 7852564565) (lf 7010510435711887654948) (lf 7852564565) (lf 7852564565))) (node (node (lf 12617777292) (lf 1035947770123173978) (lf 12617777292) (lf 12617777292)) (node (lf 1405154423310975000) (lf 15234367508) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 8389304397) (lf 127550328356884) (lf 8389304397) (lf 8389304397)) (node (lf 9445881521099197104318) (lf 140749300170800) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8338730055520019054755) (lf 1835052) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 1130507971215212582) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798886) (lf 6936696430122569564182) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260711) (lf 1153049062452035672) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1384593) (lf 3260777) (lf 1384593) (lf 1384593)) (node (lf 26941189316623) (lf 117660227125306) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062962225558880396) (lf 76971182817292) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1974511) (lf 118753162035226) (lf 1974511) (lf 1974511))) (node (node (lf 10182836929063844724740) (lf 14362386518) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339638464533) (lf 1144037464882528340) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441649815) (lf 7231844330904412749838) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783927) (lf 1153029267752779812) (lf 17114783927) (lf 17114783927))) (node (node (lf 52231030448159) (lf 95668115193886) (lf 52231030448159) (lf 52231030448159)) (node (lf 105016045559987) (lf 1022425977131155478) (lf 105016045559987) (lf 105016045559987)) (node (lf 17114603743) (lf 999890383049900052) (lf 17114603743) (lf 17114603743)) (node (lf 3416479) (lf 1044936275599687736) (lf 3416479) (lf 3416479))) (node (node (lf 1026919682362613892) (lf 1008906383766503470) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 125908377215173) (lf 846777891659677752) (lf 125908377215173) (lf 125908377215173)) (node (lf 108807456308923179341512744) (lf 747680006884605974) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178809)))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 1204359) (lf 1204359)) (node (lf 2751782949) (lf 9371927869829187059758) (lf 2751782949) (lf 2751782949)) (node (lf 8486466154191170060422) (lf 1044959920737026108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811083) (lf 1153029266813255702) (lf 811083) (lf 811083))) (node (node (lf 9887797121270329483268) (lf 3187075) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7010555477762724118670) (lf 117661971955796) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728595) (lf 8191147079233580695564) (lf 1728595) (lf 1728595)) (node (lf 9445818464107210014896) (lf 7969786161343779700768) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 7896026205551422750854) (lf 17046757502) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93696104730989123407855638) (lf 124804099424270) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509781) (lf 8560117990604973473806) (lf 123709622509781) (lf 123709622509781)) (node (lf 1024123) (lf 855775194034716710) (lf 1024123) (lf 1024123))) (node (node (lf 122608365592719) (lf 131951999451166) (lf 122608365592719) (lf 122608365592719)) (node (lf 138551150198964) (lf 1022420480244023328) (lf 138551150198964) (lf 138551150198964)) (node (lf 140752589668512) (lf 972881979022753812) (lf 140752589668512) (lf 140752589668512)) (node (lf 3195157) (lf 1153049060572987452) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1613957) (lf 3277145) (lf 1613957) (lf 1613957)) (node (lf 15637749925) (lf 119858847760436) (lf 15637749925) (lf 15637749925)) (node (lf 15638012101) (lf 140754334285892) (lf 15638012101) (lf 15638012101)) (node (lf 2056363) (lf 999887084514967578) (lf 2056363) (lf 2056363))) (node (node (lf 11745222795) (lf 963857190736281630) (lf 11745222795) (lf 11745222795)) (node (lf 132503030849681) (lf 126458467762266) (lf 132503030849681) (lf 132503030849681)) (node (lf 5704933397) (lf 1153040261258608652) (lf 5704933397) (lf 5704933397)) (node (lf 2023635) (lf 882793493264105504) (lf 2023635) (lf 2023635))) (node (node (lf 14563942553) (lf 1144030862511161428) (lf 14563942553) (lf 14563942553)) (node (lf 7010591510958326464662) (lf 15233925140) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6107521051) (lf 747680004065902612) (lf 6107521051) (lf 6107521051)) (node (lf 14093884496544902529118) (lf 1153025970023153712) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15100813465) (lf 1080959575597105196) (lf 15100813465) (lf 15100813465)) (node (lf 140200551866527) (lf 1022420480512458788) (lf 140200551866527) (lf 140200551866527)) (node (lf 107598678076771388835266596) (lf 140752387293204) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211553) (lf 972886377069412422) (lf 3211553) (lf 3211553)))) (node (node (node (lf 598041) (lf 3375461) (lf 598041) (lf 598041)) (node (lf 33538393350181) (lf 116560447045686) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388921869) (lf 1130531064315183192) (lf 44535388921869) (lf 44535388921869)) (node (lf 16980484325) (lf 101160438923290) (lf 16980484325) (lf 16980484325))) (node (node (lf 11879456911) (lf 123157382332423) (lf 11879456911) (lf 11879456911)) (node (lf 12148170899) (lf 139654889193596) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 675618014800035854) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800679) (lf 792723699739787300) (lf 8523800679) (lf 8523800679))) (node (node (lf 1540236) (lf 1144034161046044762) (lf 1540236) (lf 1540236)) (node (lf 12416639145) (lf 138004279394324) (lf 12416639145) (lf 12416639145)) (node (lf 69825364451415) (lf 87966299193364) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304359002337) (lf 1153049059767681072) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 88253503491431971867082756) (lf 16912449580) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161633475) (lf 1022435873809694758) (lf 14161633475) (lf 14161633475)) (node (lf 128108608413863) (lf 720658409120333846) (lf 128108608413863) (lf 128108608413863)) (lf 3440941))) (node (node (node (lf 1646761) (lf 3391851) (lf 1646761) (lf 1646761)) (node (lf 91277957943850287122169870) (lf 126456320278586) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14966939791) (lf 675616915288408076) (lf 14966939791) (lf 14966939791)) (node (lf 16040911023) (lf 1044953867785797658) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182981059645284720644) (lf 1835013) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 93091568025196665124454420) (lf 9298194958719975735382) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 118211661586583) (lf 1153009475066789902) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249001705) (lf 999889283538616356) (lf 17249001705) (lf 17249001705))) (node (node (lf 34636696870927) (lf 9297942726354516951070) (lf 34636696870927) (lf 34636696870927)) (node (lf 9224227824150620029098) (lf 1022439171270885398) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245099679) (lf 855780690384781332) (lf 122610245099679) (lf 122610245099679)) (node (lf 3211529) (lf 1153049060304551992) (lf 3211529) (lf 3211529))) (node (node (lf 88859811084653856798556166) (lf 9297996778346138517550) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670170696942895236) (lf 124806918438968) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789404901) (lf 7231916392896497319958) (lf 132506789404901) (lf 132506789404901)) (lf 3309881))))) (node (node (node (node (node (lf 548871) (lf 3506491) (lf 548871) (lf 548871)) (node (lf 127005875314855) (lf 15033810990) (lf 127005875314855) (lf 127005875314855)) (node (lf 12027736542807803314182) (lf 855787289937690684) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16175145189) (lf 828744800177422358) (lf 16175145189) (lf 16175145189))) (node (node (lf 1812062219) (lf 3441009) (lf 1812062219) (lf 1812062219)) (node (lf 105015240155303) (lf 1144037463137697850) (lf 105015240155303) (lf 105015240155303)) (node (lf 122059348295822) (lf 6493992581253686394892) (lf 122059348295822) (lf 122059348295822)) (node (lf 62129856913457) (lf 738678305187987488) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 84023517546404981246148614) (lf 15436128358) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 846777897163571364) (lf 1080990369439416422) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 9076798002144061571270) (lf 1153012773601722382) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577667257) (lf 6789194543922755797030) (lf 16577667257) (lf 16577667257))) (node (node (lf 52231030431767) (lf 1008906382692761630) (lf 52231030431767) (lf 52231030431767)) (node (lf 1548349) (lf 103360737280026) (lf 1548349) (lf 1548349)) (node (lf 14967038111) (lf 1044931877552914452) (lf 14967038111) (lf 14967038111)) (node (lf 3178765) (lf 8560145037491505184828) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3178833) (lf 1597579) (lf 1597579)) (node (lf 3825541157) (lf 9298194936729743179822) (lf 3825541157) (lf 3825541157)) (node (lf 7047028807) (lf 124807321092158) (lf 7047028807) (lf 7047028807)) (node (lf 1941731) (lf 140747555340310) (lf 1941731) (lf 1941731))) (node (node (lf 1171471) (lf 3441021) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 131955623329876) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698586323) (lf 1153022669072302092) (lf 14698586323) (lf 14698586323)) (node (lf 974965) (lf 828750297735561248) (lf 974965) (lf 974965))) (node (node (lf 5972893719) (lf 981896878013235276) (lf 5972893719) (lf 5972893719)) (node (lf 105015777091735) (lf 1022418280012775438) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564384921) (lf 1153029266276384782) (lf 14564384921) (lf 14564384921)) (node (lf 2089211) (lf 1153049059096592422) (lf 2089211) (lf 2089211))) (node (node (lf 999903581552427150) (lf 1008923974879068190) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 34638576082975) (lf 137999447359520) (lf 34638576082975) (lf 34638576082975)) (node (lf 811075) (lf 140750642249748) (lf 811075) (lf 811075)) (node (lf 3162391) (lf 1153043563148984382) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1171591) (lf 3490139) (lf 1171591) (lf 1171591)) (node (lf 1400875) (lf 138550545711156) (lf 1400875) (lf 1400875)) (node (lf 6107521035) (lf 140752723689542) (lf 6107521035) (lf 6107521035)) (node (lf 8389533805) (lf 140748494503962) (lf 8389533805) (lf 8389533805))) (node (node (lf 2214731791) (lf 1144001175697211422) (lf 2214731791) (lf 2214731791)) (node (lf 131953274978448) (lf 15436873830) (lf 131953274978448) (lf 131953274978448)) (node (lf 5704818709) (lf 792711602964168718) (lf 5704818709) (lf 5704818709)) (node (lf 1859795) (lf 972865486348484640) (lf 1859795) (lf 1859795))) (node (node (lf 50031738707979) (lf 1135024762768031830) (lf 50031738707979) (lf 50031738707979)) (node (lf 9076653868811560468630) (lf 124806918242324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 137453853434066) (lf 1044917583901540372) (lf 137453853434066) (lf 137453853434066)) (node (lf 141304358953183) (lf 891809488611885104) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 2885984291) (lf 12214255660) (lf 2885984291) (lf 2885984291)) (node (lf 860289795624386718) (lf 1022435873675477028) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1062977070778040516) (lf 855766396733440022) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3195173) (lf 8560289158177139441734) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1384583) (lf 3359079) (lf 1384583) (lf 1384583)) (node (lf 90673421238059478307651620) (lf 138550679928886) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5167947789) (lf 140754334580840) (lf 5167947789) (lf 5167947789)) (node (lf 8523751535) (lf 140750105313306) (lf 8523751535) (lf 8523751535))) (node (node (lf 1204243) (lf 918836587491065914) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 1026943874033811532) (lf 12550824083) (lf 12550824083)) (node (lf 122610110882003) (lf 855761998686928910) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986667575) (lf 828752496758816804) (lf 7986667575) (lf 7986667575))) (node (node (lf 34636831121435) (lf 139653010219134) (lf 34636831121435) (lf 34636831121435)) (node (lf 1531963) (lf 1130491477466808342) (lf 1531963) (lf 1531963)) (node (lf 1576329145188302878) (lf 882795691481792532) (lf 1576329145188302878) (lf 1576329145188302878)) (node (lf 141304224686305) (lf 1153025970560024632) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 125905424130211) (lf 138553498501164) (lf 125905424130211) (lf 125905424130211)) (node (lf 97926681115941660810297348) (lf 846773493613166640) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870067985174806694) (lf 6125057705276382412822) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309873)))) (node (node (node (node (lf 286739) (lf 3547567) (lf 286739) (lf 286739)) (node (lf 127005875364007) (lf 138550143057966) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430052551) (lf 891816086956720188) (lf 14430052551) (lf 14430052551)) (node (lf 16175145129) (lf 846759198686937110) (lf 16175145129) (lf 16175145129))) (node (node (lf 11476787339) (lf 3359091) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221903) (lf 119860458373196) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071978770662473870) (lf 6789149493632830849036) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13577312605488510992432) (lf 7231871362397781671968) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 118208171532435) (lf 16912449541) (lf 118208171532435) (lf 118208171532435)) (node (lf 103366442524836) (lf 846753702403866636) (lf 103366442524836) (lf 103366442524836)) (node (lf 9076798002144061472918) (lf 7305703364793423233038) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 15638143161) (lf 1153018272770555942) (lf 15638143161) (lf 15638143161))) (node (node (lf 122606352326807) (lf 9297996769550045495326) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723570810925) (lf 127558583386138) (lf 68723570810925) (lf 68723570810925)) (node (lf 141302345490649) (lf 140749836845076) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326221) (lf 1153030368875036732) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7158066364012550996100) (lf 3293521) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046897705) (lf 100067638165556) (lf 7046897705) (lf 7046897705)) (node (lf 5973352521) (lf 124807723745348) (lf 5973352521) (lf 5973352521)) (node (lf 1958115) (lf 1153043560464629782) (lf 1958115) (lf 1958115))) (node (node (lf 9961448981879765196806) (lf 3383707) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 62125695688721) (lf 15034138710) (lf 62125695688721) (lf 62125695688721)) (node (lf 14430134467) (lf 1153029266142167052) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 846764696245076000) (lf 974931) (lf 974931))) (node (node (lf 3825475609) (lf 1135019265344110668) (lf 3825475609) (lf 3825475609)) (node (lf 135802102669463) (lf 124804099866638) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564368585) (lf 1044913185855504398) (lf 14564368585) (lf 14564368585)) (node (lf 14020088513050675347516) (lf 8191183127821809025072) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 158331889238040) (lf 1144037461258649630) (lf 158331889238040) (lf 158331889238040)) (node (lf 69823216672799) (lf 1130531060557086752) (lf 69823216672799) (lf 69823216672799)) (node (lf 1859779) (lf 118753162035220) (lf 1859779) (lf 1859779)) (node (lf 3293463) (lf 999906875724660804) (lf 3293463) (lf 3293463)))) (node (node (node (lf 204807) (lf 3244381) (lf 204807) (lf 204807)) (node (lf 11745452195) (lf 8855401024664405458996) (lf 11745452195) (lf 11745452195)) (node (lf 13758980235) (lf 124809468690512) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 846773490995822618) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473613) (lf 112159112134700) (lf 3288473613) (lf 3288473613)) (node (lf 3557187603) (lf 131956697071716) (lf 3557187603) (lf 3557187603)) (node (lf 14497259730) (lf 675618011176157198) (lf 14497259730) (lf 14497259730)) (node (lf 8389566565) (lf 8560262115688654241824) (lf 8389566565) (lf 8389566565))) (node (node (lf 10404369013426501148682) (lf 1026940570734198874) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 11511025036863824265240) (lf 124807320944660) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6107603021) (lf 96760244682772) (lf 6107603021) (lf 6107603021)) (node (lf 9445881521099734106334) (lf 972874282441506864) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11476983971) (lf 14227767340) (lf 11476983971) (lf 11476983971)) (node (lf 1144019320927797406) (lf 846767996055027750) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1892455) (lf 140747554897942) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 1044957166320730192) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1384581) (lf 3178857) (lf 1384581) (lf 1384581)) (node (lf 90673421238059478307602444) (lf 1144037462869262390) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 112713499443340) (lf 738667307118788620) (lf 112713499443340) (lf 112713499443340)) (node (lf 8523735087) (lf 140750642249754) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013723795) (lf 14228168788) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286629) (lf 1026943874570682452) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804653084887) (lf 140747018027022) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023607) (lf 8191201135623248773156) (lf 2023607) (lf 2023607))) (node (node (lf 52229017165847) (lf 918821190502809630) (lf 52229017165847) (lf 52229017165847)) (node (lf 94905178124558541550600218) (lf 1130506870629826582) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101321431) (lf 792724797103849492) (lf 15101321431) (lf 15101321431)) (node (lf 3195139) (lf 891813886658396216) (lf 3195139) (lf 3195139))) (node (node (lf 1026913085091496068) (lf 9297969756748374245422) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 125908377182403) (lf 1044959919931719728) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273498665) (lf 8560027923010472411158) (lf 57731273498665) (lf 57731273498665)) (lf 3408183)))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 1335429) (lf 1335429)) (node (lf 8486322024707362447494) (lf 1008926174976098350) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 15503777987) (lf 1130522266342981692) (lf 15503777987) (lf 15503777987)) (node (lf 909411) (lf 8560145016600784257046) (lf 909411) (lf 909411))) (node (node (lf 42334217707533) (lf 3539315) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015105872015) (lf 131955086458956) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396716465226405969936) (lf 7305703363693911605260) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303419347121) (lf 7231916398394055458848) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 7895918115861830975622) (lf 17046683653) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772698647) (lf 140754333827084) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691760790363645214744) (lf 8560081961807954444302) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 135255501242552) (lf 8560136018197622521894) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 105014031999119) (lf 119857371365406) (lf 105014031999119) (lf 105014031999119)) (node (lf 139100906021045) (lf 1022413883174158368) (lf 139100906021045) (lf 139100906021045)) (node (lf 140752589668568) (lf 140750105313300) (lf 140752589668568) (lf 140752589668568)) (node (lf 3260687) (lf 140750105477180) (lf 3260687) (lf 3260687)))) (node (node (node (lf 565253) (lf 3178841) (lf 565253) (lf 565253)) (node (lf 15637749927) (lf 112162266251316) (lf 15637749927) (lf 15637749927)) (node (lf 14564270279) (lf 1022439174357893188) (lf 14564270279) (lf 14564270279)) (node (lf 1859787) (lf 855771894291628058) (lf 1859787) (lf 1859787))) (node (node (lf 11745239183) (lf 3539327) (lf 11745239183) (lf 11745239183)) (node (lf 91882494582086001678942224) (lf 139652339056726) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8043744303020015894674) (lf 1044912086343876620) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 111830139851395718072385586) (lf 8191210140623480274976) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416393367) (lf 981901276059746388) (lf 12416393367) (lf 12416393367)) (node (lf 105015642742935) (lf 1044959917650018318) (lf 105015642742935) (lf 105015642742935)) (node (lf 8265118743802991411352) (lf 1153049057485979662) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 140754468946108) (lf 846773492338098224) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 10805829785) (lf 954858784151683116) (lf 10805829785) (lf 10805829785)) (node (lf 140200551866551) (lf 1022413883442593828) (lf 140200551866551) (lf 140200551866551)) (node (lf 107598678076773038304280644) (lf 1044953867785797652) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244315) (lf 1153040265016705092) (lf 3244315) (lf 3244315)))) (node (node (node (lf 335889) (lf 3277151) (lf 335889) (lf 335889)) (node (lf 12550758539) (lf 102266795671606) (lf 12550758539) (lf 12550758539)) (node (lf 14698504387) (lf 17181925456) (lf 14698504387) (lf 14698504387)) (node (lf 16175177957) (lf 999895880608120858) (lf 16175177957) (lf 16175177957))) (node (node (lf 5436219409) (lf 12080021511) (lf 5436219409) (lf 5436219409)) (node (lf 12282405043) (lf 139653412798566) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 7010438366023221690382) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 8560036937906308562980) (lf 7852564533) (lf 7852564533))) (node (node (lf 1310860) (lf 1080983766262743130) (lf 1310860) (lf 1310860)) (node (lf 101717107974313) (lf 16844980244) (lf 101717107974313) (lf 101717107974313)) (node (lf 191321063718988) (lf 17180082196) (lf 191321063718988) (lf 191321063718988)) (node (lf 9408965512754617893054) (lf 8191327243009885143088) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1351717) (lf 15301640236) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 1022424878693253158) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563297027211302) (lf 7010483406417541988374) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309863) (lf 1153049062854688862) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646737) (lf 3309929) (lf 1646737) (lf 1646737)) (node (lf 34637904994319) (lf 119859250413626) (lf 34637904994319) (lf 34637904994319)) (node (lf 129756131000460) (lf 1044912086343385100) (lf 129756131000460) (lf 129756131000460)) (node (lf 16175194287) (lf 122052099571738) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182981044251920580612) (lf 14630821978) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 64325255864357) (lf 1008926177660452950) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804250415255) (lf 720654011073822734) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781975) (lf 891802891542118436) (lf 16577781975) (lf 16577781975))) (node (node (lf 17044242358287) (lf 8043564129339985739806) (lf 17044242358287) (lf 17044242358287)) (node (lf 105016045559979) (lf 124804636737558) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101321375) (lf 1044926379994693652) (lf 15101321375) (lf 15101321375)) (node (lf 3514795) (lf 140749837041720) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 102266258800686) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 1022420481854636088) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282128667113555558440) (lf 6789194535126662774806) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3211577)))) (node (node (node (node (lf 1335431) (lf 3227975) (lf 1335431) (lf 1335431)) (node (lf 3288670247) (lf 1135030263077634094) (lf 3288670247) (lf 3288670247)) (node (lf 1646665) (lf 140750105632828) (lf 1646665) (lf 1646665)) (node (lf 811051) (lf 891795194960723990) (lf 811051) (lf 811051))) (node (node (lf 9731940491) (lf 3219847) (lf 9731940491) (lf 9731940491)) (node (lf 8781505959783715651750) (lf 119860995244116) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167571) (lf 8560081960708442816524) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919587504) (lf 8191147090228696973344) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1253401) (lf 954875280248963148) (lf 1253401) (lf 1253401)) (node (lf 93696104730988573316399126) (lf 1022405085873045518) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564384981) (lf 7010609502809062080526) (lf 14564384981) (lf 14564384981)) (node (lf 1040507) (lf 8560181054193896308774) (lf 1040507) (lf 1040507))) (node (node (lf 855771900802154638) (lf 138549069316126) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1564735) (lf 1022424878290599968) (lf 1564735) (lf 1564735)) (node (lf 140752589619360) (lf 1044939574134423572) (lf 140752589619360) (lf 140752589619360)) (node (lf 3227925) (lf 7969876249829001691198) (lf 3227925) (lf 3227925)))) (node (node (node (lf 122887) (lf 3293529) (lf 122887) (lf 122887)) (node (lf 12416589993) (lf 15033860148) (lf 12416589993) (lf 12416589993)) (node (lf 15638143177) (lf 124807857963078) (lf 15638143177) (lf 15638143177)) (node (lf 1663147) (lf 1044923081459761178) (lf 1663147) (lf 1663147))) (node (node (lf 11745353871) (lf 981871589245796382) (lf 11745353871) (lf 11745353871)) (node (lf 97318457376912) (lf 131956025983066) (lf 97318457376912) (lf 97318457376912)) (node (lf 46734814781461) (lf 1153049057351761932) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023603) (lf 8560172043696106668064) (lf 2023603) (lf 2023603))) (node (node (lf 14564139161) (lf 981902375437156438) (lf 14564139161) (lf 14564139161)) (node (lf 9076653869361651925158) (lf 124805307432980) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 792716001010696212) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884496544902529086) (lf 882802289357127728) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15100813457) (lf 1135002771930857516) (lf 15100813457) (lf 15100813457)) (node (lf 105015642808479) (lf 1130506871569350692) (lf 105015642808479) (lf 105015642808479)) (node (lf 130307766132933) (lf 140753058463764) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244321) (lf 999907975236288582) (lf 3244321) (lf 3244321)))) (node (node (node (lf 598057) (lf 3391845) (lf 598057) (lf 598057)) (node (lf 26941055082509) (lf 117659958689846) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 140752723837016) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 1044936275599491098) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805715085) (lf 1144013270325116980) (lf 10805715085) (lf 10805715085)) (node (lf 12550856883) (lf 1008922878454431820) (lf 12550856883) (lf 12550856883)) (node (lf 52232641372183) (lf 8191029986742780477454) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800663) (lf 8191147092427720228900) (lf 8523800663) (lf 8523800663))) (node (node (lf 12617777292) (lf 1144034161180262490) (lf 12617777292) (lf 12617777292)) (node (lf 12416639129) (lf 17181728788) (lf 12416639129) (lf 12416639129)) (node (lf 52232909938719) (lf 972865486348091412) (lf 52232909938719) (lf 52232909938719)) (node (lf 17249067249) (lf 8560136028093227171896) (lf 17249067249) (lf 17249067249))) (node (node (lf 88255274378863047984037892) (lf 17046683692) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8338874188302428700867) (lf 1130522264866586662) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805189808295) (lf 7969714098252183502870) (lf 135805189808295) (lf 135805189808295)) (lf 3457325))) (node (node (node (lf 7379454317793767374980) (lf 3457387) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957943849737030778894) (lf 131953878499386) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14966907023) (lf 8559964867118130970636) (lf 14966907023) (lf 14966907023)) (node (lf 2089199) (lf 1044957166320730138) (lf 2089199) (lf 2089199))) (node (node (lf 1237015) (lf 1835141) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593222676) (lf 1026943874973335642) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804653068487) (lf 6493992582353198022670) (lf 135804653068487) (lf 135804653068487)) (node (lf 17249001689) (lf 1044925280483409956) (lf 17249001689) (lf 17249001689))) (node (node (lf 52228882915343) (lf 9371729702649489375262) (lf 52228882915343) (lf 52228882915343)) (node (lf 1126004373065261234) (lf 1044959918186889238) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 17114587355) (lf 891809487940616212) (lf 17114587355) (lf 17114587355)) (node (lf 3227913) (lf 7231979464182001549372) (lf 3227913) (lf 3227913))) (node (node (lf 88859811120682653817520134) (lf 112161863598126) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172895966150788) (lf 138001057972280) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257893) (lf 792716003158392854) (lf 15638257893) (lf 15638257893)) (lf 3359035))))))
set_option maxRecDepth 524288 in
private def p32286 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18f630786b90e2a18ec3188bbf057a18f4819828b09112efe30786010d721c54885872b177e0d6c540891521fa2b5453383a917a92efe2d9872b03ea2a04395839d13ba291c1c481db177d442e3938adca20f43e43078ae10b662b9431d8685159614d42959107221318ec3188afea20f01fc06180e101ba11cc2008c57162e2cec61e803108ca020c214849b013620a4882c89f0f1143f603f82bd141d43ee09e90f381c601fa57fc047009a1222570c63115c22bbe303869a95cb18c4306869a95c32b84568872b184629ec1c689d695c31ae487e87130c1a183c8798ad10c622bbc35090fb15fe43ec31d863115c201fc819804709112b860708b1718ae1ca431d847308ca2b942a88ae095ff1ae438a87130c1e1834300852b0a3e258403f86c50c7618c4395806501ba12241ce841d061600b40f74aef8d7243f438a90f315a214d4298872915fe15445774bd583f21c9c39583c9042e2f523c0c78101ee22043d050658a360184832883ca1fb43e43878c6121e61b0c87e81530b3e2d8426784c315dd43f68798c570c762c5c23990fca207018424d90ffa1fe1dfa880c83b21ff226441550fd88ca2a4a87dcc570c7600f401c8471187a2c5c231892ca1f318c434d463d8c7a18c481d807f008e0a9a3e4c8990f9143ce39590f3073943de0fb8342a1eb04fc03f50f38d821ae43038713060a1722878c24b071a0dba877c677054543b6092813309c51ce63928738a1d30dbc8748540a1d70b9c172908aa1331c9c3409098a1d320244078848a1cf1c9c37886790ea11cce3928732a1cb038c0e04835913620d243dc6670aba1b7c43d50e3901e2022870c88b10d941be39183a520dd437e20d85e0a1bb22b43ff873f8e3e1cfc358836aa1b7406445050d98d1e0aa414f50d78dba19ac39e50d58c6e1b1c2a550d387d600ba868c44908d9433e21e807ea19b1134253854aa11f1cac7f083831fc60b94173908e8f6722743d950cb8f82432683280609fc31cac31f825504ae3f82863c7bf0ff322643fc483f907e1ff642c87fca18b128c27147798ef21f6a861c65b0d3521fe333873c8c4721fc31150a38ce61d3a846c4532145228e379874e8a9b1cac36582e505ce42342a647758eea228a860c2df20e942fe3bc88a10e5d42f68458640a1771cac12883bb0d021d5c85cc6bf070942de05f848aa16b0fdc23650a1a14220d2859c6cb099d1d0e38f8742a01b1cac80650b18dc21d02857c72b05be0ed41bf50ad895212ac01750ab8e560ef43ab50a98e563f7a161c241057d0b0616180750581429e37d8113068d143e37d83468a13143c35e8508a14b19bc38f86e1075a1cfa851c6750c81428644d88b2a13f1154228802ea13b1c7c36e866b0e7d175e2d285d6a13716b433d841b0dee179a84cc3bb0ea1425e1e08750a12b08dc11885c8a12716b42d8821290f73f9c39e48478c462284457887a8eef1ddc42350838e56420a848c8a51085423e22c908d88ae00ba845c44f089600ba435c86b116542262d785b1005d421e256857d0a9942167f28882a1070e6439c507d8b5a41f2840c66720ff1c7c39f507d8c56172283dc5ab0cba172283cc72b070941de05f825107720a8a83ac6fb02260d02839d06d115921ae44d886aa0e30924156827a90fb21f4311506f85a20daa39ec71f0e7941b645788a08fc7222c3f1506b842219f410a50698096084433e9026a0cf0d4c03087fb20cb22043c0506385c61b340788340a0c300ec11881c903e1417e1938364a0bb012c11982870421416e3ce814f913e1ef20a6c14f0012053282cc2d906f9415e08a86fb022d415616b83409fbb1be47ee50538d7e1b2c283505189ce13bc366504fa09e3a4c1178ea0a09f08ac1168ea8a09b413476784311d8d4136219842f1d9513fe2ee843909fd412e0e481ee9fdb0e347f650498b5616bc1fd5045a08a3afc2148ecaa08f073c12c5045886210b475e447988f2410c20e83d508d9410e21a846ca08304fc21f903aa07f19ec81ec4490c8113fe02584fea077012c11a807ea0730f1c34083caa06f08ac1a75035889a190227fc215005a107227cc4ff09f21b32819c04d087201fa769ced30d163b32818ce9f0e9a3a8a817c5ad0e4e1bc4366502d861a0d92815c15306191f1e44f87c6a047012c81150278462409a814c13b0381409e02581c90429409606f80e31921408e10a801700fd206e44e881a8af306ec2bc859aa0431c7c37083af0e89407e449889b10053fee25387290ad23fea80ec0730a6d406e341848ea03322bc3ff50178e3e0b4437083731fee1cfa80ac113034d3f7e7ef854c9fdf168c36b86511fdd404e089850aa0230b64186500f8b56171a806c3810c5a1ce2805c7ab11321e52804c6fb0d99401e394844d0a9540163948fe8a0071c943308738a003050c1b94fff87da00ba7fec729095a15ec7fdc4530a993fe62d583f70b993fce3698653071e1cba7f6c71f1fe61de44508fed10021dd445887410e861a9c309872e9fdb0db43558fec9fef22c47fac8a510013fce38f87ff115a0db435887409fe30b341b54fef83b616f27f6c36f0c2a1cba7f5c791113a209a7f4c453095a15327f3c623116221f6452887c9fcb22bc4564fe38a961b2c1c14fe18a963f7e25984b5005d3f762d6867d041e179a7edc6f50ead3f660398079058d) (ReplayFast.packedGroup 6 0xfe21ffc03d07fd0ff601e83fc880300f4200437d8e560df21bfc72b06fd0e06395838087071cac1c14ff38e3a3fca2e6c5ab0b991cd63928734a19b1ca486645c78cae171a86ac72921a9424e0259092a09300f48244c8d84c20974646476d8eda00428b4c0d301ae3a9a8b3c0c1011e024604886409e4f3c9c3458f22a2cb2b6450782ad13b9458e20e85af07b61b328afc6cd01e6457a8b0c63904ae095436684af895e12c4017515f8c72457a88ec12d006e44728afc637012642222eac66b0ba9457635d8710a2ab011c02582a0a1bb16b410790dca29f19440ed8266a14f0b7c1da90a6a1bf1bb433a85ad0c02437a8a4c04d0a11451e298871495fb1b7436f8afca02715cc8094ef386be3bca89fc6ed0a3e1c5289ec4550176024a892c533224943e609c81370e2942fe35f90b98e221c4c09f8364a0db19d47f4c44909153c6e25386cc9de70d7403f4e398092012c1a34cf599ea37640bb8e389db31bbc1af810b06813b5638e91469bd7169433686e503f217526f3c71d20d92da609590668fff00f43f947798ef21ffa456c5a310ba1fa42dc82fb0bd20d24389472f8d9e193431ec71d0e5d0c6e2d690dc80c7244438e803d0b8e18f4031890511aa232c32686cf226a23848ad88e504960e3418d886d1232451c837486d8dd243e218dc2d111960e34125803d0b8e2414367864d0e3a0e7c8a44063922200f42e3803b05d62414465838f03b644f418d806312320e16374909880c70c6c128863d00c642e4031806d05d601bc31e831b007a171c48288cb03b60e141b288e100d600ec0388ef31dd60c4c76c90230c021c4a031c06d05d601bc31e8911063600f42e389051196076c1c2836511c21934369806b002a018c01d807107720454456886d0b5a2ee45b49023062e2ed2456c8bb002a01b4031811511c2168c0358019007601bc03886eb0dda241c811841d11ea19ac08085631bce37ac81085d1116a2c5c2dc486d86360ee445d863d122200f42e3890511960e14470838f0c9a1b4c38e886d120e19ac7f49021217e22b21c2c25105be0ecc1c247df91161f7a436c6770c02178c143914e90033bc46cb82f51ec11fce29584d486370c6c48886370d8e00e401e847509a623ac3eec55511dd0c6e01e85c700c6005c01d806f0c7a1f748aa873b227e241446888e511aa168c337824d075244d410888e10792437437082d1120e07e478d8ed50b6a1754434886d114a222c40087f320de0c6c1c38349061d456e1ca9157807640428aad15722aa44fe01d913f11a9455e89a88d48fbb00f42e38063002e01bc3ee821121ba455a8acc6750919455e48288e111a2241c0fc806300de005c108803b1196076c76c515592321ba485190f90b160f1a7f8c24d1fe1454601c8156a1bb18043758c608fbb00f42e387dd1209219e8a781f7055209ea3eec6ef12220bac035806f0c7a0afc8a787dd073a00ec465838f03b63bc23eec06b00de0afc32685a30da60b7c86e891911960e3c0ed88d1120e19bc12486dd22a20e7c1c286350d3a17a42dc885d10c222bc44d88670fba17541398266a2a3193438e803b22a23bca8a9c6750d41454648386dd11a219bc2d183b5117645442f485b910ba22bc4568fe90e89454633a869ca29f1804338869ca1bb0edc87c4fe98ab615842b188f71fd223d2836c72f20da43728a6cf870b6a3dfa8a5c55d0e7945261b59147a17e1ffa88ec4c52239451627486cca2870ba436651418e4609341d0836aa27f0b641ca830c90c70bec3f6c86311161fb289ec39d1de144ee133913990c2226c3ee51378c6a1a8280fd01f0d6d44d601d913385ae0d6c185513183b62ef2897c21d17c1446e88d8060a2130a141458384a1ff018488d809ca1f319cc3a84c618ce2178a2e3c5ab0c0e171a624c51f0a0d2c5e44588628c7b18f401c803d0c7611c401c803d162e23aa61ec52b09a12c5e62b8c3d08c62c5a3c8c03f113a1e440554ae58e4e1cac14583cc95c326241d78a568ba719ac2e9477f91321dfc030483b906206b440687c28e37126487f80608d7325d41d489888c7b2b9487c860f0c621a84570863d221218042f4871b0d8a1a1435c870f10762ece367864d0b460c2c18481d7070e16e43978b8190c2226c453483b8e560e748918c228d73315c35c91291766035438a8c61085e04c424c882b113220ec28d851909ae2e0420e83d5098230f25c0c63b0c62312426e8b81026e01fc06e8488a25b04dc03f512b850e084a894d0fb21e61c52893c8370f4f22743d351258a6a01fa879c13b21e5224645288910d6d448e89189cb0716270a891c38d071e28d23c0c78100c144860d69107a20e1eaa88ed11d01ee20e641c879d913e1e7288fc55116094476215851aa23744143be51199076226488bc7bf03692c0e576855515c52b7e2a9855115bd2bce07481048c7b18c431e86a095d72c0c575854f15e51e2609c8114829f053c3c4511595ba0ea450747f191361fc2889c6d71127226c44986b6a223226441d510f8f76443644e8790a21706b441d910791321efa5eac0bf079518f687c86010c1e17a45708ae50d72441c38a910b0c7a01cc1af872b21fa0afc5ea8ad4a1fb2a041d28a6697ab30ac14585a30e3618ec3188bd4977f1b74335850d177e142a5eac6dd0cd6122c2448bbf8ab6100c3a2886b0ba5)) (q (ReplayFast.packedGroup 6 0xf2c2c3921d1fc619045a6912315692d365b78c0d169a305c074911ca43f112439586410b5e16ac36390d1099e0ff290dc03d007211c28e8c23f009a11241e483cf0e56486c90e864106f60ddc15f916300d6474290ec5af0d8e10742c3848b032e142a90dc23f243301dc15f5217864a0a1c8db52158e560b7c804520185be4802909c1350235484633d820d0bcd483e07a920d8f3a1ea2905c66f0e8948260bb8cf2a40f0b7c1a0505984a24162902c2292191480e3c687a0a4030ecc893c25120f1145e8938516a3cf1bbc8f351ff841e0d1a8fec35b23d147ee080831ca3f30b7c36651f78cf61bdc20d85e0a3eb076c36b85b8a3e70ebc43951f18c420dca8f7c3b10e8147ae1d891eaa3db0e2c44751eb8cde1d0a8f4c2d70611225e37a8681112d479e1ad8714a3cb0b5c1ad8306a3c7050c1b851e183b60bea4f4c64d0ca627a28efc6e90a561c428eec68107761d5a8edc39505b2468c8ec5059872a41628ecc3952385475e3648382a3ab427c32051d38ff20d528e8d1610705473e37b86cca39b11248cdc67b2335472e3748752a3931bac2f351c78cd647144599020a38b16943728892a3870b641bf51c184ae0e028dfc5e90bc5432e86581aaa37b1dfc3ca51bb82021b9c86251b98272046a8dbc235042d46d62f485c8a367129426751b187d613328d7c2d9061146b609a8114a3571e743b951a98cbe0ff28d3c6830c81469616c86cca3470e0c12883cea01b0e6480651a184aa467e12b90aca33b04ec03f51898dd646228cdc41b090946661ec83f8a32f1b64449519585261902850d0a109c5464e407882aa31317fc2f085e50c4a19f484a918904214646839863ca31f19f42f0518d839a07b28c5c6630c8146260e485c8a1a70b6c86984d2a30f1acc44f5185837e167a8c1c1631c31460611b8210a02f103c80b517f87ca2064030517d8cba1cca1f9c65f07e6403a8bdc891116145e612882a6a2ef19748075175848618428b9c395070545c611f8364a2df0a8c152824f042945b6111877ea2d709441be46b187561ac41b648ad83b622b2809c77b0fce0ae2327c64f2025459e35a8792a257041c3d38770a16b112432f90b4a213112424250ff8d021ba43a750f38d02228a878c65f07ee403a874c67f114542c63308732a12f19fc2ba874ea0e333f40b68ce0a0bf090430850178a12141c2588114a0270f8c2db50018dd23fc633f874e890f18cc2434fe387aa1072456c6d711592efe38f8bbe9fbf00c487f4bb38e3a2eca78dc72321d121ee38f887a95e7011c8b348af8e523f7a23cc04d08f122963958fe2913f1c8c800489d874a405a2eac5a50ba9226e37d901291331ca478d48978e4e425a44ac72b2211223e3918ff09117010457945d38b4a174a444c04b2255220611f90f290f31c8c8784877826e417a43ac66920e121ce38f90b090c30384163436f8e460dba2dbc5a30b6d03d601980f483bf00d40ef41e1806a07820eec03503b90f9601b83e487cf00dc1f340998062026204dc03101350276018809c820f0104083410580820412084c0410211040e020810281f300cc07c40a9807e02a2056c03f015902ae01f80aa816300fc05840af807e02ba0fec04303f907fe02181fe83f7010c0fd40fd806603f21f4c03707d1078e01a81e28403010c10040fb806603ea07bc03301ed101e0228406881301142044405808a1012206c0450819102e022840a8e831c7c3a0485f914a217a3bec8af0ef900464408010902f220440b47d591021f523e5c8810f951e36440878c90b7220443a479791021e5a416c881105920864408820903f22644394815913220523e9c8990fa51eae44c87aa8f3f22643cf480f9132207a3f0c80f0fc1188e445862290b3222c44447eb91361faa429c89b10c12036406885a90a320344284819901a2062426c80d10f121064068840906320344184825901a2092421c85910ed202e42c880a8fcf21643f347d790b21f5a3e6c8590f991ad644f86b49027227c4264809913e204a3dac89f0f691db644e876c8f9f22744294785913a1f3a35bc8970d6d1e0e44a86b68efb223c35b40618f0a01823bdc78300c11dce3be80608ee31dec03040118ee200423b7c77300211ad63b780108d63202440788b70e890db62b083ab02860db435a871f06de1884358861b0e8a22c445288430a810dae391836a86e71c8c1b9436d8e460db21b8c72306e11d1638f87448a831c842a045b98b4616e22ddc5a30b7516f62d185bc8f1301243c4486d8e4e21b2630c5ad18c1454e32d9152a1471c9c85148a38e4e228a82bc04920ad41a61189068a0d7012c83550958b56425283bc68320ed421e3949086a0b31cac82c504b8462412a27fc23709fd084602582108427012c10942158096085210cc04b04311076026841c8ea71c9c3a947518e4e1d423aac7270ea91d3e393874e8eaf1c9c3ab4fdb8e4e3f6a10bc04b042d07be01d81ee8a931ca42a445478e52151a2a2c7290a89152e394854a8e6f1c9439b41d58b6207521efc5af07bd179e2d685e6822f012408b41198092046208ec0490239046e024811a8183011c06040a58072029208ac049022917262d585c88b9716ac2e545e58b5a17922f1c5ad0bc517862d685e083db00ec0f641f5807607d20f8c03b03e107ce01d81f287f700f41fd43f9807a) (ReplayFast.packedGroup 6 0x11c0d348af8a9a22ba968c44d0a914b3e1f5846c915f22bc83c454d8d961532457c63f04aa095c45752cd8dc241fa965c23b03e94b2633886010d354b1e2d686f725854b163cb87b8a587129436646a5a3221cf2351c6a50c4a1a8a960c135022d4afe3658fe120f14af633f858b21554aee16586e70ef94ae609b811a8a9b151422c854c8a0f106c37b8506a2971b7c8a551178efe445a95bc6ef23f31cac8fc52b5a1c622dc83f52b388a61212958c239057d0ad606782b5013244143f252afa0fe186c1b552ad8dee1782955c8530b711e0e3118782a55315ac3a752a7847a07d2952c6bd09521c4421e83faa54717fc38b46a98d561a9c35487f1106a0c7427183490a261c52950c7270dea4a7e16b86cca53b092c1b5529b8bd20aa4347529987ee171a43dc44310f54a5e0e48210a33f1b2c937919f07054a561fb84d2910b217c442529385ba0c22948c4a7099d4a3e2f585b6a0ab1bbc1ad9054a51b1b4c1c5863ca517421439e5289895a401a943d2850272045c3c484eb06664a0a4f2c11707860462031c60f00c601fa4f0c9e113ca15444f3528581de03c4941c7030d994a060bb8c34a4ff09e40fd503fa07e107293ec11924f703c407786cca4f320943cc5277849e082c33e829ea4eb00a401280db031604d40608209022903e607480f8a4e74724308447788ee18ac237483b81aa20ec24a527185b60b841b2526f85ca09541c1526d81ea49ae1a787fd0f4549a621083d301ee49241f252678ba207f2932c0d510561252931c5d103fa102c41287d8a07b0ff41fc865f2079498613880c0a4bf00c40688770a4bb18b431f8472a4b704ec06d8b66891b017c02d805722321452243c4870919496633c8756a46348c43e2478f87ca20643c752578206003c0fd5255a49203da929c4a70a8d494633f8fe8a49f1af426747558d020f143aa524d8c4a18cc239524b82f630c629d8c30a49320643d252478d163f5a922c0870f21490e213877ea4830b5c5d0523f8df219f410785e2868b089c01a8041024a432219ec3450d7e0cf291ec12d01d21374083523b80aa015c91cc7fd06a148de37586cca46b132c3665233889211ca918c78503f92cd606c8b34a45f1e7c3ca522d81d203da915c7a30ffa0d52910c1cd03e1487607a80090131002e02e80590016003c90e521f865e0c8c366521d8132480c07b521b839607ba90cc0eb01ed47463cb8856a37b222c867c7a90f3a03da3e6c7cd0f45410e18b81c503fd359e1ea8fe30bfe0ff261ac08318693176882879298a703d49068104815b020c0564c35815630d43c94c4d81da052c08287ab0f6d30d6882809a9863021404c8c0d82961ecc3c3473f9fca406439f4bdf8d921aec1a14bdd8d5a1acc5edd07f17b33fdc1b54bd588a616042a24baf847207c25d5c309061a2e9e11d81ee97431bbc19f4b95832a2e36071902896f705ac0918b3301da1e543d5810496cf00f4867471b885e035438d4b4da246291c4ee838915012cd604480a480a319d432d805116692c8605a80b707992c065ea83c895e32b54578855116012b96256850a89f32e042db40518cea1124028848b047e2dba028c0510cb619d4385869f09f2067457244f98cea196c385869f0e9a0144224921b0d0a122402687690e022d3427c872b164248ac1e6840f057a3bcc1e54b21a42e112424485871fc62c8423844f9809a08fc2248641050648648e8832109f2458a5a6c23f06362d3414382110792073c3958640969b0ca41928c60966f03240638e9a9667021c0554b2581aa032c678481f806600dc01a8d6680a31c2c32d86750d3e08fc5b786850cea196c5a6869f00a216b435d84490912410c90e4051889201442394497885e3142028c4490b5a485c5b38b7b0916487c599823f0b5616c422d80e103de2c94021902900a22cdc5d68c511792032c098842f006a2e82028c0430866088c2fc881f108620ac0288ba5178a2cbc0988035018e1dea028c49700aa01445ca4b25976a2f645f08b25045210bc5c64ba1843a440a5cad1030196035458f4b3388b6312c5ee8c5b044610c45998b8d8196125c415881f0bf12dee35d86c10b5a112423f80dd051630340608fe3011211c25b3c23f08922dbc2444b4d8cb6112433a8b4d091212140ce870b0d3e037414580c1011211ca59ac70b0d3d2cc626180f695cb03741458ae515e52c860b084490916066c0ca8b21166a2e346268c3517be2dec5d58c5d007e032c04380ab006e10a4111812323792c86070823f08b60afc1388b21085610cc2178fb096432cc49108b67172a2e845908baf0082049c1118037019646f40574b31974e2f6c5988c3118a604c40218223018e02bc01b91bca4571ca4572858d091548a6193811a8bf71dec42185faa4430354098883b092d2d3632d84490b9e2d3426b9220a44f194c368863ca44b20343d845d38dba427443585d2a44703cc017522188da3f8e21a8fe2981b08fc02684492436103c03f81370a161b2c3638c0ca43f15bc23c4c17838a0772606c4f916de122a5a6c7630ebe1c2c3808b4d06be19d432d869f047e0134224921b181a103c03f80e108e5303633a865b0d3e08fc2e7844916de11e42454b6f8516037415f4b4d8cea196c34f85cf0892474415e904308924744145848b050608fc026921b00fe0d8c90f8137073a))) (q (q (ReplayFast.packedGroup 6 0x506e099851a800f00dc40a877f000e0f927f5cfeb0929506631a863f091d505e17a80fca82b44149ef541384ea4ca2a08c2950c81503e0b293288013017402c8008a81b074c12c540b85b600baa04c02d03dd1e463c881aca80f19d4224865b0c81428e3af90a2a34b1cac8d254058d020f143a8540385b60b7484f54018cb61124836828f01ba2bca9ffc6bd0e294ebe32c8732854b4d2c07693ae853b0a9431a829ca7fb0ed48ec53fb8cba1ce29fcc62d0e714fde45b8742a7eb1b4c35251a9a35211ca237c46f08e6197c59d53f3a1120f5436682e5005d45ae16f916aa7e316bc2d583fca51f191494753ef82961ecc3cd50cf81d2433a194c429065148b6090922ca0af415c99886cca7db140408b482990524da29f5c137064e04529f4c3f9273e0f5c24253e78cae1722931c0c104e2498a9f2d2f90bed4f8e9ae841ca7c311949efc08327bd3fe632f8ff8a77f09e49df53df818a026a9eec65f0b914f6e1e9938ea7b314ec2b253d7838a07ea9eac037085243229e9d2450f75053e0a7809aa7a310dc03f536382464d8a9e7c46525014f3622d9390a79705f405553c98b2607029e3c82500c14f161488640a7871f040d653c1885a432a9dfc5d104014ef637f927aa777058c0d653b9886e13b491b841ca76f0214068911b272d4ed62309340a7670bd41aa53b18e0a1b329d7d00b02054eb609e9346a757170c26953a987a610129d3c43d07f94e9621c841ca747136c28a53a180560f4408b84d708094e7e1ea843507f14e7609e80db2737064c0e05399887614da8e8c0cb0a7602ac8e88566a72f0344231809aa72b03449c9c4652723021404d536d825205bc9ba482b8de616149a24829905620a4407910526da4e3e2118404a71b14ec4d451218246058c8908104a717129c2a55389827a4e1e06d81c0a6270494117810306a61ebe3fe87ae986b03142338c34a19f04848679312a70b031461a5383846a0d929c0c083018a02aa9bfd27b022d4df63ce87bd03554dee29d8ab8a6f30ccc19c86cc90db1d7c43653778f7a06d29bac0e926554dce23083e486530f4c26f840486430ca419086cca6e308f481947918f221eea464c799221a20c43dd849500ba06b23a9c6f50ea5231e46488c700fd4dbe26f91bca6db003404d5243808a490a00ec015003a01fa9b5c1cd05d1004e009801b00fd4da62118494a6cf119c04d536580e601d4190830106c94d8e020816321954d8693d933c8f930f5c1fd41df912221a42eb400b8dda1bac20e400980be097c00581df0f921f2c3c587a10132002407b535f9fc64d7633d85e2a6b704a490c408d811602343205359806606d43de87bf0f3a1dfc00280f6907f146c41f8354a6af170c1fd535582e602aa9a9c27901514d4611892dea69f05dc13a80a8a69b01d403e80a5004e0fe29a5c17716651e060198780a69300cc096842f0f014d1e01c80df00fd4d1633f8756a687121c2248485249a4776341930aa1d316148ee4b038b0a43a2575c3d907fd2b7e56f8b0315d52b7e56f8aea890311ec2408640851f0a141478640a68303ac2639268a67f1374082530981d60bd407a426f84424c22132c2650c2a09ba99ec13909e2045a99dc043084e17443bd87d703fd4ce603b807507fa00b40f85337806a049c020843324094cd609180ed02c64484081533381d604b4261883981ee20e428a533189f603c408b501d80ee4072997c21d038a0782996c243047617228dec12101d205ec8de4001904243240008404a65706b482d80f6a653021c0545327958a17ac563532589ba2dee0638b7aa6470d6c5c24ae18092012c5ef4985930a2a0c53483a31341261657083a507562612990ca79263f0e94531531d85de2ee45fb82f9168d4c6e0638b2ea6331a2c5d2531785e204ac07a531582424c4e0748102a6130c4c1a75305a60a30e42148c50a25f4c248978bc8982f0be460b5311826204a45ac530f8f4203da986c0d9261702240604baf810a02625a5c5ab0b622eba177d30b16960bbc5a0530b85e20bd45de53098452088c5da5307806e00d45e05305886210b4617521d8efe1dcc3c5879d24394bde21b92f6a607049c26d85178a2e04120a7c14f03592e162d585b125e12e0e5c28b8305ea2cf2980c5b5173d4bfe05a848aa5fb16ac2d8823d03e1317e61d84c518bd4bee8589048a5f3210c3bd52f78b5a16bc276841ca5eb16ac2d6806900ce1842979cbb90b6a2fe2978c23b03e1316636b85b505f5310e5cc8b9105ea2cfa5becc4318b213745be52ef8b5616b403d80790c214bb633f858b1fb54bae1b283110a2e041a2efc0410bbe3382970c6250c5a0a8a683c13909ea046259dc3d507f9177e0218d07008a34ac59d8b3925c204e427a843725d60464015927b0bbe1072975c04906760cd419587130bba458a974c2370e311416229848a89fb13f428286cca5c3010c68380451a562cec59c92e109fa1414366833503a24ba410a82370e214ba6022841b1a554b960d987bd0f3a03d2970c0431a0e011469592e125c94b9e3df81b2a5cb010c68380451a564b9c27f92e5026e1c62973c33b06561c52972c11909fe00a438c92e3846a0852970c5dd0bbe1c4296fc1c903d94b7611982410bc94b6e172825506f946062f391810bc14b662e6823d201d4b5e0708470a5ab1c0436652d38092) (ReplayFast.packedGroup 6 0xa8a3c1c71f0b4a19ac3c15543a0322172aa0c39b0e69401e33b87290cb6401aa9fc6f52a7554f6104833e8baf19ac2eb49a78aba269a913c38d244d54ee33f8750a9970b84a655539a44a1592a9bc6f30d9954d622995348eb719643ad8732aa6b16042a4457d8afa4012a99c3030d9945460e09150aa6315fc9a2518188361bdc33d9180aa5f41e435f8756a02b0efc80a552d817e0a7257bc56315ed54ae0fc85d6aa5319d434f46b78e3e1adaa93c399215d536605f906ca55f4354a6c854a97bb199c32391908d6f2f7435b889321c622cc9574bdd8c3e2f72a92cd2102e63acaa91cf991f1a13146cb552184660afaa8fd40122a554761cc9002aa3715fc7f855198b064b42803c44d200e4354a6cc4b3096a536432055178cb648ca238c44908e154561e18fdaaa27067c3a681a0a41f03a4090920eaa230f14a87c58b2689138e07f84e2a2d70e648b5550d827a07021acc2d706b20c22a85c6790bc1542621d8400aa0f19742e652598b164962a82c03d00761732a81c681078a1d5aa80c25122e553fe08884b101e553f636186c7280d458637682d922c245caa7dc577292953e6a0586cca9ef127ca5f46b38c3e1acc1b554f588a61522572c6ed15c94a6e105929aa9e71bbc1ad8716a2e70b648b954f188621dfaa77c683091547ee37391fa870309441dc8380a9db1bac2f054eb877251e2a74c6bf0e2d539e025804d0bcd53967f18484a9c70e5484754e1a21e06b20a7c085019a053a907d20f0205537e07580f4a5cb03ac09492e4a97f1694a5f476f8fae1dbaa35c2e128d5537622985690a91536e015802d22855366129824f005d535e22990b6a9ab1f3c2b348858daa1924442864ea9a70efc8ff54d18ada151aa67c4ad0d99533601683ed25b1532e171802ea9931a0c2298640a98f1984a29547d81c251f2a62c56d25a1530e0d294c1966a055aa5fc6e3112546fe3f1885904f61a3c0fb91bea97b19e437885e290931c8c42288491126438c30f8372a97710ec1fc54b98efe4992a5bc575268952d6127820b03a952ce24294b188ee10d423754af8d020f047ed445d88ba1a42a56c3b920b152ae315869ea06b196c81a54a980f201cc15f54a781c20292a52ce9f1c6605ec6e854a3847e0afaa50c16f02e63352a4fcf2f1a2a4fac0b58e02a93b151c2a486cb0c7e0e0aa4dc4c71b39526635e854488d311a42358640a24f0eec8934885910a1a3aa4bc77d10b9525622490b6a9271894319846ca92310ec1fe53f9a7f20e0aa47c6690d1d52362ff948b8dd6178a7ffc65f201e3ffc2e4516b876645aaa44c3d707f1468e8d1837ea90f01844188494a90b17242e5843507aa197c1fc53e588624f92a41c04d083200baa40c2df20ea429c11a8212a8f7412c14f82a7047251eaa3fc139022d51f612082c6a3ff1be48ff482988ca20a2a3dc0dd058d51e62bb80bf03493ffe0f48ffea5b3173496c81eca8ef0b7c1da9078a16f1a0c85b547584a20ee483c5473962e21642dc825d0d1d51c609b8116a53719f414f929b0bc551be05a8486a8db15c4879546b849e08240ea54698ada519ea3285470a9212d422c802ea8cb12cc22b8544a88719d42b4848aa1b319f491f820f0bd2436278dc8a10c36510a433c86706351abe2b081430e861d0430d86190d5e3c6aa31c63d20e647caa30cff320e647aaa2fc2df070551761c78249055a3fcc8a788ab8fc222aa8c8d19120fd516e94690db23d94a7616683892539077e2d281dea6b304a49ac483f826620fa031c60d00c548de2d69236977f16945df4fe78e3e3f9aa23c647288d4dd609193749053034441453b9a5ee4ee299dc223267500060228000a65704a499552a589964a92936c12b24d91c6e098871aa38f1c7c8e351618e5645828b1c04d22c54ad637092b4a83b10cca0e42a582ee0a92890c0ed22414efe11193bea797032c9e551d1810e47429e7c0cb279d4d3e043934ea777048c9dd5281818a4a025eec61717b91ac62b086b0a8930b44a2452cd8cce4b32a1bc139286d50ce0939432a8631094a18541b8866506aa0bc12b282d4c260959308a8b3032c5995457819602aa9aac0cb26a951562d5929ea67f049c99f4c17843a305a92dc24324b5499e11192669acf10f46b351df8ec2477aa1ec0e1287950e609c9438a83f08f4a0f545387361ce29abc43d26ad43a637990e8a4830d6c92052118df24842056c0c50159514611c81ee966f032c59b4b2581ae2c92914c137245127a632389e88bab1b742ea488b8242222a444c2331111513e11f8860a3bb03648ee544d8eca42c23b3c767275d4a5e11892968bbf00fc2ef4b3b886a2cea976c3c325d949663789258a0d30724834504b8076412aa25c683017e0a9a95ac3a5256a41baa24c24b074a0daa7f3c5a51fce4272a05c2dd2815511e8c892cc907304b441c50a38dd2428aa22c1b9036e01faa21d01906d5185616e830c8c27184c30a8bdaa8831be42f350f5847e43d2a1fc3fb004e0292a1ec239058d50ee11c81eca87313dc08c5437865613ac08c505d864a4172a1ac3f927ba0ff2a19c4dd01da041aa18c4d9080950be01280a4a85b1bdc2f2542b8082049c3bf5429a01e07ba14cc25305320242a13c6750d3e5096315848aa847148c28454218d061222a0fc5c303e12cc6075812d1661507611781330efd)) (q (ReplayFast.packedGroup 6 0x284415689deac5b1b24b1e963b2c5a2f244ef81db2c7f0c2c524563d8b562b4ab1dcadb0b5a58e62f58ad6ac6f1a2c5f856358b6a2b4a442c5eb110958b62d585b12c5a07cab19c7130e2e148c3b5562d8d9258b418456318d761b241458289067d58b635d962d0e2558be2d585b128a158b61cd962ca6332eb498c8b96ac5b1aec38b862f0c6e1b2436085ad0ed614cc291858f22c61212b15c6bb0e2558a631b86c70b56189c2d7843b08e6133c1ff56278e2a10fc82f562589ea1212b11c43f0c21588633d841b28811a7631686350d39520609481aaa14f429ca40561f84ae51dab0ec0e32945586e50282ad13a55866061809aa84b3d54780825f197148563129424a183129490a50a7802e429c1da90c1046a0b7ca3a9079042618fc2c3919aa9030ed437d82df1c7251d4a405009a9964022954c6e90ec24aa2b0bc60d0c1e01fab0ac675009a011c22484888de319e437894e6ac2719d4315869aac2310dc242560f8c0253b243ec65310f94dc601d9370a903044c2c383b528ee404412b9481095e55bab06d1670155582ea6e8ac8ac131bbc44c48ef91de23cc03f560781061e429c2c465270958160938c4ca7a301349e8506f91623fd445987eb116a1f7c58b865104960b341c486d703b647d4837826705f6289c17e85bd085a08b45b4560387161abab00c38d04960ea4affc66f0d4d186636f86189fcf19ac12586551fcd348e0b28d2286e71574251861921220dcc458861b0e8921ae22494ee8bab427443585d48c9f193c45a55fd8dbe158c3a246ab8d5618f2a7cc7290c6e1164a7c46b7893e1b7c35b55fb8dba1d12afcc20d2881465e2509196908f168c32688470e5d3b5676a8370a18f431c0da4de791522f6658b91f48d4f379c35386ab17b11a9e83f86a71bcd57de1d292ccabeb0e6c18355618c8e18f2a67d297042208d418350db847a07ba808c2e504aa41e27c5c731236a1a3a78dc729299d184e30995611e3618f26c9c03b061521e69498ba7202115066c984c71f15096e25181430a8107761c6887921b61cba0e3c22504b6071c0ee55f38cb64342a90c0dd05125482af8c3a9075a295aaf7c3a912f947361d78a60944f09b406782668c9f2c5c3274a15942a473451355ed882a1212af5c12f036a431c1a7544388a6510a839d0730e85557e1c6955e90fb092443e5211aade106c8cd92110222427a23dc63f08f60a9aaa6c6e72a9957a63708744a29b453477655e78f961fea80fc71f05a2407c83755e58cce1d0a7f8c58b1fe1578e370955eabc319dc81a54a9a952439297cc52b0e2917e697c85f8abbf19fc24255dd8cce158c36f873cabb71214aecc43708392bbe32b8aeeabaf038c16355d5a40648b2ac6c4532b19574e32c87630e65574637487591fe121fe2c590008ea71b7c43f43c387861d4aae7c52b0b3d573612794c8a81b503436655cb8b0e405605f9014ab9304f403f8437090d571e28e84a5113557161c390028a17129428f850aab87121424480bf0b194e9622893a4a4af1ba43ab47d38f561f4c92b55c1810602a2adfc11b022a1bb493d55bd887600f402380dd21e956ee27586ccab7305ac06393bb221e4ca2adbcf591b1213147a255b589e6121aad9c1f915ad56c60689348ab5f0e548d750c38cea430a8d3c251234d56b62538bd4ab5703a43c055a9817e45baad3c4430c45569632c8738ab4741ec9a885e2ab43277c0ed8a48ab3f0e6c9fd46af87561aba918c21d24615676392929ea99b197ca6650358e5240d29e5c087279547460bf91d0a69f03249a751cf8e52473a2ebc6dd0bad566e32d8470ab3318e4a3b464f8daa193aa6bc58129ad47d632891f4a86f03c4a1b525b808e496aa4cc75d2931562e1cc958b1149565e819807f008e121a975c12725d54fce02693f2a4c7088c93148638ca247d40ed8862a9331ccc2b586250c56526495445718ae2228aa85c6f12a15565632c9452ab2719e437892970bc556461cd8736ab1f1974a82558d817e406aac5c62b0e7156264ff82ad139945061689140ab0f15bc2cc4c5381d2314aab7c6f72add561631f8806a3e30f541fd50919fea42448f855838cea1222346c6670d19475633a91d48a2f049c28b51f1a3e21502ac0c1c9283d55fe391824b0c96188aabec5770b3955ee21d84d2aaf32cd4a53957788aa122aabac3e109a555c62b78596900f1a0cab846af86da3fdc3574777894a14742674619a1c622dc4038777094615743a286190a8155ce31f82a0a463071491881e0aae302fc150556f88361442ab5c24b2ad555b606b8772aabf0b441d286130c7a557cab0556b8cce4ad23bcc77904d547362b791ccaad302e40d25567821e068aab2c0a102b5558e050844f08e50fb632f908b005e0fb423654c98e525322ab0c6132321557e450861b203241ba8e7c5ad239d557633e92acaa3f19d4a8f551b8afe114ca4c951aaab703bc08e554d8abe5532a23c667288d55661ea9420aaaf0b44aa75483a906179aaaac049008e067a8e7c4ad239d554e12592b4836322cc3a241af835e01540d85551a4f6047294dc24f2535553e125838d244e436c1b5554d87460b4439184a1028621242a0861d8c42187480f889e90930e8c16881431091552e333914aa27344e48a7554987564a725edc3a90cde09345ed5547817e1a0c85b95458c7e) (q (ReplayFast.packedGroup 6 0x409c150829f079602e40cb92228bdf2f1c56e89170bde4bba48bcbd303e117be5e68bd117c22fc417587690d0a1aec26887170da61c7416581f1070e217c36485ab0b5a16c456b8ad3122e246c54185ef0bda193439788a9114e07cc5b69475162e1fac8e28bb9176e16f417e834d097e404c55580c301a614c40e08b9097e31344b154be183e217a45e9c3870b562b4c4ef8de70e5d2f461b382eb178e0e740f84bcd90be28425e3c1f107362c2e2d68ad70dca292431387330b6216ac0f986c70b420b2c56989df16da1b5c3b18b0b15b658e45e491f50e1221745e384cf0efa12ec55548698b5a16c411b821483e3590c43481f096db29245f88ad283e31344364830903e10bbe06394e1015107c652484d1059e16b40f88bd1204e4c720f8c4d117ee0c5c5b682eb09a22fdc35d85ab0b620bbc97e81f1183a01f42e88c1126761c5a5dad4e126512bfe3dd81aa90d321a452489df07122bd68948a829113596456e486989a22222332c6650d1d217e16785ad0b6209c410c885f0792317c5e9485f859e09c431c86c910be0e0cb1785ad0b6208642d58ad327d62ed41ca95a090bf09c416785ad18be44a41c3885f0b5a2b5c16785ab15a609c42d88219179a18bc313911f0ec62b7439788a921c237ac2f4869e90bf16b456b85ab15a616c426886bb0d921c4c2f48deb10d2217c4ef90db23ea58fa268caff09a22bd45f08c470a5645725f0caf5059e475c57f95b3225e13442d585af2c6a59049f883ff1676107c3b492ef17c22f2462d8043006a314422d862f0c6e12142c98bad02620354a5c56358d8e4bee38684cea26301ec03e8364a23f58ec56d4c47ac82457257acaf5059e311c03d807d06ca312e36485ab0b620e6c5d54c4795ea134497d8c470ec644c2623c4d115ea16ac2d794c707f52c2688f8ba295eb2b7457f862f0c4e2bd462384d115ea10ecb2082cf23ae2bfc35d86c90d8216b43b5851f22c62f8c5844497892e10cc2188c4a892f125c62d511f972617445d64af585fe435488f8af497c72f8c632562d899e4fc2ad9c23b2a8316c42d581eea5eb10b42198c32a3af16b42d892e289a3475caa087692a821b1c38684d125ea4472aa1c6370c4e11b2aa0caff0c4e475c317869a988f1c3434d4be397c6174462352f58ec6475e2d885ab174e475a977d63915b5475e8eb92ef15b62bfc38696391872316c2608aaaa5df1b1c38684cc9797319461d85b51795475e57f85ab18ca30ecb1a8bcaa263593c56d4c5fa7d6284257fcaff25ea592412192ef16ce1b1c5668c3d0e161c3c62f51298c72475a57fd1290c5e18dc57f5129a262183438582430d76550448c9128aa831c2c566870f0b3d317e62f8aaaa7d756cc53451318e1644c289dc62f0c4e0af43504bdf826e00749f54b85832240a22dbca83074229a217fc6c7099d0b3e16785b70ec62f7c16785b70ec618bc31382ff0d410d068fa954325390bfe2db860d0bd216ac56982cf13be194448c891d0ec6189c39a83870d760bfc524913b2c2e3bcc1a04ae19622119461742ff8c4e5502167c2ff070e2b742d58ad30c9a246448e8b8515c20b3c2db862f0c4e0d6c1af96170e162924350913b85520af44ef8a1103b647d4124913a85ff2b742d58ad315c24c8c1ad82ff14912e1657082cf0b562b4c4ef965d170a58b2b2ec35b15c1596e31786270d3e1c2c3504c5f98be2d7a570cae10d920c2c5248add0b562b4c16789df23ea214c4538ff2acb329241c789deac7b03840ab530788461e02980c07500f20702979c13d0e2944c631786270d412b862db862f0c4e2b84b17869e95c316ac2d890da868343e41a048898d920c2217fc2ff13bd0b3eb1e85b70d7617a416787130ed21c5c570862f0c6e1b242d586270b5e1a7c1a0813911124cecb179131007a0fec185847301c201fc11995a10b5a2f0c5da85d1161144c631786270bd216dc34f86850c6e16b42d892f3046644c2979d2f30bd24c141a083110d761b2419f930726014cee2d685af09ea1072983c0e32c99222635d85e9059e1c5c31786270b6e1a7c1a081392c7a1c4c3b48685062216b42d8807700fa107c21d84372cb22224b26962f25e64c061179307260204bcb2d804326762f145e180d50ba217e299dc5b5038a30bc61680d52675596e5da85b517ad596631786270bd216dc34f86bb0c6e1b242d685b1067e44c610996312841447631b862708da435456f42ff871e44c2167c5b715ba17a4991835b17be1c341a4963d0c9a1b3c52489df071e3fcc45387eb11522c5c0ed8bc70b7a0bec17f82cf22392f7e31786270d350d0635d86c90b5a16c41a0888917bd4c069808b90acaf0bd49365655887e49cab29c6270e6516de2db835b15b6593c2db5651859a0e2c17d564f94922e14b1c85ab15a6277c0ed8bc90e162f2ab16d62d1491592e31381530e7158b60ed8bc897e3076c4ef45b7ac5a16dcb258acc962b2f2c5f8825f162959360c681c0ac97189c39985af0b561aec97c93a70c6e189c2368add1556155454d56498b5616b4b23c07700ea18422dbc5b70eca2b32b22c4cf274d16de2d5962d0e1217a436485b121b62b744f48ad313be1b3cb2283e10b6e214c4538ff30e5e29241c38306ac8b18dc3638627099a2aac2aa846d1535590e2d68ad6ac8310ec9f856398b5616b4b1c8ad2ac77) (ReplayFast.packedGroup 6 0x475c1928c2506562dcc0c387ad0f2e0adc5f482891656060c05742b7a3ae08945f04187a3ae0c94612832b16e608d484983110c5e18e45de931517d20a8c0c3816d044a08b461b8b9f178230e406d847f007630b4820923d18650806019862f0c721ea410091d7046a0cac1928bbd06222edc8498b73079e30945f49315054604840c38c3708fe30bc61680d7247a1dcc619822d178d08060198bd70086080415b8b7302422f4c1e78773185e034458886c90b5616c406b80d517d22e7c11f945102a604ec81643cf923630ba15bc2010f2604dc2d08c250cca0adc5f483cf0eae2c4446f8b2b032e0a2c060802302291d5e3c985a1184a199415b8be90fca107c03883cf047e04dc100836500922f5c02187d1006616ac2d894511782071410e944f03fa585c61c85d1185a10dc3ab48df8f2616846128665056e2fa43f2841f026e08045eb804300660314ae0816102361494619812d17e11f961e7823f026e01245ef807f02c206340cb8039173e2cac58889172b810f3e06e80e1165602b458842b78c5e18e415483cf054202dc46f8bd7043e199402187e500662b5c5cf8129056e1dca56bc1370402168461286390c5e0aa41e782a1032e046c46f8bd7043e010c01981c1161630cc0968ad70ee52c2e2b7862f0c6e589246fc0d7185d0f3e2d08c25079e030c06780d301922c445cf8b2b0112063406042b7855204dc02485ab0b5a107c46f8c39048645d4385807f0d0a00ec01c8b15056d0f3e5eb85a1184a04dc10080330c5e2e0c61c88df177204a40968b9f18660634386811b079e13c445146658b42309409b820117ae010c01982710cca2fa410f82751656065c08a80230182030c06d8b9f185e04a43b9891b885e4c143878c328ccb09c42d08c2504021e4c48d86650e9a30ea332c23f17ae00cc35d862f0e9e428c38586650e1a0b1461c8c33018604b45dc491b84e20f3c0b08b0b032e2e7c5958b89122e2cca2d0c20117ae246c2d0827316562fa406e82712945246e5eb87e512362fa410f8c2f01ae30ec15c8c118d161c2c61c4bf78316070248dc91b18752fc65e98772923708fc09b820117ae010c019870b0cca30e41b2870d04461d5e619812d0ee630bc36485ab0b6203540688b9f16225144815420197ae1f443de831112360c9c1008b831872088c3ab81fb038a2f869918bc08eaf309435d862f0eae018c31c86c904f20ec41d48b2b20f230bc4c4818b173e04a457ac0d5035908061938c2506221f4436386c90d8216bc57a805b025204b45cf8c332772063c99e8c2d004608045e3c70f187108069df85d11656080406d926095eb0c9c61283110fa200cc2d585b117a62bd461c8bc7038a2e9e5d38bc0978f49fc0ff8b2b0ba211fc6164af5978e0c9c61281370622010c3e8824326462f040e2927f03f62cac1388199018202240098b11083e2bd43b94bd384462e0c61c4bc7978e087410f8bc9978258bc5f44bc78186010c3b988df18721c3c6198ad7885e30ba48dc31117ae010c3d480330d761b245b98347024203a498a810709ae2f1c5f4821f179a30dc5e88ad702c2246c5e48b2b02d62e7a5e8c12101d2041c26b86bb0d921b042d6807b027e458c619923d18592b5e35d86c90d8216b403b80c322c62b5c3b9491b82c22f245cf80d30ee630bc23f891a97932f240e04bcd89ae16b42d784db09be30ccaec8c2c979316446198c2f085e55b25e3c23f178e2dbc5954bc782c205ac0c28b9f186e04ec07181c10b2630ea5dec23f0b5a16c410a921721260cac1448311184a2dcc595818326292ee602182230ee52ede021804117ae0cac5b94b838e1630ea5b6c18f02352c2e0c6818b184a16845954af581a230ba3e9c0af0fa61e5256bcc2f1237108c6164917818e03345958b11032e0a2c04480c3018119962d585ad083e237c3328c3891bf107c97a842711134cec616485f9866165461d46e585164c2a34cc6370c4e11b459a466584821a6430845ef825203d22f6c221062e07ea2d0c5ad0b6209c413c821917ad134648291f511950b3e0b58b1c83e3058c0b28b1a80c707c42688063073e0b3c50885a10c5e18e42d6902716960a7a2d0c5a109a222242d585ed16da2ef22f6c4d10bda16841ce45ed80c60e7c31c86c920f107c60f88063073e18e436485ec89a307c4031839f0c721b2426885ed874241e454144d19422018c1cf82cf0c5e18e42d684d1204e58bc14f44d189a21b2418545a189a21aec36485ab0b6217b42d0871321b60c2a2f6c5ed15ea0e6454145ed8b42018c0f883a1073e134431786390d9216ac508876328f657d22d0cb0b03e30b3c5344063859e29a442f8a110bde2f1c0f884d10d76247448c85a1122e1c54031913b057644922d0c5ad15ae1b942d58ad315ba1b3c326871d12360b3c46f962f05520e1c26886c90b421cbc45488a7162e1f7c42c866515b61a6489789df176e17b41858a4916da0b2c5c18bb90b7a2f145a0826511260d3407584bf01a21e025dbc4d10d9216ac5e4830b16d919962d68ad72c721992031c9170c4e44ec35d84d10e2616ac2d78063228e4e9c88e491789a21aec2d585ad2c4e1c4a46fc5ad0b6208cc10a45ef91be17bc0f883951491237e36484d10bde237c5e689171491237e6c988de922f134416786c9061618e431791550d8e1b242d685b10b5e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c7c31c81f181d24cac0f882ce8c73001442f845b038a2dd458d8b63084618e2595c9e924592c7e0e28b51000a018cb2084b9165e2ddc0b5937495db108c8644aa5884e43224f5c0fd13d31e749bb4917a0164c5244ac0eb0f0121de1218b668c73059441d45f989ba145224bc42f092a440428a4063800a1b1c2d585af2c8a0014031862f0c6e2dcc5954063800a00f40238b2b00c64224044962880c7001486a8b2b00ee27a448b8063038a17e48ae8b7d092e06a436486392cb61d8c42f815908b60e1ca518b6f112a0e74a7993110d8e133c53c931f10ee2d3c61484c315d921de98f86af1076309a31cc0770d8e1b243b58c4b058e44c407980230c5e18e4086887706560a7c06049178bf2001448b915d008e2cac03b803d16fa18bc36386390d9216c42d7875f13d602240178aa50e9a2c7c06082c7053e475c19580f2963f001448b89eb154a011c2d785b1007a022401786c70d9206640794aa58c5e18dc24249eb800a58a459549e9838a45740d486bb0b3227a45c1806293d345743b285ad13d22b5436384cf13d243542d689eb0aa22af24f5c5ad154927a60e281a90b32156c2fc915d21ae22c43ba89eb171200145be80472a821b1c3b484cf007a1b1c31c86c90b56189c2d885af07fe558c01789e9225241e41ca887701e527a62d589e9163e18f43688aa2963f1b241c38b1e971300145be95410d921cbc1c39129163f0c3489149eb838a06a42cc855b000a457486b88b5162e011c595807b0eca00f436386c90c4e16c42d78b1f1712558c01789eb01e606642b794f3023527ae3b48a470dae3fbc94789ea9713217c0024b1f8eca2c7a5c1c74d296d2df603e8b2a96e710d42444b6582ca2ed25a8c0d526352ce6019803516812b5e31786370182067424249178d8e16ac2678b3a838b001459c81c515ae245a58fc5ab15a12b5e58f80db007a18bc31b86c70b562b5c26793f1167658a45a893c909092c7e06d813d0b2a2c7c0e04b3f8112057258fc047007a18e42d885af16a22dcc89e802e961308641224917922e001256bc6c700f604f4b1641c5800a2ce456b8b1f0b5616bc0e293a70d8e2b8638484ce8bf31aec38b41c582ae2cfc0e2812b025a2e643868ba8838b011c2d785b1007a022401780e7167e2e945d685f917221b1c36485ab1612035c5cb85a1172607145b2827116fa22545c180f50f361e149338ae117452e0e59f8b9105d60be46218b9d289e1d8c1ce4b7d8d8e1b240794b65808e16bc2d8803d011200bc06c86c70d920304079862f0c6e16b40cc810f29c92c265d685f9172208a401a8ba508622c24864883d008e16bc2d8803d011200bc0738b3f16ca590425c878096cb2cfc2188ba90986146a584c6c70b5601140208ba316ca2b8621a8ae1167517e65d680470c6e189cad98b99045e2cfcb17885f006604ac23980d916fa2ea4b20843b174a2e5c06b9319175a10c401e85ad0a3e14c47f1807f174608c40228b090bf12df635d85130e2d2ce656b8b3917612de6b1b8c6496a316c42d7804701122de259cc00516a22ce25bcc02f16e71b1c364818b01e52d4642f813d2c8218bc31b86270b5a11cc295851f01be3f8c244939b09092ce6002915d16a2496c59c4b518d761c52595c6c72c592c4618b90ce961704846294ae1a676133a56bc005014e245e3178637122e122248dc78d0131245e31786370d8e16ac59d848b25ee133a46fc1212b55235e29d84df1899222609a964c90d318bc31b848890bf1b1c2d585af07fe0fec21d84ce8ff73194b1b8c548fcb2df43f284d909b62dd23f2cc4109be2de23eacc5d01311d5e31b862f09151c6e962814a8d3310dc99d4005800a2d42286c6bb0d8e0124026850c8ccb174453e42b786d229e204ec125062e17b41a987d50ff50016002809d17f208ac1138bc8800b02745fc812b000a2dcc074869901ea0adc3324699813a2fe42d585b105d60bd40f98bc08ccb03a40208c2f013a2fe409580330b5a16bc3cd87a10f4e432420f9305084630b420e84d7020e0c4418b886917ad001600287a1013a2fe409585ab0b6219945e08b8901d603d417581f28ccb00143d0809d17f24c245c44005856e00122d0c2330512424a002c033185e168404e8bf9025643240218bd7000a02745fc85ab0cca41845e082f511ad199636485ad05d60c2c9368311204d168620f842f0846222461943cf84be080604280cf0131061e3df87f90256089c9d9409d879e2fa40c38bd70066010c10f809d173e30bc100871b18661c3461d4201982230ea04ec3cf17d2080415b879d220a18dc3638627013a2c445c4964b09a611b486a8b3110be2b7a04ec0950b422b8404e45a18b5616c412f8ba6879f16843328b2b047e061c5eb82b700860f3c01985ab0b6251440708bc1043a1a6415f8b8904e2021c0a98b9f025205943bf879501511a662d885ab28a22f04332823f030e08043ce862f0c721b24605830d05f22e2407580f5025204845cf8b732c3a21dc15345ef81d617ba332c6990b432c4410082b7220a2e245709390856f30bc06580d116561a645884187879e30bc11a9093030e035c0658be905122caa0c3c18723ae0cac5b980e9024208d48498325184a2edc18880330c5e18e4864912b0f5a2f345de931517a230dc151816102da2e7c61d80db2791061e11a909304e2) (ReplayFast.packedGroup 6 0x22f61d488bc91a344d447048c5918a00f43ff84d3094e154c4a548c58ffe232449446718ce2583a45ec24d2bfd1a9e1c686a689a3005446844bf85962302238c6e111d100e683790d6802b11c489a88e3002a232c47088c50072244447386e12abd00e6465847111c601ac01c803d00de563c48284d1298e23ac25f83e304c609746578c950ec60b1a268c471226a238445e88e505a200541d288e3118a232caa986b70cce23d426890df1215231636a86d1120a563c48844d1802a19ac33384712b2a25a223dc6670d1d11c6471803b007a235423889052b1e173432f89110aaa23aa238c8cb03b611ec4888471097f238c01d803d11d60f8c77a876511fd11ee46581db0b66168c471801500da01ac0378071071e1cbc45488a711422c5c3f58fe509a23fbc2f484bf11c211ec91f88c4897f1b6438f86e105961df425f82fc91ef2e047f748e98496407a473d15b11c9237e02088de91c701b4035806f00e223fc3ff88ee91b714ac3b48710919f199c32386a4918b435c48348c398b23fba238c039007a198423848c18b46444a00ac0150ffe23fa45dc17f02ee3782442ccf902f63342264c6cb09a5006635e84d2802f38dc9048dd6802b24644428681002a4aa447f4015919e0e1444b88c3002a1b4447f946d117623dc47088e52a9a23d200ac8cf118601b403588c122a2005446188cf070a01b444b81150dd21c9c00c803d28da12dc00b88e311d2251c4ac81432a9a04046e484c91a71005e00a80172ca656448a148c1870a225c46186e90e4e005400b801911822314a3696532b2212dc8a148cf8ec223fa461c6e92a2122f61cb9156910b01c4036806f00d623ba3eac083018a1f54ae0447b8ab652bc45e807f08f6221449e855b295e1ffc4b24885917a01fc461888529ae23d42ae88f688f711ec442c8c30ab6405223dc8bd00fe230c23d888512420efc00c855b295e24fc498892d0aba2494ac680bf083a48fc10785e928960a7489a824704a20aa446d88cf1286239a49fc93f1185248649f8920928747d41c49138927f156ca4a4885917a01fc44288c288f7230c45e807f08f622162ad90b70c56541223dc8c3077e22f403f80190ab652bc23d841d1286252434180bf28320a8c154893f0aba253c4a991590cd622144ab493f8a9e24fa4a4c55b117a01fc461847b00321074ac64943803210742ad854f2b1a257223dc3bf0ab619f47ee820f08f642da461c8bd00fe230c45d49418eca1cca463c6fb05ae3c6a461c8c3117a231c03f48c9807200f423b48c7a9ba231c2b18ffd1285231e2ad94af1231230e45e807f0ab652bc47b89190ac222ea45ec55b295e0124023804d117a406c22988bf12be0efc463855f1292508c4b348bf8096011c31f8633054d22f6026804b008e01242ad86832036114ca0c82a7077e22f445f9423118522fe2ad804d00921584a11894c917b22f42b18561128122f645e855d117d217e21a91f0905f0b9ca3a47cd8f9a4c223e1c17d26511686508849b875627da15cc0a502ad07c602c8057108617da0e2c6e105a20dca0dac19705160302031c53b09be54e4082400583e21f0c0da885f000a31445f785a104563002002c85f03e2018c002822f045a2f92031c431084e20bc61f87bf009a126a002c7c3000a018c15c964109724d640e245a18b42011421181c5057204a400280632c8212e444a8b8e8b430ae400280632c8212e421d81c5188a4bdc99d85a090bf018c3868c550b5a001403196410a3e3f8c313870d0a5604fc31781f1036a1a7c42f863708e610ec01e8b79160e028c81d8be2836b018c38787c3000a018cb20843b0b5616b456b86110a3e086c11e8fe31632071415c8129000a018cb2084b9036a4d643de84230f3a232258cc2b917fa2f140c3882e95af07c4031862f0c4e1c2435048c985720014031964109722f0ca0b8bfa905f1f0c0e282b90fcf04a40da47c383e2071406a80d317d518e606981b489371e7c313800500c6217c31b8473038a0ae40949641097200f431792f70916022484480e701ed0ae600280632c8216b431c800510be116c0e281f1168a034c5a98b550846232424d88310f8620bc3f386270c6e11cc0d781b500b60ae41388b3d02ca059c58c8b4f01b2022456b48c983e2018c5a2868b16be1c245ad41f1800a217c31b862703e211ca31cc51f1fc51686631936d16fd0b3e901939083e316c42d59451000a018c42f845b2c8212e40e2803d0d8e1b240f880d516a22d545e28b8b008e0224ade935b21122ff43d187a501e60bd442881390aae14ec62784f1033248ec188811a83e3001442f845b038a07c45aa8b3d059e2c640b288c9038a059459942cf8b6216aca28800500c607c45a08b551672217c22d843b038a00f436386c9008e02242d095bd21122d0c5a380f300860874097933b16a6108ca5c41f181c200140319641097210ec0e2803d0c5e18dc36386c903e2011c04495bd2112039c079932b02724cec0b080c1090a58c4278811a83e303842d885ab28a200140319641097210ec0e2803d059e43d40f8863916362d8c0028063087618bc31b933b09112c6e0758165265518e60e28129000a018cb2084b908762c9c58e8b2f16462c6c113933b165a0114211889483e3001403196410972071407f81f0859f0714094800500c6590425c8049009a)) (q (ReplayFast.packedGroup 6 0xe944fa50b98bd60d02461c6eb0bfe568a38cc2cd06824a742f4880510061c6458b87eb0692230a856c07d00f214da2fdcd9f05ea3d922dac5b5085a17ea591cb232a3d42ae369838b2bc542a622b8459005d428616d81eea13f15cc2cd48db8ed214ac46d9185099e00541b193fea12f0d6c3894c4388ae310a84ac6cd099a0f8400250938b0222ba5f4cbe9099d423e0398364a11717ac8fa508985ce0dfa839c66d2a5541c636c82cd0d6d418611e82430615415e15e80b720832ce43504b53876a2d4a5f4c39517d140f616688c09de7083c779503baaf6133a5d8cbb10aa215545475033860a07b2816c3d907f9407e0759656a03703a498b46498062033c86441b3862a06cc8838b9688bb192442c845d0c45405606893908fab05f43ea50138eb22c0a805d5f113e60e944fb478fa72e118c3c7500981da05dc0a55007952e0ab44ff4fff8eca45f27f8c5ab0d991f4e10f87d29fc306548724fab818a53845bc4fa783462c040d04ef38cf6510420b80bf077e0a9c129824f185200bc08694d29bcf0ea490544e18a2613826f0c2052171375e33595fa9b2702340524c398df219eca739621041a30e42578455233530e637c867b29ce30e246dc52b249e236a2edc5db204d325622492d701ba318e7f1848898bf0ab4a474c5d8e42569a62dc3172669193638484d48b7b19342de4c598a561d84629c6e90e2931461c387dc989b158c08090a11899313eab99420989b158c81045bd8d9e16f2625c02d039611a41fd47af82f2049418a8b970f5e40da624c0ed02f205225bec27716f9311e18b920e91ff04dc0c688fe988b446c1004015802a585a621c01529f1310600a9444987f00549e84c3b802a402261cc015242130de00a95c898670054acb4c2f802a4752616c01529050fb600a83ec915f00544574c29802a532a613c015255d309600a9006983b00548b04c11802a538a605c0151ffd2ff600a946697f70054a344bf9802a500a5f8c01528152fbe00a93f297d700548d04be9802a467a2a6c0150a9912be00a84ae97cb00548694be3802a457a5f0c0151de52f7e00a912497b7005487d4881802a22025ebc01521d52f4e00a8fe097a300548474bcd802a427a5e4c01521152f1e00a90ac978b00548444bc3802a42a25e0c01520752ef600a9040976f0054819402f802a00ba03fc01500fd0e5e5db8467072d2ede64c846119292ec654f8bad8aa62a2a5d4ccab04be3bc25d3c6c72aea00125d2c7272a6d2e8e2d186d7059622425cfc6c70d7a1b0caa84b9da0e655825ccd071030605c46f24b97824a040a5c9c12709ba125a5c8c6ed2b752bb60228aec971f1c848cb409d8442027243ec71d10f9211e38e884686e71b7c1b94879805221e24aec04512b92e2e39591a689370ec424d4b8581b62e125c4c44925fd2e0e2af91ba95d74a9457540f5824203d25c0c0eb262d2dfe21093a891d7115447541b581ba06d210ec21d27ad2df6063940e96f30314ae04b7785c653fa5bac161293d2dce322947296df109c93147838dba1e0a5b2c67528012d8e9f8903c90c71b5c4314b5f802a10fc12090fa91934d54887893c81eb03a407a400788c6001c3c5809b000600344644aed81aa2bb25aacb551d763b440c48cfc96ab2d547d381711a692d560ba81731a492d4e00a95992c3e4adc80890ac96a30d1c19f80f128e12d3e00a92be968f16345a2c45327152d0e1cc93fa9683129428f84ce967b019400d80a4967318943158488965f05c40c18ddc965b45f43849176964f442424391dd24992c8e00283e12a852c7e241847d0c812c7627891b89637442c28c4b1981b640a2583c1372662487c08a811b0a0649ea56bc01520c642f24b2c2d712c9261e32d92c892d30984100496789be44824b2c6fb2585257621388f48edf010c3b781fc92b310ec59d939f07aa002c27a860b0cbe42549f14957818e2c6a4a9c0c716c9253e3cb882101560034202494b81d24cfa4a4c3d308420f9a4a3c03101a21dea4a1c18f20ad24fe1e984c726e524f60b981ac92630d745d0492daa7e1632494c6ef0e2d249625286ed1891248600a86bd0e224ffc121919c923302fc34183b922f1244621484311f55242e1c4824b059a076c36b86511152229c4508b170fbe1fac80c8fef04ce289cb2882fd06e210b4115812b1129241e4d78987074a262a482c1372b7d23fe19395be91eb00d490248ef824e0412475c253017a024a474c01500fe43d4120871291cf195c30385c891cb0054024912c91c7032c05748e1862a4c523bcc24b0ef2450246ac01506124a4c36590d2919300dc231842922fd13462688750802b0054464891891a31ba485548cb8742516a464c8ff10cf1ba43ffc761212d098e79d8ca104c63b8a268cff1078d01c612f8eea80df1d44312873280db1b5c8f0406b8eb221fa01ec3210d9a0c0485f403b8cea15a4959401589a200ec46488ff2b1e2414485801500d601bc162806d007a01c43ff944d0eca23bc47583e31e8a0ab446547dd8eca1cda1cbc4651e7d00ee3ee891100760e1cad2403b8ec6232c268866f00762354ad2839711ca554c468403bab1e2414465803b03b63bc4433839911c9219e32c84d11196092433783a9253a238440286dd0fc6219c48348e1859a2f6a464c7dd1221231617a8d888fbb232447588c50fb9) (ReplayFast.packedGroup 6 0x412c97092c7201e0fd4620811a820f04d40259293061e045408c8231204e4a5c0dc955d082601fa007cba1020e2e840078f1309723634916879b221a0bac6008f6518063df4ad783cb0e9a3de472f92530bd9300e0c88e5f269e3472007c4b91742003c91687a30ffa04941548d0105d60d522f6c17b0a76265a139c595099d003e2f68d7717420aa468082eb04e6003c6cf45ed9742041e07f82d70dde0d0a007c317024a0bac1a787f50f0a1e9cad7800f0bda36fc3a681071b7517b60768d54820f049408384db14c616546db400f862e04941e583c902c209c4081800f0bd909ce18b812504e60d3a600c319241e05e472f42738fea1e1413985ed001e1ebc6aa4ba1ab5e30046c68d47180630046a38b5d16b60b5c7868ba0980704d46bb8b5d16b60aa48bb8ccb04ea300c6cf818d0236045477a83ca98070e7c189829d13e5300660183112b5e0aa417584b91f6e38247898c0104e60e7c8bb8d1d053a03244fb83a31cbe03ac9949179a45e03ea8bbc13501b6062c0e08777023545868058a109f6f0aa46808fb385d612e47b9c12b1edb48ac07e4ef58de60b749614c0385523404ad782eb09723bd47758c019802300c7b28e09026a06347868f158796046c08a86f324f53c360c689650672449277ac2a91a020bac25c839f1dd6382478982731dea3c3437a82d7067d3c3609a8c03180227cc14e818b2b7d3c1e3c5879f01f53bd63428135073e3bd41cd92931682490408c4ef5873e3bd43b58f7c9deb04d43bb81bb2482046a775c12b24d603f252acd6111be378a526ca4d14a939be020803311be1dc425c87a70a6e135c4454e1d911648349164e1b827a4e62705c093005d18c639386310c521c943b587090d3d37c622d84b9273d371e44587a916161ed41c5814c9b4f10a49db4d798e4e1ca42c6478f88520f4c3c74d6da8b249e45bf4d27a21a4e02680cd011a4e08b410f8f129a4f340478382231e613406110822f04563c3266fcf15043e3cca66bc4fd173d334607e8cbda4922522657c139187d329e11794f085130a2411982108723537c1b487a310160e42646d1c1005d31ae7978f730d163de2626c6df18992ea66e38e3702d6339a45dc8bb02fa059c0bc8cd09177005c0b2816319ad1f4e13a87d2910b221445d816302d2337a442cba9117622125d4cce31b82061471e4b95824604846ac49c5a0524bcc0e0496fabaa02621e7c1771a2234041e78c6a8eb7387c7038d431c3631f46e5812b08ce4d023a7c17712950a964b7846508c232ba038c8670eb21ba4392807102761d6c399917d0e6e1894313862b0c5a19840a9874f0ea227145ca8b07170a0704049959100ee01d403280c326ca07d41b286cd0622225c1928aeb03aa12bc5e39113054a2734a1290071942346472d93cf1c090a96152896f9f66119c65c42a592de118415249c58e9e06543a842a59a4e39bc6d38e1d025a0a924b7ccbd08c63eda038c0710eb21ba438a813d0e6645f4312866110be1d3c3a881950382036c59c40718eb21ba403787590dd21c5409e873322fa1cdc31286610e9e06547f081c102a60e6c03a81f500e23ecc65c8f011b6a50947bb82f508ce2712038c75922fa1ccc3748715027a18943a78195038201d439b839b03ea036c06187250e26189c94381531fc219845d4896f00e2363c653825f1ada37c46bc8c8c994f1d640388d8f1b123d14705812b194d382e3ac80710e6619846bc825f05ea0e5c51b4d79898e3bd2038c0711e6525be4eb896f1af23ccc7758f6d1c1608942638c8c9af335e46c7c22704563b8a4b7cccd1aae3524232817712dd35e62ef812b1af2363c8b08d27279e39ba8b0c42907c63f7a6c7c4c71c3935e66468e1d194f10a40034c8d91be48b421487a11a4e1e349f04ba9990231e46508ca7195e08ac21484c711bd098e1318c8d17512bee6c78ccd1aae35246bc812515f5457e33f85852bd945761f5802e8b970fbc2e5515b8d7e1c4c304860b00fd45662ba91ca8d570e3412586530d560daa8abc5ad0df24a7a0e2c14303891a9e12586a6a2a3194cb00484b84960e3495a400d8aae213c42588150f660f94006814aa28f072c0f651438d9613328a0c22f006604ac921513b932a26842ae8996a273008c08680c0a26b4f2c93c8406842b04e411a832b187e085483594390bc144be019921ca25b170ca049356a253170c8255125a4f64b0288ec4dd01d220e2889c13d0a6d442e2bb90d38a561662490c921099d22ee0b288ba9e073394719816b1b851b8e2d182cd0e461b8ca4b908a915b1a0cad447ed859a1fb23bec2cd0efa22b277cc02521a526ae0e882149307260c4c58971068226aa745c42f0a35340e06e807e960b2c1463a80cf1b012c1606880d718e12bee18b82a4935f37c46818e8b1c8e3be49928f02934f269c4d78afb0abe2c12883c5c3254d43ee36e86b0a1eb112433d8488a1d70124025833c84b3074c12c90d380460ba2574c5eb15d1431e33d88c295ef012c11b807e94a307340f94a4d94a2157452649a7934e2bdc4d449a78ac2269a38cc3890e3142f60c98b3893f308bc09790c706a9227e168824b113d16e636a85b8920f241c1d589f88fdb01b43f68fee8a171bb42854a219cb639ec3458e8293f329bc1d18a8693eb27d45438a6f074228824fac9f513f20eb452c49f58752))) (q (q (ReplayFast.packedGroup 6 0x3b4c00782eb18ca1a2c6da85ef0f3a1ef406987e698cb36fc76982a914420bac2f7879d0f7a3194069948102c2058c0b48c671c622c1c7eb4c31917633ac601c16b1b9520fe6a18d531b4601040918163107d2ffe6a18d5317fe36c2600cd471b7635545ffc12302c614ec0d694d50f752ed639389e50e9249ea209c4130e1a003a5d0c23b0619104e209822d0d16003c25c84cf02b212ac252830506b60d8c08c8bb5174237748268ec701d2237c88e883901923b0426d8cf708fe3b225d0c159060a0d8c08c868b17fe2ed2209c00f05d612e426781590956129418294f306c604645d08aa50f4a2104209904d1d9e1fe428d4ba1974236cc6b08d471b6e35ac3fb842f008200d4112906497ff0bac2094bb59aa635746d78d690fee350c069933702c64f0a5adc13716b5205602588149743034c06b8eca96bb0d6c08c4b5b865604625abc0fd01ea04b4715491b9902246c6584aa581fa03d40968e2893f3225c8dc49eb86c201fa4b7c03f19b52596094937d01f9246e21388de87b70f6c26948d593ae0ab4504483f806e4f0240acbf1005e072418647f9825a04846ef47f7824604c46a243e98866109c6d542739aae35246dc8dad264a3332137d24f0e2102a639392a1277a046204cc25f13ad003e054800f0d160bac25c8685174e09cc7bb8bff1b16061c1f487f70736054c3b58ca31cba1ba406780eb010a03ec3d0878d01324d9c12f8f6904de3b9a3fbc00f0d1602a43fb80c30192033c68d8ca3008e2cfc46a80a48fef02a4007868b045a0fa40ae83090d96134c16b86bf061e4a4c0c3813d1b1600cc17584b901be39740758b41069e03ec70387a102421f0c7b78c3f04624d7a3e1c045154914b64ea82ad140d104e09480fd20b618e2139cba70152003c34582a909721ddc7bb8bff1b160fa40dd82730b2a164c35e8f7118d644947038e5d09b646f21f4c00f0d1602a46c582eb09723a9c8b483e5825227aa1e2c12d086603f489787a10006246a15ac68b055232e47cb8969144109be265953284c310b446f4187a49e1c5a054c4b901520bac007822d1ee5045633f8d928153061c05482b313a902a60548187174e003c34584b90d0a09841cd81531b6a31d46a9876b010a1ba438b852f1682045436584a909960c2c6d1842d08ce4d9c3c5881507ca0fa41e985b31b52412c9f141158dd2354c5ab82eb254254cc3668d6905ba097c1a78d43022a2d743a68db084c302a40c3800f0d161a146da815d06121b2c267813d2076134c16b86bf061e4a4c17580df1aa607040b082610ed60d3c6a180ed2626045418b83c5252e35c2130d4c727f650fa054c0a9001e1a2c6ae41878152003c34582eb097209840c38dae84c308b4219883e830f35742ca8db4822b354c2098d9a815302a40074107974e1dac37487170a622d04393937e8153034c17589f8801f003c0548ea901a612e46c6812905d627aa054c0a9024a08ac00782eb0972041c6b0922b2459041e092822b0c72474c3df40a984560bac25c8f73001e0454054822b2b5e0bac6a38d6101a604bc15a81871aee35541308d9f0972041a130c12f0a5a09ba083c26101a629e431c810713321ef422d81431026155a15ac6cb05ba0b5c15a84ce830f003c08a80a9030e0c2a296c7f902ce4b9a0c3d04b21e2358409780d30456041e48088fd1522445c2488db281530bac3bb80a90d960b7418184cf020e0b5c296812b0232378c6f781870c71041e1158d471ac2034caf5831102720462054c1072b5e02a4185410784560bac25c87c302563bac07e83110f361e7488687bd0c72378c74883131d7238fc3d78197020e1fda3d7c7770f5d1fde0b08197282633ea3e1c77704560bac6bb8d471ac2034c09795eb06220c4c6cf8d5504c21ebe5cf91b9099d09860698161032e098466540a98eee08ac17584b9209643c43d7812b1dd603f4188879b0f3a409c94b910d0f7a09c431c8de31c7e055c59a8cfb01921f0c04380a91d7205845cf8ba08f5f08ac6b080d3025e57ac188929704e2055c6aa8b3512a6332a1a7c717056b14c428f811884c309d45da4115801e0562083c0c919f5003e17584b9001e04546c6810702a6329472f80cf01d603ec3d0878d272211947ba41079b1a012c25c8309061e3d7c35f86cb05ae41a41189027020e1f542f08e09194a0984067896f0102105c5f8411585d612e408a82b506220b5c1848153024a08ac775834f18ee35543fb80cf010a441404d84651b650ad625c81152b5e003c4b2839b02a60bac3d78b5b05692e8681783ca856b04941158c77056a35525aec0ed24950ad60768085019e00c4020804b056a0ab412f8d6b04624a5c14b8ccb02ee2de43ca87930efe44143da841f013640246208553133d0ad604280cf056a09c41e38161032a30c46dd47af8f5e2d6e91687a30ffa0494115835492cb003c0258309061e1b2c118815d0fab40ec3ea47af9b3e3554209c0ed0f5d0456115800f05d612e408a831105ae0c240a98eeb174e2d746a38c7712ca0cec89281610316332c9c28db2822b08acad78413022917b663f82011b99104e25c84130bd91f569d684ce8bdb2d6c5ae8d47026a063478a41158456003c7d98114882704ac1758f6c822b012c1548b5d1a8e367c09a9177199609dc083815318ee35543ea825f1ad608c481392970606) (ReplayFast.packedGroup 6 0x3c9ff84ce801f002438580090e12003a0e3c63f22a902762df8662801f071c1cd80090bd20ad4181800f03f6170c26a400f838e0ad4181825f0e4e002462c86fd212a0e6c007809c812317040f48091005d0a66340872700960724825802f0bfe17041298299204e0f04151409d8d0209c4363823d0e4e17a415482eb09721a1426a843d0b8644b482581ef0c2249cc22d81c30396173c150829f2a2202dc23f83c119ae4dc408f809d13ae2ecc4f3409d85620acc04e82b701fa1e6c3d087a30f0a1e343fe81fd06aa392c80a8c8e856f0d5c0fe82b686af1f443c291050fea0d5463993911aa10ade69e8d731a9a35d42178c80813b027407e879b0f461e143fe81fd06aa3c4204ecd8b1a8602746b842b5a1660c2a13ac1290ff109be6618d4b02d634e2048c25301220a8212fc1c7073656bc00485e905521a143b58777249e133c26a86cb095610f418590610b86412c0f78611039607ec33e82a124e60a7c23f880716021664960834283f71a140fd400f80121c2c007425d819233da10ac2dd0d9602845f2400f8012071c1cd8ba7001e2b84361864d0403418418585e90d0a170c21e81ef0c22312c33e81fba2ca2ecc46a400f801e00220f1cd5d01a62ffa0e3c0090612003e3658ae080130aa417584b9001e002451081c703c61a2c6da8cb901d6033c07d87a10f1a0ad45d783052849078e1758cbf1b7e033c07580fb0f421e345d7896904be3c141828f9c838f0aa40048a21001e104c09d82eb0972054c06f81c70d1608b46da8f97006603ac07d87a10f96078c713812103f6080411d8c3f1f861f0c06482b3072234c47d28047170a14a49d642019f2e36d418682151e0107ee004826e83c70bac25c81c70d1600246da82a9144203ac07d87a10f96104c0a98f9718ae2e9c06f800f0092078c0fd823b11fe32bc3ea91d91f4a3f0c35e943706d23c9c2f2866483f73e5c6da830d0c2a080478041e398ae2e9c09d84cf249e135436584ab094a250c9608b5b03164d7c24341c78826037c0a982a900122884007813b05d612e46df80eb01f61e843e58817038e078c7e980d71c62097411d8c3f1f96108c49f88df1f76087c21d81fa84bb3e746df830d1e0a0856365825d182e40ec0fdcbc11e4d078e0e382eb097200246df82a9144203ac07d87a1102e1f2c20980df02a6003c09d804903c607ec10a823b275a32bc21d8fcb127e3eea10acf9d1b7e0c3430a8f0504030b6c12e8c17042a3c9a0fdc41f084610a44728bc11f963eec11d835709ea4d7c30a943883c700247e941c785d612e40048dbf0552288407580fb0f4a210420980df02a6003c09d84cf09aa1b2c186823b1946071c7e98fd51f9638c4096842f0bf1071e007841302a6133c365830d0476002425284ab09aa0bac25c8dbf0552288407580fb0f361e1406f813b11ca04649608b5b07ea0c440c58f27175634dc10f8275038607ea004c2b70402104c00782eb097205741cd830525f6129c3f3870d02ba1a1c116868b07260f140e384330be632cc0048efa838f48b43d087cb024201041c388df0c920acc6428c8913ba274c0f181c70a7a211a1e2c041045a0aa45828d5318ea36bc6b480310866049c12f8c44872708b46a18c7d1bda033c12f83c4856f003c3868413174e1a140078b5d01be054c100822d0d1604ec17584b9099e135436186cb061a08ec651839312960fa40198121245a1e842f68f911cea3ef43e180c905660e4469682b71f4117b691687a5108203a4090822d0866237c06485ed2052447441c8d2909b6064c7df45ed8b26145426e84db1f7d0fa60a980df099e1b2c186823b129604ec26a8ca3094a12e46a98daf07d236a42f684dd1015252ea6393fb014a00940f7480b9b521dac1ad950b204e2ac42e88d708bdb164c6408db08727003c209813b01be13540a984cf0d960c3411d8ca30d862e9c116868b05d61a146a18dcb1c1e388470f8033025a10cc59880450f461e743b9880b01920acc1c9839119ba1cb470a82b7808e06449a391dd07ea0fc43318d9284030adc6328413001e0bac25c815d060a4bec3f3870d01ae252c55287a10f1a17b463388df044a0ac472282011915319e21784911976405473e45ed8bda31fc12f8dee9297035c63b8d471ad636dc2328041044a097c093842f1fbd1f9e09d87e6856f003c386800f0826319415b8b5d01be054c06b813b05d612e4267924f09aa2a94365879b061a1e9c11d8ca3194a32c402f821f1296319c792494b999640a40b0931512960c4478f90690bc2409a665c0e90b2620e426e84db1f8d32c6074804111be4d242118fc4994b12e455287a5108238a40968e8a9947013421a807e856f2d7406f8153097236546a382b70e1a36da15bcd55085e32046dd8593205206546cf91d9056d3206076817b2605319600782eb097239e46d980eb01f61e843c68c65196e033c4b48baf1f2a097c1828efe98cb0bac25c8db31cf203ac07d87a51082104c00781531f2a2d74712812118ca016406482b3072234bc7d18b850b2a164c7e693a31f9d3196007841316ba38940a980df02761c346d984b9099e493c26a8fcd0d9612941868c6511be087c7908c67978207241fa8baa98cb107c2128bc126be3f025aec70d0276133c3f3c4ab094a2d721e2ce21078a31f22f7c4911521104e20982a91442)) (q (ReplayFast.packedGroup 6 0xa065a0868500122e9c085853109960a7416e82d7023207ec16d86c5087e024430887030e120e6cad782eb0cfa0adc03f82810522439c2df86630f92217c2f24291879658f44c28f3c8503184433e8161054a0fac1ea83d70cc649cc320828105223ccc6c48e051e7a0c54907429d8e124a0c1858bf3287a17b2048c10b0e061c245a080090d0a17fc3058091058216cc21f8ba705d612e45f98f331b1204ac07e87a10f96205c14e84d31e8a1b2c4a491631e990a765f985b305d6132c2e1923528aa3b8c4d58201a65e3c3a048c60b0bfe16cc08587030a6214ac384843f16822e9c00482eb09721a1410084d30d861b2c25484ab094e458c18581e906aa43fc44b94050d024d848138157287a024472d8ea31c0a058c14e43558d0a0a944d3858d1ef636f47e48fb902563342152c161053a00bc2fc807e853b01240258065058e3ccc6c48f0f188e3812100c10b0a621c245a0800909720fbc2e1913306160b7408c860b05d61a14100804700ca0b1c059420197e217e48ad410b83f60e6c1c395af168217a45d380090d0a133c26a924f0e2a1b0c36584a907c210f4830830b03ae170c9ab90db2096184400f81cb02163104892834302821dac33c85e7207e190c100829d15a216ec43288530fc2221c347861b0cd2099c4df429d8826275c53d824b04ce1f844468c5f1411080634281d728f60e7c1008a81053a1a3c30d8ad10b76217443290190fc20dac13382d113910a7644388530b762b42139ce4d1caa39246a78e531b86320c021822101d256c2100c41313ae2a1412582670fb61f7c80c88a90d5505060de81bf00fd042e26786cb061613542e190db039610f483086850c2212a49ab86c3249e1c540fd839b174e042c3b586790401042e26786cb061613542e190db003e10f483084a926ae042c03f80a302ad042e5d395af09aa133c36184a90d960c2c9ab85c3209610f483086850c22436c0e5827318b2050414e924102160f3214ec14122161eba14ccd7d1d2a255c68542738cfa0806234815683f70c3c18486cb05b6134c2e190da816734647518d891c0a031c0b58964813b3d346c48e5b1c0a4dbc7ad400f9a323a8c6c489571cb5002604e81fb00121c3c00784d5087a02cc1c98921037e14b2059c1fb06b6002438784cf06c6027426a925b087a12a436592910e0a090c007959105521a140578aeb26ae17fc18683950166071e5658a910aa62ae2072d58507d102ce15481bb037e408c14e8867079502be26a843d099e12ac1fb86110cfa0adc9a3925d0542082c5e48093178d02760fd8009015e1c141ad800f01660e542688157001e02bc00481fb0532129438783630d861b1c26a80b30d020c141ad84ab0232564417584b90d0a0804575809d166a16cc2ff8d93011a3f8c0328bc7038626bc11281e10f961e845ab82731ac502ce0fd80090e1e135414c86c70d961b0c1b182430d0a0d54059839310ed02be15280af0a5902ce0af830d014644b2057c00f03f60a94004870f053213541b184a50d8e1b2c36192910e0a090c154868506aa0c1405780b31fc61a0c2f995c3038e21da059c43d0d960adca5a807f178e02cc07240af8d861b2c363870f09aa0d54182827106b612ac1b184a502324a44ac882eb09720804575809d166a16cc2ff8fe3090e1a0c4d7858d1b260234112816100ca030c5e381c303c21f143e5910d0f4202bc5ab8ccc840310f41fb846b040245d21aac43d02be0c342e19175175619f462542a5801207ec387800f0b3d0a660fd80090e1e133a12fc4232239080636594b506a907ee007800909721a1412f843f04021b0c36586bd0d8e12a425584a5094e132c185830920c214ac0fd815305320a9423b85c085330aa41758357138a019406d83910d020a64150809124350d5e4818c4083f7097c29882010d960024830830b087e003cac885e906ae0e4c03f81fb03d22f1c2fcc09f02ad0d5e10086cb0616097c00482a90d0a055c2fc8065013e03641ab45f98a5614c4830843f120601fa1abcbc7039607a40e482a10cfa591a1aac6c70d7a1b0c33e82b7178e02340ab420184be14ac296825f00121c0c007852b06ae080426981530d0a0d544e2807500ca036c2f688eb17f255645f845ed861617b489684f98c5218ec239435584be00240078201027a10fc0dc835488271cbc36784f886ab2bdc89f8355032206543418c33090e122c30293a486ab0aa4a96420184be56bc007800905d612e434282010e06104c2f682d706aa134633f84d086ab447c1e4900b1ece0d546d045c1a00e2732100c00f04021a04342800904be12e41759591082617b43648703087e134c2df809d02ae170459a83d507ae5082100c4b905d6003c100825f0a5644fc5a283908be702dc07245bf8b7e055a2f6c703087e418491b8ff10c210806100815687d354b458094208403134c5d3800904be10fc007959105d612e43428531227e1c0c209820105ba0b5c08c83e90b7e02743418d930b8201d41ea83ef07ae17969e292728b83364c046806517e116fe94a821500ce0adc308441396c20d5460243e9aaaa067c1e2c21516690e4e46982ad11990e462c689a71ef60d546de435784be1a14004830f047a10fc1ab830900120c3c11e82db0bfe07ba1abd3ab0c210d561158f72856f19f4a7342b59cf63b340b18e2684bf) (q (ReplayFast.packedGroup 6 0x4f84018812522350c0e10d82eb0972086407580fb0f361e84886878d054a0b749c084651a210b769ef90151a210a966348c9f193231ec06585c08433339472c8dc31ca6320c06285c0840301e403a808b03821a14a8882c083cb04ac152401f818a0344675401b8116037c0a981cb003e531c4a580a5061a006c36587d4803f072c04580df02a602440f281bd0402133c26a86cb003d080604581bd0d0a575c06f8009013b12e42ca85910a5230fc03f804901390796342808b0396575c06f81530122002417584b903ca28846c480eb01f61e6c8868215099e1b2c18482012051085609e81c1040305840f7cf5528b234620f2c0df02a61dac37481e5099e135438b86cb0276007e00983f507e250bc5d5401380fe004c00f80a521e22eaa0f2c0df027a1c342979347061e004c00f80a521e207ba0e5c08b01be054c048800905d612e403e806706aa1b2c10a84d3287e16cc0f5830f046a08fc97d8a211b1203ac07d87a10f960802057c39b0216019c5d3876b0e1a18c405786cb05ba0b5c16d830317ca2fc426982450b960f5c1ea86632a16086434091948217019c5d382c104720d5c36286cb05ba2f945f884d30b960f5c331828e81670d5c35f88e8813f16fc67b408b82ae079404f808b03960d5c59a845b0216024400482eb09721a140598a211b1203ac07d879f1d463d747aa843124c902ce1ab80b302b118567198e9f053b14ec2ab41e5813e022c0e58b350112019c14e81e506c20c2a14ecbc709a603cc8ae40af86ae019c38686310dfe0c2c36681e5178d022e04f81590216022c057800909721a1400780b38a5602a61cd8079174e1dac3188b41277a02a408c8bb50d9644cc1188930815f12e4004808b015e0bac05940af821614ac004808b03f6027c0ac839507360e1c04a821b02160244342876b0e1a544c0578d871b02353c6ac8cc71a7e1a240b18391266a254c4c5877912e102bea8981fb05d612e42f2829d0e9a02bc4b2408b813e01f4085807900ea019c1ab86bf011623a2308ce4119fa05dc6f2408b813e08cc03a806706ae0854052808b0d0a0b04048823900fa1b2c269943f0b9218941538159073618443b5874d2af11846048809f06ae1b2c11c807500fa134c0338215287e1724312810b0b1e55e204fc09f02ad17e67a987c31e8d17ce90193e08bdb1bbc84b45e59d363a846e885c18862237a2dfcb2f1d690fde6538794872304bc0918d40813f02441fb8b3508b60364342800902160e4404f8861144216fc1b58c3f08763a8c6c48f4d1e8a04a49a045bf897204e47aa8ea31b1238142ddc0d509a3058c9ba43f78d0a00240858391013e21841e2c4b9001d027e4308ba702b20e6c3b58b410a6214bc1b5809f2a260f1414ec29d13310f16298852f06d62e9c5a0809f2a261d341fb409f8e4e14bc2988049277a2ed4054807f023212a404f92412266072401743918a56042a1b5c04701b201fa14ec8851e050a666a78d81198e47446c242818e4e046c08b8bb50dea418a0fdcb37164a34420e5c0470789042e048800905d61a14267924f0956129438b871129e60d841b1811902b20e6c1ca830502161dac0ab834909aa12e4a2783912a26072c14c83f70e9a0f1c13881fb209a3a746e88e33190240c20fdc29d03f6259414095b906d50fde0578998853334fc0208b9507ed042e927871706c20d8c0ac8305072a133c25284ab29e6046417591df0216055c26a84b905320e4602380d9166a0fc403f429983960e441e580af03f60a0414c8041172a0fdc9078989074a26821fbcd831b0235942198b25006a0fa61149064872315dc2cc420184023b8a148cd8118e21194148436b81aa34421abc239047e0c2a1aacba106110a9607e895d0f410a76a508b748523360c6c08b051a7e2e4c6bf42819a7e37444ab8cd483f738cc6a78e531b862c949ba41cb9d42361c68b89571cb102be45d8f028123002434280910e16090c1ad83630e0a1c3c26a81cb24b6575c5a084cf0956046426a843d25220bac25c8d191eb236247028b57025a03a43cd87a5221a1e9c3d98841015e07ec72d808702ee402499f81490a763d341b38f5b009a3104268858c83f706fc28d8bb7084a3d32057d5d71a32133c25486cb09aa09c405793572056328472d817716f1072e04884b905d6002438583630e1e2d041ad84cf095604640e58f591d4636240988b570f4a21047458f5483971a14048810ba89e055a048cb4100120bac25c81fb02161c2429585310e0602440e582dd05ae0c0c08c828100ea08dc12089c51e1e3ccc6c48e0502c2311a140c6852bae3ccc6c48d8f1ee5072e0fd809102a6042c38185310e122e9c00482eb0d0a4184aeb84b917e63ccc6c48ca11cb648d409580851e8a03f423393410f423d343c69619187d024608585310e122d0400482eb0972024410d823720c2090416e82d71e663a8c6c48f0f023204bc07e8e050f460c5c91c40918122042c384800905d612e4342828109a61b2c185904b03960b047998d891e1e08847b941cb821614c421f80910502134c365830b21b6007c03f81cb20961a14308867d016e0a84a1e81568503042c21f80910d0a18442e785310e1207ec5a08ba700120bac25c84cb053a0b7416b82db06060464140821105823c3c7998ea31b123b8c7028221208604bc07e879d0fa1) (ReplayFast.packedGroup 6 0x190e17a8f728c37109c73745f9a08a237c6ee45f3808600fc66945c195d22b9a248c78b27c10fd601b80d50852445a1f4c04b046601fa1ebc75907ae0024342815907d2055a1f8d0450862108c9af8ec287d32e9c39382c1166a0e743408285224e11a426443d780121a140ab875902b20b04430839d0d0208cc12883bb054d0f3e06d813517ed0d5e6ac8d4f02c634fa1aace9b1ca6058c6ff4303860639440c18dc286a3346472d81771c090c0e0be81771bf50b766348c7b02ee320a0f2d3811666320a02bc057013a0792148cea302c63812139cb991a4a3aec0b58e1884df18b412794288117022c137426182f2238212fcd591d1a3a8411185e483d7366c0b68d42813f30c404f41cb81064d520decdd91d4a311c7474187825604a40908dd2821710a41f340919b023d4c79f8f2b012237fa07ec10b1b0103ee0238d02816700cc21888df177237ca057c04b00fd02b67a9842d1e7d024611782608117022c0b281631981022e69d81771989006e45d8ba902e205b466740138ed61ba4a874009812202bc9278711015e133c25284ab09521b2c361924f09aa02cc045801b01b6011c0488ba700120bac25c8187037a06ec2c991250026072c03f8ca3083e0fd40568b3f1756030440a81c304e203ec07e8d831a7e361c6b78d7f09ba2dba07ec0fd0f361e843d28785108207ac12f8f531e8e499c784425f905a119424a41eb80aa034428d8f4e81f731c464d8c7b223a325a056c2eb015a0d5c07d80fd0f421e34139830503d64e44232825e84e70bac07e87a10f1a0c2c8258d0104e6237c16e939083972e9c26786c3249e12940dd912509521b2c26a809100120bac25c821b015a0d5c07e87a10f1a072c11a823b26be03ec0f5939105220b762328dfe83d7390c72c8dc3266e39520e5c2eb01fa1e843c6807d061608c40f5935f04e60fec07d93cc802702bc26786cb09aa022c00d80db0122054c59a81cb07e2004a0c3c0af249e1354045801b01b6011c0488685030e04ec8148b8506c201fc1f88b3502ba0e6ca87876a84bf3d4c76e8dff266e3d3a07dc0d104be394a057c08b0036036c023813d015e14bc03f40af8166022c00481cb015e16546508009012202cc6c482eb0972288407580fb037f1e843c681be852300cc09088df092217e212fc08500aa03446ff8f47003e3d4210cd03928220f1a10ac31706a106fe9ca8f54815f072c10d808b027a02cc00d80db0122002425c86850382062c0ae80af1b1232847aa8f5d1c0a03442e040af817602ba085cf2b1bfe311c78440b38116006c06d80910d0a0b041638355073602f408540a981523f4c2138fc2815310c42118fca803f05ec46b401b8036007c0ae409d818a0344688401f8d0a022c00f95d7003602445d3800905d612e40548777037a06ec0df809d099e135492786c31946449414880fd0f421e3405680b319ca344423282dc81671e6c3d385f31ca637fc7a7874f1e8d02b6650859307ad02a60458685003e575c00d800905d612e405684d5042a05840db81b9194602cc054818f090d02a600484b90522002417584b90152344c6888cd504be343a054c0a901f90856045801b003e1a14aeb80ad099e1294361924f01222e9c00482eb0972449410a8031030e0c1481480c30432360c69f8d811b0e3594217812700820fa210cc0fd0f4208643c68ce52726344207ed22d01fa04b470042198f421e3405485f31ca60f3c6ff42158122002425c8c9f03ca061c1148305190d02b6048800905d612e409e80ad02c206e40598215043214bc024807e842b002417584b914423624075917904290866048800905d612e4386852f00fe012c1818d81198e2c1423282188167320c6348c71193203ac043917928ad02b609e839b0122002417584b90d0a070403280c30a5202b405985bf8e1a041a056c39b0122002417584b9015a02ca152c1771bfd02b617584b90d0a1c343b58631015a132c1cb82191a22331c68b8cd51a1234342188121045e001a10cc031007e4f7c3c5879f054a34fc6c08d871af6049465340ad8dfe2e9c17584b917c654cc0568d11198e345c66a8d0919fe0a9421883450f4102b60568d4f1a7e4f3c6c040ad85b62e9c95084d30dfe2d0417584b9054a1e6c88680ad1a024d7c10c874b17f21222056c21104e202b210cc4b9043202a40bf81771c0514a609e81c109721a1464f8ca10e1a041c812822f03c90d5e6c18d4f1a7e361c1ab8d8487af320c64f8c9b193a31ec1abc4331901007e00d801f02b90d5611c823f061d0c0e15280a91a0a33546238d08854b48b407e812b1bed02a6693879a803f007c05440b39442362407580fb0f421e34059420186c21c5a0f2c2a518e102a60488361030d007e045801b0122002417584b901521ddc0dd85950b22007c0f240b39a324f847aa401f84362e9c17584b90d0a0b0411c823f04660d5c13886c50d7e1b2c89284d326be007c6668c79018a2bea00fc0b3003e03ac07d879b221a02b46708d2b26de34d2059ccb918da32fc065891a8153006c048800905d612e405480b303cb28846c48f551a3232840758f0727c102ce03c807500ce01f4059401f9c8e39847398e83003e0792054c07900ea022c0e081610736086c00d809100121a143b5870d0dfe080405483031a7e36046c38c71198e2c146bd80410862)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x78e08b95150231061e1a98186820f48d423b40078e1a001a04fc68b22ca104c46a4091871e2732003c09f027a1654003809100af070406f815c800f19fc04f813d0b2a02440e080db00ca01d403b8ba721ca054c083872700121a1438486ff00e2001c1ce8057246a172c17382e506f211241f58e0a80af12e426481e300ad001e04f8595027a02440e080710dfe19fc06d8ba702a6041c3938009073a001c224925d08ee122404984cb246a0b9c5f740078b2a04f40e086ff00e20e742d887090cfe036c032807500ee2e9c393873b0d0a172c26484d3224e2fac83c874d147e17bc531852d027a070406d80c321ca12e429487e7053202cc1a680068b9748d417382e506f246345e680930ef2172c01745b1876e481a152ce53054a3442048c58b0121097e517838f138d080e12f936b1fe1024604f87090a3e14bc37f9503268a4bb40c885b10de252f462092970406542c378867f0916494422a907d10be2f1c269405780ae02423faca7d0bd629ea3f0c07d00d230dc0c89344820f1f8404f85950d0a1c2403881068fcf3cbc72691d11a111f8604f818f031a1bfc9a2409f8e1a027a2dfc12921950a0621684271f51027e3848009013e1f842c7874709e20a0434287590b7e13c409c87e7023212ac26947e780922d4c004834f873a0562140c13900921c9c1f0800502b20a0493d87090eb20d3c5a9839c8fc31bfc9a287e10a3e027c09c8bb50d8e134a3f0c7590a3e14ac384809f02721a141f080050b7e2ed400947d58da655823e2cb4b04724634366423183da488411847c39f8210847d847af808a25ba0c3c1871a7604946ad47918f22059c0b18dfa8f2339440b68dc28f1701140208e1e8ef30f8400287c9231502ce1a280b28e9f00cc01a803118dd04567a18115193d1d2e4ba82ad12d91c16a5e902f03a3074419882e88e071c0c0b181691c591c0e6e6816f1cfd124e34584928d87121c21b85b08d1f3ae43458eb486270c4c7b18e15062e3c72189c68f1c0e0c4c6fa468f862a0c647884689862a4cd233cc9a50cf226a200dc58b2619005e00d80168cf3154c4d64665806600dc6d1464d810e1e42079c0f31789190e2d794da8c2b05e471a42af85660abc4da44938926058c0b48e228bf737443458de28bf33a4c6e88e8d162235621f8c3f107ad17ce02085f28bcb33a40b58dc88b8b074401743f1a08a413c1f885f88b6319fc24584d1890e114420e44a981aa06b43df87c10efe2bb448844939cee05bc6e543e59c3e058c73841fb81a607ea00bc0171176338c0c18dc087af124c6ae439181464d0a12ec25d03f50d5e6e181691c050d56026848684bb035c12e435382520e421a2c22d044a08ac0d98ee884c31a2c75e4115986a345a056c115015902ce0d980b2800f237c0038dfc813f027c0ab425f94a207cc118c5b10d9906ce10d92df1a01045621484311e8502ce113822f1dc1027e1eb87590a621c34297852b0e12027c05981150366362c6c080d3045620fc6d941b3897206cc79580d31ed2381c7ba842d045a237a0d9c1b309a61b2c25c800904c20e740f1d1270a5906ce25c8dff012207ec0f1835506d63b748678231062e3c2208ac0b30e1a3a9c059809f07ae1d6438687091aba3a6c82784b90bf2134c365904f001212e415782b31ee60bc475789b5224e0e72059c09f07ae1d6437f870d0a5e147c2958709001212e4059811506a603540c381b30d1638247b5804101d210a43c0821b044a340496f8ee8836712e41f240b384be035409780b3036608ac3458da51a8e00dc2148041222d06ce1ab8d86816704bc00484b909a60d1436584a903664d441ce8d0127c6449c29680b31cb23d2c9da8f428167035421880b311be1e749ad8dc284bf097c249cd590d16358212fc4d30952411482784b9030e06cc12f81c927c60fc406b84931ba23a5c74c80e924d10fc652a868b0bc9027e1eb86ff0e1a14ac384872709720f840029235013e0fc47958ea71c0e362c8b48123245a4db43ce8c6b0f7a1d340d5816d1ec50fc625c811501aa0d4c0c383e50d162cac70443e581aa37dc074936d265631ac0b6874d1e510d4e6bd868b1b190456749868b1d51027e0048115013d098609782610456034c7b982f11c1e48b49b687a31f261ff43a68353062a3e02130cf531e6e08bc1304115839a0f84002872702290d5e09780d5086208bc48088fd222d0d1609780d5068a0d5c17883e486af03545958e10868b03543458431045e237c1308df8822b07cc0f690f10b8a01d408a425f8012413c25c935103e60fc48788b3504bd027e25c81b3068a078c76e8ded1dfe35a411580d3245a237c9b6879d084e3bf43de8ef70e9a520423f809e83c71cec1ab8d811aa6350c0699335062a366c3a681e286af089c25c8642868b413c6ae86431d0d09861788f728367002425c826101aa06cc1a28d6b1bde134472243458d1610c41178d6511be37a20d9c4b9044e0d140d986431a8d06ce09780d50e7612e41ab8d5502c603b46008a3f03661d342fd4357844e190a1a2c227025e03543458431068a34fc6e182f511ba22521a2c22711be0d5c09783452785098682782611d0a1a2c74442618972098434586431ac109866ac8e331ba2505c2f2879b0f4a124c3d3885104c218543a68e9484bf2c9412f868b14a9192652185eb1481) (ReplayFast.packedGroup 6 0x275a10cc30f03e905be224924d18c611da056c0ad1c8237940bd8ed0815b02b40b181691c5d05ae0f58a21043205ac345816e88971d544fc40c9902e03221fec59d0a590b1606580d71a31032616280c887e307cc58440cf819e03447aa43df9a5e38940bb8e78813b033c04e416f82d2059469940ad9b9e05bc740400f801e02b48004345868a5292162ce271e460c5c7bb42b5a28e1902157c43b10be1f24244403d807a1c4a14cc6e92a75003e2ba800e840712a486583f10f85073e1019434803b11dc330917d08e6112c1fe401b839e0842007c58b001e407485680ad0d0a543400d889723720b1c00e870f004f1f844cc401d8afe02b400790ad203a1a1400e82c70f161ba400d86810ea2162c44b91b9070a543414c847f052e009c32f96550e250a668588071055d03f622494208037003c80e90ad0b16007405680fd0036543434282c503f619fc2248489195e30fc038811f0e963a8c72d864d1a3103f62c5800f203a03f212ecaf10a5a041e12e8f5c801f1ba42c5801d020e028c05689c52a760e7c004867f216242d4007847f00360a2c14b8385112e179c8dc89990fc21c3c1ce82b50522035c14c912315aa2b445408a472172277214cceb31c26399c7b08c5b1e31003e00e858b0dd2041c05180ad138a14c42978009089219fc85884b906a6122414c804d11d201c40ac839d001e0e143a541078012007405690b10e4e1ba4a9d815d07be041a2fdc6c90d8e2f8a054c0a926c638c4702868b1c4d097678785d11e9907ee0fd825c81933d547918f771c4e34c406481250fa50d5e2fd835702ca300a1abcceb02c633720e9c2211e2d00762ba801d015a1cdc0e9835690ff33246a181771aa521964ea838f147d074e2bf801d03a5218649589630aa625320e9c0ad0e6e14ac0e341d183a20ba40e982a090bb019c47448179a6239ec0bb8e268fc307ac5108163056a0a443458e308e0b08ec8c64703994232fc3458cb88c231844736816d1b9d18460b391828bf336246df868b1b6917965d88aa91532153c5604341958a28fc4ea834114f100762ba801c8bbb33d42f2816502c6336223ec0e1167a23a21e2cd89098e3d1210cc1eb14420594698416b9442059468c40718c221c0c677816b1b9d00761e28685215a4074163801c804f19fc393847d15e6225c10c401d815a0f14856901d0dd217e4a8d953b0cfe1f84038873322fa0e6c1cc8157003a18ac31682b9166a122401380232bb212dc38285dd0bd20a841cf852d0d86260a3f0c3c5015a546c56f478b8d0a16b42d596230ff50076056933d02720a6400e843f0ff51d2680e950c878b1ba405686850a5614c4a9d8009078a3f84160889722e21c4ca3e81568e8f08f48c6470382ca058c67046c39e061b0c0b2816319a91b0e67881771ba10f1629585f9078a2cd434cd38902ad0f16056951b0d3214ac29780090dd202b433f8727078a1b0c1ce873322fa18b459c885f0992458c2968897054217746f046c3a13214b234cc52b00e2071a347c0dd11d117ee6ee8cf702ee38ea1efc37507390a461488e5a86630f7c3668321066230a4389806724e517e6056887e87cb181403f41eb9da63a8a083cba7020d078e986815681fb54340ab40ad800e03f40f580ad0cfe0f9409c81e3237200aca5786f51fb60cdc89c84870d8610dc657860527c50f963b0867f03d61a14003875924ae0e7c07e90ad058e1bfc056950d0e1a1c2439385f929ea0f94224884724a24d0cb08930d052e52f49af9163059217ec2498261294a0acc4f045fb9326267c4b6954f13110f960ab8b3507c917e600381eb015a19fc39390bb0bf2211c98692508bf307ac85d800701fa02b4a86867f02ae4c341f2d57701490b6e2ee834283d715d400380fd0d0a42b416380ad2a1a1d6438687090e8e1d342bf872702ae0b6c23f8b3503d6202c9b041eb830e0abc1eb879101a6104c116868b0f160f940f584271029104e2098e6b02c6385a1ebc3d71d6a37740bc8e3a87af17ec185868b0d1e05e471f430b9d2a05e471942db8aea02b400380fd2a1a1d643a6857f06a60a6400b82af9326267c0dec551132d03f63b0901c815b162c40b80070e4e4bb433f8703166a112424280ad02721a6408c40ad8ec2205c00387590fc205642c581a3077a0e7417587490cfe1c0c59a84492c22121405f845b0176011c9768161215a1c24386830b05b62fc410883d5030e1a1416081bd0a5a03f4056883a837b1a1416083d704c206f415784c70bf11c0e3f0858b0e4e068438184870d331a649de430b8e4e0c2cac99162902f205c0ab484788ee4974224843b16c60f54242483f889219842394817800e1f862ca858b2226407437f87e0902b00cc88b480bac82550a403c25d04c1113e23b8027089e46a204fc685013d1fe602090ca8fcf113c049470383421c0c0d2430f861e0c223d7d2db21123232187d0a1061d03ce36486c701e51de65f883088e0704e44f246f195222b2c2aa8aa08bdf01043d743f189520a04865426187ae0fc42638ebf04c23a5a2e5c43b291116c602280411bb5124e381849306890f6621d83d9286914a621184311e950d5e2bf8ade868b0d5c0b781631cad02ce05983451db608a4798429982720a62269c24101f5104e0b3816d1b990d4e97b8868869b08cc4d542998e4e045c8dc86f524f5)) (q (ReplayFast.packedGroup 6 0x740a986ed0a4a202c41592510cfe1124986836b090a43a414b84e9069e54cc12240b380e2007400980b309d20322059c071003a004c05984f50193121c06c9343166902ce009851f0e1200740a980710dda14940598b3503f6041c4cc40b3803a1bb403885110eb2147c318880b082a240c1c383990142027e61d868080e33ff405984ed003a147c0728adf0026147c376801d09ce13b427880b30a4e149426b8b03101603940a98685070e240c01380a1014601fc57b823d01e601c48ee930d13320a44064809f0c2216c2064c72b0d8a41841a7409f88924a0c14d833106ea2c02038c30f00e21f4c07e80c901a60f8404f40e5a1621ccc59a8b38816702cc34285850ed502ce293851f09e213b4273801d0dda149400987590e621c240a9818701ca2cd42f781a307360d0440380b313320fd42ee41a382a62cd40fd85ef0e121cc40c3835707360d0433288070166080a072c70902a61cc431880e50732112423681a3261a0a6c4cc83d708261a2c3c841a388b6061c07e83cd002e1d2c29483f681cb1c240a987310c620e64224846d1016240c0c380a1014601fc10d80e5261a2c7c14d8293067a0c4c53140e581fa0d5c0fd874b066500767fe80e50a3e2b7c00e801303461a6448841a38026007439984ed021f1a6459c401d81ca147c56f83990a3e039456f80e50026043c3ac89030a4e147c38491f70c621bb444a8157090e06cc00e81c109ea13a49cf841500ea26640d081a30a5a02741cb82dd1bf6342c9408e5083471a0c4758c2922dd06861e683cb11d630ea087c39b01ca004c27884ed09ce1d6448185270a3e1c2431886ed09ae22540ab8be3038201d4061918d0e9e41eca8480b313320684469809d021e14b44a441a190d20f341e588eb2842114461d410f8bde21fc15283df0eb60484074852d050244ac46983110795041e49f849304c10396926851f0a4a004c0ab9389089211bc24440d39dc6237c4628f328153153c4cb409d8b42126c1d38a82803b18dc317848f0bf5004e04e8013003a15f40c9870d0e1e034c510409d8a3e027400e8013027e1494387857d0bf207ac0198157011203641b58a21014a2f0410d90b10152034e9bd88d4815313b4278942d15e2041c06980a8813b1c34009401d8a3e004c0728153027e149438687070e1e17e42be81b914422f0400e8adf128611dc92e924d00fe0a842f1823b04ba0f54a1a401d80261c343878703010a03ac04e8161003a1ccc312862d054214b41cb93910f0e1ecc0a5853b0b0e2352072c157002604fc292870d0e1e1fec2be8921021e2b7c4a180a300fe0d841ce872b06ea0392087c9210e1a1c94858873307360e6431281a703460684089810f03a22e420d1c4e720a20c849b28ef9057103965c890510341004e28f801302a6068c072857d15be161c22490b707fa3d6c9bd8e5a8347004c0a980e5002642c459a811481cb147c072857d15be1bb400984810112011c0d180e51016073c224915f2bbe4af4274894b1749123e27a848e839f1a14072876a8347039434285890ed5039628f87590b0e004c0a987310e12120459a839b01ca004c59a880b0dda1c9427a84e903461b341ba90d10112011c1ea829b18760f22072c8d70dda1494392839901ca044c275810f0c86073a072c1a30a221b2c1ec935101c91206009815302290d06392904908021b342e4934d23190cce6ff8d811e8e186c7a941d186ea074419941a78b12228a009c51f002504562c3848709ea0682009c115016a02fc2c3862900262c0c2be85250a4e1bb40ab819103162b7c3898af707320cf429683411eb504562c38629002615f44888ade81e7182c38940138d0a055c2c386290c620454415801325a61cc429286ff034e062c05f80bb127e03cc841852d072e13cc274940d090113ce2be852d0a221b2c83a87e106834dec4fa8e50834f161c24384f5034d04560ab85870c521c248fb857d0322121c27484f3273e2b7c0c88487009a18c40c68be306ea1d5c0b0839f0eb22cb44a6878b06820e5c2e0811486831a2c1a0478ba64e1e2a4a6d59d17f242dc1e4494b97e20e724a4cc931bf639449e78d0a928724e44b18551129924fe8cc939f0a2124860cf84f10349246e47e89012195244690a873291c33cf470283151e65237e7028b0b1b1106ce2438757228902ce0d980b291bb1e9c3dd9480910b021c80443f7910a33c46ac8e93007e00cc09583f6908f285c2a88a1e8c5348cc9268629108d16c60c38d631d563b346f28ebb0b623b14019822b01ae0c54211906691af1124a4984848a5314a441d43f783f633c474d8ea107ee2cca167c0d1059d23567e892471eb500768be843b003a5422469c6832a8a508200cc00b07aa006245dc4310bed0a4e1499046912b055c09e8595270d0a6e1f0800505360a5423445afa102421423d45ad8b5e16b431b862f2bb522364468cad08c232d2446c46508ce3eba442ce331c7e1a2c71d4817902e03540698f50902f3a7c06b8ec88fc31f847a44333834a068419983c88fc33cbc72b8d851e8204ac9a047d388922ce4236416fa1ea05ba10cc23904311f0e854938a8f1732dc6978c351f611d5654985eb15291d468fc8beb28ed03961a180e5079117160198b68882f01349ae84170b891a0656689d514f255ac5314661a5161a42187c6450c96) (ReplayFast.packedGroup 6 0xeb453341b18cde0eb416591c50361201e32d84728fa70ab450146338c960ab4124826a89c7479c82a851309c50cc62d283308c0b18cc31f83bf0c0a51ec1df946b0fa518161df88070fa5082e127820a882319ec208860329d9081e3758605040d081610286052915123e247871490d304dc93e42b78df20adc779485d874a2982405c5e90bd9201e0f4946a8ff71b443698a388fef19eca4547e781963fac59947e1876a0b7cacc86430dde38e23e9c45908ae22fc01747c58ab60e7c3c5d2d3115d1d6e7cc8e1309b63e6a1b9c2cd06e5184635d86108eaf03fc27247518da61b3c529474f8dd64a8a3a5d5990ea11cc612882be8e071b9c16888928dfb14b456441a18752068444746c98da6511a238c5a30daa11c2318c6cb0c61081e103935c8d3329e456683a9140d026604c8f348d1f584cac143dbabb23f8c1ed4681821e09d46af4665806646ac5c0464d844208ac7874643a56e0b7c318cbeb20f118a612b80928c372d3c2a546118d921b1c84a460b847607b224dc49b155116d614781071ace566a04cd14d1dda026465441518f361ecc0a844d189a216d4a1345f98c5618cc34f44d18cea122ca13860109a117be12987e68bcf1bbc94f45e3887a2bda2e6c7310d2e1daa2e5c5cb02ce348a2e5ce6902e233b2064c1730191170631686350d3d11460b28450862b0c545cb45b7978e46c401745b58872121a237c907150e262c1d78a5882df11bc0b745418a8213042618d908b631b4c1668ed48b43526c7cf4589a6a2451ca2541ab824606aa294c6fd0d9904563778ff0807b045401e40b38cee02ca105c20b0541006e11a801a8a4f149c4c783b113f9149e1d595ee8a4b2b1455083e3152114462d18723059a525c7f745058e4640f2279ca9b0a9e2aaa24dc9cf071a29ca249cff50eea1aaa247c36313d5122635e871089030054388447d845216d2233c4a7168e151a22ac22d21911146063864c889728f41c789d288432b2c53c838b147d0d4e31586330d4104561a983ab0229104e1168225043e3b5a0d9d5b503650ff6002846708c22c4a1fac65307e90fde21f869e87eb092c76a434f927225841f1892a84e70d3cae98272869f147c550834f25122b2c1ecc55515210d3e1a783990a3e0a321a7c3d90b0a0f6413983f509da19c41c3834f15990fd62c383d887bf438c9fb43d984e6574c1c3827321460f6456690df069f0d3c55c43d98a3e0f645504355808e0d521ecc27321460e1c5668acb14f2275436895e322a2298cae58a0687af0b9c1bc8c2e874f2f34245439787720b021c8c4431fcd0af615d82bd00fd0d4e4c683a912f50d3e4cc8a79158e19ac87d434187562a0219ec67529561212198c71f0dba45ec86b42a7a2a61c24147c65b2a510a365508acb0aa22ae2145c551157d09ce0098ac883433fdc6f340f3a65a03ca08ac3b113f502b6454890b17b100f654489b1074e28aa009c03d00261a1416086370c4e00141f0846d030e02fc19e94c0813f4c84566403d8a3e02b4009868505821c9401e8731013e02fc147833d069d027e009868505821a0c04f84ed0b0e122407e833d08aa529c0ab409f802602b4342803d05821a0c3ac872507320e1c243848b009a13a420a8455013d00f63428013015a1c94376852505823f641cd8399216211f408a82730d06404c14581a109ce13c427687c5167212242e585cd007a005c4cc41a18d0614943768273090e06cc245804d09d2106c20a88eb0c7e23a40d08c2900ea26ac153428b8b0e42dc315873284e7011c34741159fb2038c42e95d6807b0b04392828d20be1c4c11f803c815b004c08a828b0d0a20ac3b580ad09de037402380130d0a3f6429288e8822b02b4278828b10561a143b58013022a0cf41398998815b0a2c41586850ed6004c08a833d066202b44cc43318662004c08a833d09ea0d043418485069f1124a604341867a078a198c28b10561a143b58013022a0cf4198428b80261a141a084ed0af60b0414580fd0a3e2b7a1a0c51f00261a141608683051614144358ade822b004c3428115017e0b0208ac11502a6147c2c38ffd0c522b7a19ec13d21c90a3614682870bcd0cce141828d0c810cc65aa8998864305fc6794303884644d200ec30300390c4e80585b722c10a06043828085bb0f4c21084088573222c4a787ac854b131c5454293818e24f2140c0d5119109863338b9c84bb1b2c5a840c982520322122d0f30895080e26583d8838b0e940e241eb8746227a0e8c6592591073e33b9056834f192c62f41a3872a21e207cc12101f1061e1a9875682d715d4928410f82521fda083c6752211039611d903281b343ac56b40d38cd246fa064c0cd2c0d02ce3948c2680e31bdc61640279e7a396c0c08f5a803b342c66a817919c9004e293851f0a4a004c00e870d0e1e01c43fd8ffd15be250c064815301462f8405995bf004d032628f80711ffa2b7c2248525002648cc237810e81671cac4a1807f06c20d3a038cffd003a1c3485887330e1e004c0388153166a03242768b3880e3007438687330c561894009815727122ce4276848a803b01c428f900501a62b7c06980710166007459a891081a702cc0388013003a054c06980ad09ea0e42069c0131331032646a8a2102d64e32059c51f00e240140598adf0d0a02cc3b586310a4e147c38480710026))) (q (q (ReplayFast.packedGroup 6 0x1be49ae408d83ae3e2a01ecb41136a149caf983eb07c2585422488070ece19d432d803d216a27dc5048a0f0e561f4c0468255005e068c4f688f71fe5149e293944d141d149e85a8ffb10ce07744da8653142228245068a031136199c36f86cf0d4a0e3c00489ec807b00f40eec57703b90e2e0dd958683bb06ec869416ba4b220ac20e403d9ff600f40b581dd0a4e219c1c5452783ba0d9c7fd90b120061d741c382c1079a149c4bf8a1d223e02740a18e508a4f25d43578a0487170d9c50d897d145228b40a186670a4e0e2c1b686b10c321b7450a438b871200244f741dd807a1d9c507416b807a05ac41f89be82d700f47fd930d02d626e44b589c1137e5714357403d90ce1aac85a838b007a58540ee89b509720e3435788b912f21cbc05688db12e507761b3897f144a050c4e0809d03b90e2e43386ab12ee27044bf81430c8e092c1c5800913e125de3558977071a1abc4ba49778d5625dcb01896a807b0d9c4bd803d1446050c0ee89bc92ef00244d946ab90ce3fec50e8977134a286433a8449100e4c347f4856f14261b7c2ad83ab0e8222c47fa87750d5626e24d2c3ab0cce08c44dc494f8196253a4c7ca77071a274a44dc89b2275263634082a0931710fcb0996109137226c56185631559260e8cc8ff0913715842af8ab68d430ccc350485d90ba29da1a3c57311361b2c37d8113077e55a41a344af875228121a3c4af04120d1a4b8c3b1140925be5bb802e8a0f19ec8cd8507083657e42588bcc908b0ec44ff46a9908a1ba435448638bd2218a474c10114cd001600288e88f2300143c84731800a1cc215ac005056922be00288ae90d300144344643800a190a4b4c0052761259600293788bcf00142f34963800a57324b0c0052bc114a6002852892bb001494f4957800a4b521ebc00507ad0cce002833292a700149bf494d800a49f24a5c005224923fe00288fe929300146c94905800a24124a2c005160d11a60028468928700145c540d9800a036249fc005243d231e00288c6927b0014b044939800a4302491c0051e35248600295be91bf00146174899800a53223f2c00520691f4e00294068e6700145b246e3800a4692046c005011913f600284fc8d9b001493d46c7800a40fa360c005256d1aee00292848d4f001491a469b800a2bca320c005113118de00290628c5f00148284627800a1902308c0050d9906c637081b08bf718b431a869a874f19fc1d345cb940a0eb453045b1875e4b322d6c6570d3d16ae36986cf1481151636986cf1495149622994ee87fb0ff47764321875e299a0c4c7d313a105ce0b98321030205d40c48ce2864305cc2e58e3d02fa33e20b9c52502e60c8471b417382d205cc67345258b963ada288c00526f20f2a1c5c38b0b61143636b8510842b049410a425d8d7a0972266c76511bd082e33e820a840b19f4102447da17a1632236c1311635105e0198da687fb00d423e434f8dae1b8a17fc6bf082d08c632986a6842b088410a4187844e407a002c005030e08c2002c6c7000a0f8426682ff0462550c1a742ff88da08c4286804d00920bfc00283e10d82164c308954307f90d3e00285ab069d11b600283e12a8608c436384cd08da247c2308c5487fb1f94491423187fa435400283e12a8608c43138739038d0ff617f83fd0b22148c2d643fd84624354313800507c2550c39c86c10c221792118c3fd04e60bfc09e86bb0a8a08c4389859502a62e9c80e81c10b5a1aec3608524846315141fe82ff0c5e189c38682310d36054c490823f2bad15161fe827305fe10fc5d391130b2216b2292c193031e17ea1fec00507c2550c36086110a4a0ff4545846d88da0012292c15305fd061e023818685ff0bfc00283e12a8616ac5d3852485ff0bfc295800507c218dc36387330eca163caa185450bc91cce313873305fe14ac86a800507c2550c2f242738a4609ca490c70d000a0f842d58920926b29e44ea838d159508c635d86c70d8216ac11d8305046111b626084c716b10bfe23682ff000a0f84aa185ab0a49248e00285ab124624d41f1894488db00141f086370c4e11b43638c3d0b3e1d942cc85690bc90c1e11e830692571a0c627492197962c544eb4911849e0afa1a9c3532b0503e690680f88f2335e43c8464d8c9a337a483c65725b11e46846858c86171e441858dd08e631cac39886970c8118562118407232612620b6c90702da18546ea490b8bba11841ab416d82da059c6e249079d5a38340b18e6291d7347c70681771cc5089611582251dc9004e009800e91d30a5458f48df8dda148c38a48d791ae3d5213ec66f04f9235e7a68d191e8a35b472d46818c5a44da239c675242a1a820e9c22f03a509d692e847317ae41e2087c10f04e90b6e16d892883cf533401781e727b909d613a8681024e34ea464c8d711923f342168fac91af10bc21484311f69232621584331f61180e2178495220223221f2c60307c9235611a906a919310bc28c43bd877a21b2462c075211d22be09a927c856b4a9c11e865f05691d8e09f853684db076c328826c83a31d8c0e8486b90d62b72451d61b157d1e2e1da878a87e718241f9489f887e14da43fc87f13fd22561568a00911f0b0c34d487f95360eb452d466d8b4a19b462e487990b2069a0efc1f9075a19ac2d282cb0dbe06c444881df0fde137c18f486b941e) (ReplayFast.packedGroup 6 0x3ac04380ab1e760da40a487b70f721e7c3cb8b811e66021c59980b100aa09e4a6f8f0f05d64e0a0f2c01b079e346479e81350382396c06f8f55194205f49c240ab9cb6021c075816102a63284062853b02961ee43cb81e48093029c79e80490036396c0be828101560b7c1bf901120f218b431f825704ea063c0868bc3005e50641ea8153201a11d40e342758c5a012400d8153201a09d45e9867885033cf472d817d06d23cec0a98f55270a3282055c01b14f1009e2e58ac2803702ac00d8f59025a362200dc0ab00362554751401b8376396c2c88f5b0a763d54055805d023e006c7028281004e0a4c26b851d09ea3d342b28855164e203c9ed93a129763d12149c0271cb63d6c29d80ab023e006c702811701e2151c4cb42818156006c7028523245236240958f32815702ac72d421d818e4f4c14940ab81563a8c0f98f5515ea1eec886889f194203542ce8b331a32120c41d845b166902ae0dd8e5b043a3d647aa85911eb6006c70280ab09ea3d3421185210a3a135c09c833727b22154593880f27b60a0219bc01b1c0a08747ac80ab09ea3d34290851d09ae16447ad8f5502fe346406d8d89276a3d144148ca123ba4d0c9f440ab843a3d642c88f5b1eaa006c702813900922fcc72d853b1b1203ac05592c1023600a40788bfd132e259401340ab82c2062c68c82c5010e1c6c055421d9b12144c2cf85130b2e006c702821d17e6063c4a2421d843a2cc472d421d8f3a1ef410e8ea312ea1e3210ec21d0036381409a8f330ab2328426187a51082506c7ae87a1105a00cc2898bf31eaa165c217818f10c6135c960811b1cb600ac2f185df2192193419b833b0c6d178e23f81531e9a3cec24a8045276a199422d8f4526ae363a10ecf330ab2328406f801b1c0a04d426187a51082506c7ae879b0f0a144c02c886309ae396c7aa8597058a11fc0c7930d1e9a4b0408d815304e24ed4014831123d23d14a0f85e31dc60874787478d83e606b22acc7a10f1a3d5423290151cb50a069d083f91e89033e09482808037033c6c48e5b1072130c7ac85911eb605ec00d8f4d09be026e9ec92251115006e72d80ed1eaa20e42618f590b223d6c0bd853b0136328406f813d078a12e45f98c3f273e116c235801b09ae222c3d488130ab2371c363c1531e75006e1ea8b3b273e10ec20e86c70bfe002c10387130fee081400d48399cb604840768f5501ee1e6c886892f1eb2165c217883909ba3d3423f8d19058a4d2a497c1211cb603b407b87a510a21e6c3d98f550b223d6c0bd853b053a026c442845b102a328241fc92f1eb9140e25c922d1b11033e72d8ea303e6048c7aa889f1942033c2818815966a3462281c0d503e6048c57a87bb221a4d2a067cea303e6048c7aa8af50f8220b43dd910d01aa167422d84952696120c68c409b819e02142328c0d0135140629d80852c09123625c8536852320fc77141f383e606a4148448388460a5623f8f4c83e725ac0f98f59052a14047a68d89006625d4212804512aa445c0f9829509ae36247ac84c309190a567aa829512b63cf214ac1f31eb210bc0b08295022e04dc08e8955066e3c3c326804301aa20546c4429583e60584015802301ce396c0b281671a323cf44ba848308fe3d547a680450a0648a414a811b067225ca14acd891eb22fcc03d807301820a5c14a864d269212e45b195b692e72fcc366450397e6140c36641f382c225545f9813912b625cc4b58f3d1e664cf458e93311cb600a40778339066e25740b28d890c9a34640198bf308fe3d547a68aed0f424c247718ff103e525d606a8f5492e7256c79e8161245213c44b5ce5b02d23d6a4adc1671cb525560948d8892a3252432b943e92770b14599493784862eda497c45b04822cd465084651ea9245e11082231ef1166e2cd94dd1479166e2cd8a4703ba154451c45798ec215e22cdc765122e14ac0dd85770b35245ea6e8a39147a1d94858854f146d23de3b4859691b7148c3b495708c9f25444aa89370c9e375a45cc93b12b6153c49748ab837655f2274c8b909d2183430787691156167a45cd51709d2183cb0a80a317bd22aeb0a81408e6b038495844e98ed2430a273c4e9095a139c13985230a3e121431584490e6a2b7a44fc465029d218e2618514907f409c0e4906b29d9201e1b48c488efb03b418c810285df05c413b82ee8307060c18c891726a51d9e36687888ebb43e44a9475581d2131c07b40f981f2222a12ac65304aa22ac13346f980924522355c6cd023918f637689228bfb17f4630935127cd0d1e29181bb068d11c60a184a10ac24242069ca8d01a6296cae98a970cce11c454589cd0c7a2a4c5a193fb14e20e1caa9463d9522574c54b8009146e27343ee87650a560e6453883a50e3111c652d849f15221f747ff838707322a4c4e6847114e1034e54680d30c7a574c54b463d94e21bbc31e8a8b0012273451b8389059a2a443b2852b1ffe4be43888a930692218a31eca710dde1b7c38f849f15221f743b28fff070e0e6c549830f139a28dc2d186d50ef9034e3778a8d0dbe1cec1cc85ed22d6549cad287dd13fe269c4c883b123de22d442c8a9713fe1ce49fd89cd061e18940d390070492034c3aa45edab1618b484145898b124d4411c952c8a4f0ed484944a585ae479c2f68ed9113d0fae37684a50c210956329863c8347)) (q (ReplayFast.packedGroup 6 0xfbc48340cd8a5e40ec26a848910ee4ffa058c4fd0a1d018e8b2801880ab32f407b404984e6407200dc04322d9006600d80631d46012402a83511c0a396c0bc8f3d170a3ccc0bd8f5b003236240588ca102a611fc9868f3b1e9a0a5c80d8f0f0f360c5c3d3943327123d62058cd8900c63a8c02480551cb60d4406d8019003654347ac81bf166101f606f950c80ab006402a407982ba037c8144063803207cc02ac01b1331006603180191eb201e402a8e0480c701e470280191eb201f468c84db09ba0a547ad40199eaa00647ad80791c0a3624074803300c63a8c06a81230082058400d8e5b27764cac99a896722421efc25c83111e9a135c21b87631e66329c62d8f5d09fe3c3a00cc0791c0a362407480631d460354091804100fa346400c8161003606742418e5b1e7a4eec9958689266a44843e084b91e660c4418c84d70e1e407409f8f0f1eba30fc47a829080f301e46c440ab89b211b203cc07900c6042203cc0ab00c601e475140ab9cb61ef43ce80ab16623d62055ce5b00c63a8c3ce935b0972006c09c80ab04e614dc21d83c48157006c0318ea300fa34640cb8e5b003204e409494df05d63cf479d815506d22e041b58a791e6642bc898407d9cb636240318ea30252114203cc1612901018e0b080491c0a018c7ad81951e7a01e4787831900fa1e543d593151b1101f60b080631eb6064c72d81951e7a01e47878d1904f2021c058407980c63d6c0ca8193003201f403c820b041222b203cc04b0032310403e827100f2012470280631eb6396c07681931a320654020801902c2107c0558f59024e13747a68439086a3d547ae8f45058a00dc99487950f565074a1581031e6608a418888d51dc609bc15140ab80c63d6c0ca819300fa10dc469407d8096018c7ad81951e7a064c68c8e5b003202ac7ac80cd0426173c03e843b086e03e2066c0ab1eb2012c03c84d7009238140318f5b1cb603b40c98d19032a010400c8161005a070c80881c91dc600d4066820d2bb23d34620808708763d547a2945907a6459a066c0631eb6065479e8019019a085a07ccf4d1eaa3d141e983028157018c7ad8e5b0092381407681951e7a00640b0812701561eb418a81031e660c4410891b72022033687383128157018c7ad8e5b032605843cb81ee80f3018c7ad8e5b02c2012470280ed00f23d644778f55032634643d68797127501f600c8c4080f305840318f5b032601f400c8079009a310203cc0631eb6064c7aa82c50092381468c81611e9a108c15c8d8880c70124702801900c63d6409e8e5b00f2346402380db187e01fc7aa8f4d0876137c7a28329101e21540a4407980c63d640248e05003201e426f8f4d009a10dc620407d887610dc46b40798092381472d816100f21eb44458d8880f31e5ca2c8f5480c7012470284db00ab058472d80ed11de03343d4401f85d603e200cce5b00c6007c0558161024a38141a4807900ea019c03e801b1b12006485684d704e6015458540198a3e00641ed83e50e250496031801f00f201f400d8bf309ea42b400c83db040e2532031c0ab0436058400d8f590266018c70280491d46060c7aa842f1235018e0558f5902c2018c75181250f4e1eec0d74125815603b41a48161172e0c5c9748f0e80c703b40998161019a1ea4082831509b6018a066c79d16623622031c0cd1e79007e0558f4d1cb6018c75180491c0a03b409787a90f6a007c65081250326065468c8f3d010e054c4038f3a824b05847a68e5b00c63a8c05580491c0a03b4097801f19421ea43da8f5b0a76052c0c88f3d02a605341b48f3a803f02ac7a680631d46396c0248e05024a053c7ad8085003d053e0558f4d00c63a8c72d80491c0a03b409787ad0f2e064c68c80c5269504be0248e05024a058418a81051e7a137c066c1951eb5018e055812f1cb6058403181e51a31018e0318ca1019a00c4055812f1cb63d34022821b02c2432c0a78427107d018e0318815015604bc72d816103cb3d5457a910f28b1018e7a6806300923a8c055812f08b6060c0248ea302c206b43e0882d26d23d520c1c049021325d475140639e9a02ac0b08e05024a042472d80ed0306018c7ad418382c202ac7028ea31cb6060c68c819d1e7a25d434441839c0a031c5bd8e050036135c26e8f59215a140c922879a8213396c0848d191c0a116c7a680ab02c203b4043814b032a3cf418a87a9220a1ed49ef88070d8e32820a5cd19010e02ac702812503c904260558e05024a3d341a48161032606447ad88e11cb6137c08487b1101a05260b093d881573ccc0558ea31eaa0354121814904763b8c01a807500fa01e45e08f0f0086086c0b08955219505267ae84311ea902ae0a480491c0a01d403e807917823c3c0b08e5b04ea054c6c48ca1024202140c18f5b015614ec68c814b03221edc79e87ab0ef9060e0248e050326065468c8f3d018a060a13ace5b0092381411d8ee300ea01f403c8bc11e1e058479d8d8905f2483c07a83190f363cf43d9819503223d6c68c853b1109079600f8f5a8293012470280e91b1101561788f3a8093396c00d83cf009222247aa8d1901be32842488d8917e6012400d88ff1e6604ac4448f5501860f3c2ef80330f3e329c984921929be3d7477184b905d60f142e193388093006c1e78d191b1204d479e804903ca05840c78e5b1eb6) (q (ReplayFast.packedGroup 6 0x8bc21985f68537169c2d184c507cd047e08f829b179e0cac5fa91e9044e0cd214dc11f0442088c5fa870f1835047e0ac83110b5216940c38bcf03fe1f6441285a7023e135c27a840d181d047e18885a90b4a061c5e781ff0fa21e74021811f169200cc09c8b0d0b4e2e1c07586b50102021c0428b29161e036c0c580c128fe0cec01582e3098e302421d94bb06d60a6c498418796920c441958bf523d22e1c0c38335a6a22eea119c80900a7131c029422584660bc2096c4f5181e0114027805b084e4f1a08fcb4906222c342d485a50972047c5cd8225099624fc5fa91e9025a3bac17a8bbb0d8e07fc19a8bcf2b02306a363c7d10f3a1b1a112c225181104b658682210259089608f8b9b09722d242d385a3044a0f9c40c87a50d8f4d6c5c342258852304a08fd1fd09722d24188804f161a16a42d1811f183611d45f386c71032014c60484cb220e24fc5dd822517ea0bd40f095e7206d1b1e25c86c71691047e08f84b916920cd4604805310321b1e3d28b870677013c90c433586222c342d485a5099624fc5fa822f03fe04b65e783350676184208fc4b91692013c3e8879d00bb48645c3405b8b4e169426b84f5181e109c20440538b4e168c0858c12809f013c5cd81291691013e37c8b87169204845b5812d182a03ac029804f00b6047c2d485a70e362c3c06f805d10de1e143b680871652062c36386f7179d01763878c1b00ba016c2d285a30bed1c6e5c38b49025a30543878c1b01d6014c027805d00b616a42d385a50b46021435a88710bed1be65fa812b16911bde2d485a503fa07fc13883110182008c3c446c78316036c11a832b24ea2ef461f921325c6235495646b9955e158c566469f959a0ec41d583af140e29e49008a628d1f00245454689a0fe1f1439e4123a19604c409190c48cf3197c2e7466d8dda58ca332c5230b31000606a80008cc312d4017464f875608c2321c6750cb6223c8a9462b89e62b34a26862a8c771dac140462b95ba111e2a88aaa888b1114223876c80230044987425b8abe096a255c3e11fdd07be25582e70c21056e1cc900d0e7218ac312815b02b21ce431290030e4a06540f7415b82b606540c8848a8c633cd43a68f388c371a1416080190bdf22544e745e394ba480450045cf8892250a2e5c2c515410f7eaa483ab07bd16b630385ac8b87133c57584d4839f005405b81cf09fe2632247c54f15411206247807b090105ce00b8173266224fa2dbc09d0d722682197c2d712a60cbc184458b8df625722b2d53514090eb61c6824b04a909fe1df81bb28f107e63ac8736814f43843f186750dba19ac12483ad03f241cc6f5827f04f6100c2f480a705522ce434f42918ade0a44109c56f042508de16080188427106c11b41a187120682010c021042501c60108070819b008406640f9804203e21a3c021068d149e01085268ab300844b743a780420e9a247c021091d079e01081e687cb00841f2454d804218c229ec0210c85143e010861a81670084059450b804216da240c02109010f5e01083d6857b008415e450780421f0a281c0210ef113de010874a89cf00843d744ad8042424a0a0c021028112460108be88913008443b448380424eb223ac02116bd0056010801488db008462144518042310220cc021186d0fbe01088de87db00841f643d3804230a21e2c02118490e4e0108c1c86ff0084608436f8042302a1b4c02117f90d960108bfa86ab00849a3435180422f4219bc02117d50ca6010854c863300845b342f980422f82178c02117b50b1e0108880857300845e942b580422f32017c021005d01fe010807e80cf0c140af40658cce1982026d1cf0569012e5a08b46808f3c6418b8f6080430ae4010890d00ca0134025804700ce0b1c00c892b07250b161cc87dc80430ae4010804d008e19d4ac19041117e019403382be80d309243364021809a011c010855b090d00860108069008e0134ac184532c2a0b14499855312bd0b16b0a8047009a01a4396958308a60d542ba886080d3574c48a4021ac2a0134338839f0572008402380690d1e560c2f4860708a60fec9d782c50fe62182162c8b9058a249c2a8891e858b154c32742b992060d5415c82c50eca1da448689150ab6435c45887750ad223ec2a888f3001223647f988cc858b0d542ba891c85732424026804b0cf6472215ad09b0b190a8e25687290dda3fc214ac733054d0a4ea928f9a846f1bdc33d94e723ee10fc84d8237052655bc09c807f18721214a37863b12410a4e8fb867b0e12139a148c6f90a0d0a06160911f003109d62c5868504e907be59a81b9242a2522035c06b03dd09be2c5826f04eb57440f7426f8b16428a0f7c1ef0477219c564421788362492106c4490419084e5f88610841b002487882b51ff1082e20d918883df219c56581ef0c8e162c374950310ce4bb45318a07119628fc00486f12a320a320f7c1ef03e508260048a7283e7219c53c41ef8b1619fc46841e58db253da0e1c66f2bf906fe09d8364835f1604968419d8226142a0c1c53d06dd015e02b8158829f037c0e0414b9d2a342c0b28e5082930e649fc413f94f21abc566412fa35a484c37986cc824b1d9c27b91b88223147c007410983ae216432f91b5034d01c637d90d9041e3f7433e929b04a610640388c29022247fa05ec0bd020702842f740f9805e) (ReplayFast.packedGroup 6 0x1601f8c0900a6305421d8483269a00cc01f8c0900a6305421d84830436037c5c3813d1826000c5b58041009e16942d1846b000a002c02d85912226010c94484ed0e722bc410283e525ba27844238c1b17ce0aac9f2405b80062dac60c817b0135002e01f8c090876000c5b584d7222616542c88c1909be303c1ea8b3b001603ca002c03f181211ac22d80df00062dac076843b009e03dc3d28851000a135c8898591053a3062002c00316d6010402785a901da00cc2d38011010e2ca40408b0d1c3a46f40b08179183203040028c0680a7304c0298b87169210bc999405380b6000c5b58053165205dc5c3405b9826016c5a4405380062dac26d805318310176065800316d60104030405b80062dac020803301d2017460c805b00a62ca40658061010e2e1a030c5a90b4e583202dc00316d610bc44587b11082016a02ec00316d603a421784db0986145a029c00316d6137423f8c0e807f304c5a4803f0b4e168c263810a80871bb429b403f969220643d2800316d6013c3aa403580062dac02085a90b4e064c5c38b2901da0182001cb4902b22e1c0018c09006e16a42d380eb006a062c594803f010e1db44088052806b01740ac8b8701d6000c604804f0b4a484c26b8035103a0b7460784f5182a131492a83e6806b000c1198c08800701740018c13006a2f9c2d285a30086484c8d680ef0156216c3e580af183608b4218868b0be902be011802900562d2458680af17ea140c11581e1283e2eea055c00300ba010c8d680ef004600a40159213170e2d2458687a10156306c0578bf50a06507c9848bba815f12c44b440ab8f42000c02e804324262e1c5a48033006a2f9c60980d7045a04b45988c14808700d45f3804f1736010c3e086388087000c609805d0b4e208402191b909ae13d49c78c0e8087304c60a842f10b601740018b0d0086135c5cf955b25722fd419a8c1f0a52306a021cc1516924ccc5c3400382c200d45f38c1301ae013c5c380031832063c0cc819b17362ca460394e116f9000e5c38c13000630542178161006a2f9c06b805d009e2c340218c0f086a0f54055818d0316301c594827711c61f9c3ca879908b64444418939f093212e434585151836135c20e85d9115d02ae5c38043181e304c001855b006a01745cd85990156065c59480cf169102ae1ea8435180e139caa3816b13e9010e6098003182a10bc02785a72862136440d88370a31000e5c38b49006602ac5cd843b0272058401a8be71826035c02780eb0086000c043808516522c3c1b5821b21964cac21184b912b2303a021c0eb01562e6c019843b0272058401a8be71826035c02785a90b4e030c5948af526561eec25c876d008a010c6078bcf12b202d405740c3982600d45f3804f019e0bbc60c819b180d02ae0b08c13006a2f9c02e85a90b4e16940c6818b170e301c594830304ee00fc0438c0f11c6341c3c980e70d6a020e0198b4880c3021c3b6405b809e218a01ac03500b6018426b8b9b1826305421780d5182a2e6c0278b492232218a030c0351736304c06a804f0b52169c5a4803301062ca401f80ab01ce2e1c043816500c102ae0418b29007e01745a48033006a2e6c609805b182a10bc06a80c317ea013c08e816125ce013ca0e877f1836089c1108bbb22522f3a041c083161e01745a480351736304c02d8c15085e03540618bf5011206d460380c90232047403d80ab0332303c2cc83d502d6139c05f89f4819300cc02e802905122e1c5e78167008608842df4083806a02540aa40618eda2bfa02dc0351736030c5fa8c1300ba2c3409c843b00b6306c12084d306322ca40708b0f00c21aec08c40618b4e135c27884f51832303c0e59279271d016e09c80d500ba013c2d485a7045e10c402d8bbb047201fc07d80e116522c3c01f803124be020c096876d01ce046202dc22f170e2d243e681e0806b030c5fa805d0b4a168c0308c15087611d417882251836074c11c8bcf177600d48dc818d03162d246038b2905ea09e49184035806a16942d1805b025a07c4411406181c604d40618bf51826013c2d485a5085e03241f4807f179e086c12082390086306c5dd8335006a21bc426884300c21e144a380cb03fa2c3c59482710112062c06040c9885e04d402e85a70b4a10f421a8c1b181e0cd4437881b081250c426b8b6d1831030e609805d161a169c2d28137047e030c2448ca31836303c0648b9b11fe2e1c60389050606062c59440c99692304c06a8045047e239420f804f0b4e169401980c9161e101c30a881b0d0a1dc4114943d177502ae60a8c1301aa05840cc80ab1831032604a81a902a9030e0708b0f01ba2ca40718b9b018604dc02e8b49019230648b88b0d05d625140b092e5170d01760278187179e0cec09b8327180e0174604811f0436088c10f8c1b17ce0c6407180dd01c22e6c5948b0f02e209e47d5411f823e30540ff842f182507fe18885a90b4a061c5e781ff0b460cec3ec884d0fae2d24019805d181204dc021804f0ef6030c24485f7183501765a4811f182a10ac02784c5053620643d2805c8677061c5e7811f182a0c442d485a517ea08840ff87d110122d2419d8c0907cf10ac14d433b97ea061c5e78221062216a42d281ff0fa21f1c5a481e1177647a408f8c150fb2213419a9107183507862d485a305ea078219ac5a50b46))))) (q (q (q (ReplayFast.packedGroup 6 0x10ec027401f89723e5c0008e131b2e03a4090801f2226135c08287ad0056002c585402b8002384c6cb812100660104163870f00323e7406b843108a9002e17580011c26365c090803300823d84400800b0032035c11590c927aa10c47c691071f39007e25c8e671d66365c7cb80d50002384c0748121003e135c46e8104803f3acc7cb80d50002384c3b193350002384c7598d971f2e03547b083171e324b9417593511001006e0bd8500801b0c440008e130e1e13fc0234001808600040068eb31b2e00fc99580eb1ccd000625c8001001a3acc0188f9b006a3e6409c8043005640748568537195e107c21d843f1f1e3e347cb8f9d008a00dc06a801b0232007c73380290952087411682231a423cec1448f18809f131c7c6401b801a3acc6cb8129035a006c3df4043801a3acc01880431f35006e7ce8d970066450400d8f6106563c6201ac4c31b2d000601a80012a4600047c68f97001a3acc01a8f990262035426b8461092d00060068eb3006a3e6426b800108b63e5c09880d50c0500060008f8f07aa10d40068eb3006a3e6409884d707f212e47cb80d5085e125c28c8837009e2cd42328caa809f00c40068eb305263484063910d1666399a000cf9709ae00d47cc8425001a3acc09880310a3220dc40d840b080a0f445bf8f8d107a20b42019053184603540008499092a17c422d8f9d087a0fac1fc40358a3e007c7cb802b001a3acc0188f9b006a2664021c1691ccd00d626b84f51f1e0584211800d1d662bd441d87bb08b6206c9ed938f1f1a0f44a5d402b806200342ce401f801a014c759400d803e00340188596803f007c73380311f3626640bf83cf1a41007e733800d1f3200c47cd8161031634840438e671b2e03ac598853b27dd003600f81bb00623e6c0218e670a763e5c61191b9258200ac07380ef01e2365c2a3804f097200347c686a7067201547c4400d9b2e00c47cd853b0852118400685570302213c7c4879f245200d2027cc23153e131c7c681152921010e00f8f97026a135c29084f51f1e108c02182c70032035c02780df06aa2f041218f191f3a1a2c2e884992326102a021c01f037600c47cd80431f12399c802853b00ab06044cb40439ec213d47c7801f0a42147426b8f97026a06346cb812b009e0d540218e66809f20a46554043843601d46cb8033276a20a47c68cab0086035c0658f3b0dca3482021c423008a1dc4a43881b08b64e84a5d401f9cce007c27a8f8f09ae00c47cd8f970846010c0b0818b1a42253c42b93d88087010c61181248087007c089807d02b9007e09a8031003e045c08c818b07863e6c0ae80df083242b4ad691fd0dde0d745268713047a200201ac0f702563d8200fce67026a00c47cd8c2301e2365c01a804323720cbc00f80db227209142a389a6803f32ac690817f270232ac69080c50bbe00a43ca8793003e44147b08baf171a182c13140439cce00d46558d97026a308c0b0818b021a177c69080c516661e5400f8f610e0e22ba01ac0f11cce00c47cd807d031a04348448f890a8e14ec42e91cb1585007e3cf803301ce0d24095801f0efe107c24680f68063308c0ac818f026a4cc40418f611cce00c42c884f1267a365c01580e701de04ac9dc8f8f008a3e5c211801f006a01f4655401f9ec20884115822f044e013c78c8f3b1f3a3bc400f8f8c806b034420b87811f1a12e470d40318062010c01a8f8e808711fc0408d20806b00d47c680831ec2399c6cb8f9902664ed47cb403582b2020c7b080311cce365c7cc84c3006a3cec59887a5108204d47cb80cb283634847ce843d09a500d606b8f9680633e640188cab1b2e130c7338d9701d6020c7b08133006a3e3c02284250f0208ac113804f1e763bc47c682190b66015201ace6701d6056406f80831ec204cc09a847f00b6177c3c0821b045e2edc7ce403181063d847cc81331cce056409a818f00c23e3c02d93ed01ce365c7cb8031006a118c7c68043009e1e02018c0311ec23e6409984b92a46010c23f804f273e34843b9845b28290186733803101063d847cc8133008a109403090c90f422cc46cb40619cce02140418f97009e0182041c159031e308c4a2408181963e5a030cf8d2a461e3a02ec47f1a41013e7b08227009e3bc202dc42f1f2d014e0948d96809f3d84110822f1e3244a47ce4043808a177c23f8f8e807f03547cb401f81ce07241f082391846038c23a8f990856365ca91803f1ec204ec82e89371f123e3c02186cd1cce384c26e8179003e4baa021c32d0bb500fe1a480230056140c9a84035859e4862008d10510e1002e11c82f0800b18d44a44003810600145cd8c1300062dac5c380ed02c6002c594808700b9002e0028b9b00062dac5c381631826035402786170c3e002c3da8af5266a1eec3e78011181e11fc60c853b0ace4ad40a64011982600145cd804f15ea1eec40d85a70b4a108c203400b8f7a00145cd800316d6058c60980d50355001601f8c0900a6305421d8c1300062dac020804f0b52169c09e8b8701da0014587803101a2021435a876d0f361e1c0058b2901b601fc10d87731692108c9c892191be2303a005c00316d603b40bb805c800b2d240298c1501be000c5b58b8701da010402785a90b4e00cc00284b901ee00443cd87a50102021c4288b290016306414e845b0149002e2c880352711) (ReplayFast.packedGroup 6 0x18440e687470e720394a74404da6a21d3c382804c8217199c0864105897203cc07b866701ea2d0c02d855b20f6541c2f485ff02060414085810d94fa0f7c4ec410b8dda1b6438f87250b4a1b746eb88b3112612745df8511097a12ec6ce41058dda18242ff85e90e4a0b2416682cb1fe2016453e8a5709f642c42ea870b21ed040e07980f70cce03d45a1865d00a6016c2ad8739070e1d0c4588ff501f641c453c40fb94ea55244e840f780a62b3207acb4300a62b34029805b075629e2079d5d300a62b22036c1db0ca21b5c1258389059a20144018b170fbe1fac7f7914f144e01b417e842d04561712077c3a528923fdc43940ed8b4a19ac62e40e780a604fa067c721019d014e4338052818b166c02d40539ffe1d94a2680530a56170a029cfff289a031407380ed09e61d9451b8a93058a034c4e68a710a46014c38c83ab00b503b607380c51ffe1d9431580ed0b9628e447688f1154629cc62895d3139e2a9c83795f70d5e552c30d8a5d00b60d1c54e40ed8a9e0312074c6770d410316a6e80e9132e53747ff82c52ba61d94ac8944d15862aec51e8a7713a62afc5479549018a2012074c1bb0eca55f2073c7652b21038616088a30031037e05c810281630b5c15b91571fba083c058825c811b192c1c387df10b2023413340d985be052202ec05d0c6e0364129802e81bb0eac0a1837281ab214c8fa40cf85a20e8c06740d1801228d2067c4a30c3a096c2518848819b002451e408fa176036c060867f011e54ba065c17102ce339200dce4d1e5a3244797801b1bed0326275858a818f0c0430840c58fbe2c5c2d1824b07123fbc8fa914f04da1a1c22f957e8187116401740b59fe6275a029c52300a502be508909d015e282c2ad80b5140e030c50185630aba159402d40c3a136106c1099181090e142493a8598816b427450580af140e02d402d85630522280a05aca07015e02d4501855d0ac902d684e8291141502be84e8a0b2bca1d0450686df21be280a054c0a90d020b641c140ab9522153c55c40a985b20c341c182510e6a057a04dc8e91569021e39583ef04ae00ba041c363235d0206121830680fb209c24a4075893a2f52031c5ed1571016e4cc805b0076267202dc06300b614ac4cc406380b601f44cf8063114200244c08ff312d9018e7f2899900c6265c04089952a9601d2040d1b300b501f603e944d133101f602d89991ffe1d942e14063968a016e4c9807d00c6016a03ec07d0cba25044cc407d9332018c4c8899300fa2684a4c80a880fb018c4c8899313360f8c4b6807d132a127c36f87652b22260428689890bda02a203ec76500c626444c9899b07c625b4ac88981099a0b143ee834913120e1c3f6406380c6266203ac8671341018e4c9944d133e53740de4061900614fc1b8405d85c254f202cc9830801011654685630aba268a01dc7690076573c02e805900761da4163813b0089016603080590ed21a8a030c03b0a56017e3b4859e80bb00ec2958769249e4be201dc03b00ba13a4545805f0aa62a7c18d80612a42510a030c03b0ed21804351403b8076017e02e95d3155100ee02e84e91516154c54f876911b619d42b4803b11ee51944c5841c80bb13a425c95d329ba179202dc99f0aaa264202cc60d0c1e050202ac5eb0b5d014e0dd909e809f0b040314001873a2d3400040478e461c0a022c0770199010e1d58470807f1b141eb401b89b6006a002c62d000900de393812e806b06eca75403385722292018c72b03dd00ae37582da803f11240b7400d86de079a005c71f03bd000e31781b28003000c7cc80011c2600343ad84dd1f1e0174040800a801b002c02c80031f32365c9998e668017000c7cc80011c26365c0748041001600349a48f96801b00047098d9701d2048400580f70f4a21040018f9900be146a005c003006a3e62001c0011c26365c07481211842000c0058eb3007e007c006932b035a1eec3de87a70f3a222c98a80f5093e1b64165834b25763d843f4870f05f608a47ce400d80563e5c00f800b1d6600fc0008e131b2e048421184311f1e3e740d687bb0f4e222c98a84d7001900ae00f800b1d6600fc0008e131b2e048401987f8803f00dc005c00b0002384c2c88f9b003e05ec733401f801616440dd8f9b1cce14eca6e89968017002c7cd80011c26399c0bd89990002384c0058f9b1cce05ec00f8f971b2e03a409080311d6603dc70e90cf0f361e8426f910d0f4e3e3c21b802b1ec20c5418b8f891e320644112893b1a4100c60b080e901aa4caa005c01f1f2e00047098d971cce002c2dd8eb28017399c005801f1f2e04f40188e670002384c6cb80e9024203dc867879b221a1ecc0228193032a34847c4808700860e8462440458002384c6cb80e9024203dc3cd910d1cce057498694591a4100c60008e131b2e03a4090804102c205dc0bc8d211f124c347f08b85195611fc00c8f6101a23e3c11593068017007c7cb80011c26365c0748121008200c409e80451cce05dc0bc8d211f123f845c2829700323d8478c864d01ae0c5c3c080f71dd6107c00587a0808b00047098d9701d2048400f80f70f36443401882711f2e399c021939d1a41010e06593288063007c7cb80011c26365c75980d501d204844f480f6803f007c01880378002384c75981631ccd00c600f813d02c2015a00fcd97003e)) (q (ReplayFast.packedGroup 6 0x4c1a0412d802624d2095c013222904a6009886a824f004c5a6412580261082090c013038d047e00985e48233004c56f41178026459208ac01315f9043e00990fc821b004c3b5410b80262b42082c013121d040e00989dc81f7004c54c40f78026244a07ac01314cd03ce0098a0e81af004c56a40c380262be205cc013150102960098adc8133004c56c408b8026291a031c0130cc501460098aa8806754d404c807900261c04394845300660264a7a85690afe1dac9c586850e1a2514031805b0e160dd41bb805112ae1e4425985cd0cae4b2c1ff808b16722e14a60408b88fe02949f18325270604ec04585dd12160a92052c8c9103e01dc03d913103820c9408786c306ae07ec48585f30826440a04cc013073a00ca044c5a10982130c6cc407985724044287907908ae116402cc2e7005d01062b48598806700cca7a80410ad6160c03c81588083004c3b5859302b100ce01984570966152a019c0410d2e1a4c394803308a6189a019c0330082022439483d312ae12d4017824f00b1022634b86930e521164313825300b358740ac4041802600cc3b4875f0e161704a2f8b4d008201640448325079a19dc1508b8502b102263af876928be1ca43808089163205b44a280f281130d7c394817321de16dc475894b064618f202cc05b00831c2c2c085f90a9100ce385804100b217e40194059918a1a4c11f84530e610106385804122620164163815880b312d42fc854a8083026402c804101ea022434b8898811319dc2d69277053e4b2c11a89ab01110266020875f013102260ea93830276056202cc01301ea01044b08677169a44c43af87290e021c2c17489570c82016425980c30b8e00bc31392f10d2e022404cd4d70795022687780b90112261404c4041802603d45a691310ebe1a1439487010e1a1c2c1e483131f023e1c7c180f71e6a035c05282e912ae248c25988691c1a010409386750fca16b41fd860b07fa3dfa052d131118a00b401286750fca16b405283fb2596026207bc8c5294503d6462870b0b8208fc07b891101e903de009870b0b8245c409b9131058e2d343b48729096a255c12c863f0c5a0ccc142816d033e266207ac23f118a1ca41748957096600bc12982be81e703cc07a8175030238d207acead02d2398a079cf851cca059c75840c387ba12d406140e780262b2a072c0131581036637a87fe81ab0dfc50240d384261662055c013093500060098000813b004c55a408d80261bc2027c0130ed6013a029c65b0cea014a015c02b0a11014e8a98c950c8500e63108182802700e40298ab90026531c548839b2b4a2b24004848e80df19ec1038411171201fa034c65500d1004e0298013147d01b635f87070611018e2bd8ae4808f04e44a640398072004c0238053147d011e2f694f50b023ff4a29959f0cb2018c0298aaf14f22b345628ac908de298c36f85a30012420455088b3093e1b540234063873647f2030c93d05c60b8428340558dba015202ec2490fbe1174319404b84de016a01cc7592a35004e02989d500721d6437495d303f245f40378ac90732004c562839f0e3229e201cc03929ea014c02e8ab920060e1ca8e804b01ce016a02ec05d01ee1c7c029804b00b603cc030856115222b142a78aa100c629e45a08aaf0dbe128caa588b301b212fc531406381ca017407b804b00b601b4aa4406180a62ae202ec0e52ba6197407b80530096016c01c805d1572018c564836904965524333917d27f6201404689630df90176025805b16864fec1c380e68097027402e803900a603dc03095d313aa2b241c4866700962b1c0558aaf033a554c53140ab8b4a014c4ea95d31592192c12584a3069e2b1443d90b51521012e02989d52ba62b2447e890105d6085c55786df0aba0684503867d1186012c562406180a62a84ae980f700ba0b341b3803900a61b6425089d51592092c1c4864b0cce554c5318061158e30e415b8aaf0d321ada030c7230b4a1b743c1833111260182031c05300c629e202ec05302b629e2025d06f2a9500e602580f700ba156c029890111fa2754562815b14f241bc01c8ac703a2161c5648753155d00e602989d5120223f401c405d80ba014c5a18a7880bb03dc025855b05d6014c05580d501ca092cae990c715922abc563864b0946169402e887b01a5017636e81a107120b3432e82eb0e4a42c4a6690b501de0cc436c8a5d14021bbc1df86830b120174385907a81cb014c4ea40d58b0e012a055c04b013b014ca9a8ab88097014c5668053009617b42c68b410b9654742f680530155012e079866700960c3c02d855b01ca03544e58a7b0dae076c07a88b52042579486b8a57073e02740858071247e221c2f492aa81eb03cc02d804b01ca035453d89cb162e47d42f491f70fe903562ad80f500db199c029880321c622dc810890113aa2b1403680d481eb014caa489d481cb012c079805b01ea22cc4588ff501f6039436f849f0206552428289d68207014c53c40f580a629e43338053075657f455740e580a6016c5a380e4809b0bfc2f0404b81e60bac029805b0ab62d0c07a80f7009a431c0858dd711623fd402580e594e655244e7404d809a040c13993fa809b040c175810501ee1c7c07a8b430cba03cc029805b0ab61bb4026810b0b4a1b746eb88b301ca0b3453c40e58db20bac3928893093a) (q (ReplayFast.packedGroup 6 0xf1404c4185964602620c0d517013105fea7e809882f71f9404c4177a14602620bac7d30131056e399809882a34a6404c411da592026208dd0dd0131045e86f8098821b1a1408b40eb90da026206ac31b0131032e83680988183181c04c40bd8d0a043205dc601013102be3af809881371da404c408f8d2e0262044c6770131021633a809880f719cc04c40778cb60262035c60d0131016634282c080971a8c04c402f805e012c3b48a06809722ac5034037a2e601ac0dc8076805f00dc8ec8037005e12b4502402f8006284404c80f313da00dc4da8ff311423f9445386672022552c50190a713e61b84165873d0ab6281c0dd91812ace069450580bb0b4a00bc5c78415124a280201bc00301320e7c07980af11621dd401b89ed1fe626d201bc0f3001228042a880d4804b112459394b1261a122c33d8fe32925007617280588007000c4338a0702ea219c090801d004715fc968401d803a43a404c800f0776219c37481330062404405e850a803b219c5038003800609c4160401b866e1842001c003013206043b082710a59000e02581610112008c01b827103021d8400e874d00960584011930102fe02241b380990006023c0a9807b010a06140bd802519ca353c58c80db0182006c06582f51c85021669f8dc31c0231ec0758b310a7602140a8402582c206140bd8ce51632036c060801b004a08440bd8e49062e28ca03dc1611c06395c6c28f5700f62c6406d80c11662006c01280cb0f46084476f87fd1e160bd410a408f8302012c0bf801d0ec2024c1cf8df90c6205ec727407b82ee380a001c76102c21d34007938900060b9417383a680071cac0014023830200743a6804b068a012c0b0827103c6012c0b08089030200743a686e90e5605641ba86ab09fa121a00ec04b003a026c00e808900960584138830b1056046c08e807300450076025816103021d8413886e90e56026400e930d01b6023c2c295310cfe1a6c060800f0c5a070483c807b2166056a00ec0890096058400e882b242505fe8ec81810112012c0b087610e561d34041892102fe380c1a2808302c2070406d81779a2a05dc72b417f82c21cac0418921030e062c0e080db19aa05fc6e1418b82c21cac04189210689061e0b0872b010624840c2817b068a020c0e080db19c9060643382710dfa09c411b417d9572154c07340558c8a0152026c6bf009905ce33a898a82931d840a4403f85ca00fa0afd20102bd020e1ca808282e30ec40e1416f8ec215c20b5c3d901cd055638f81b08133026411d8ada813305ac553818102de05cc04c86af14fd02660b7809902aa29fa0b7c17102e602640b788b10aa61dd454b90b5159e1cbc1c389db1fe647f4522416f82e206040b9856123d605ba02bc65f03d2015a0b8c17116822b240b9809902fa29940c3818102e629fc0e28ab2830f42d40c08a650dc205cc2b0809923e622c43ba81870316128c52280b58eea1c745d180b4831702645278ff313c5061e0c081730ac229948f988b5162e026416c8395061a075c56781838b7a0f843f9418182d62a9c56481dd00b505f62a98a9682f31c747f992bb114105d62bf90ba82e705ac55f8aa71ff62b220b8c16b154d0176044810d00b905aeb05816a82df4804506416d8692144c629416b851602620b4c5ff0b92521431294ec82cf0b5c37785e706b612743ab834281931bbc82a91e701921d72011c023018105963158ac282c7022c08181db0215057e1c094ad28ea0ee480886bf04a220bc395950f006a0fbc83b86950b9a0aec85f412b825602e20adc44f023105561c689da81c7038c06d8472829f0e341fa4021849e094c01040b78d0615bc37d8fe9221202dc201840f0bae07dc17c833e8167407405940498aa22eb2002c72b0fc251dc0248004829b06ec1ca815881d31c9c3af886d0cb61124074414b801200020a4c5750b2d04fe830820082771bb4291856f0b3206ec80b81408273154c4e940cb804a07b2063c1310762480407940b3a15a0afa02ec2c10dfa0062008c71f049219a4156864b1fe61b4ca2e88a9232209543ef87e310b21ab436e81d90c6609f40d3869100ba4f7c00888ba815309341d4866f0e7d026e0a580cb013638ca044c08909720edc43380790265026e0a580cb02fa33c2049c86501cd02261db88670a7a2a8203bc681058617ea035c3950151019e3b0915880c71c5c00b871080af558c1f64041872a47f2019c25f01e900b61a881268053045c11b40178e1a4a44014870b0082005c1b480250a924b440ab94a70bf1005e019837f006601043af835b002e16041e540178b021c343808033005200b4020875f06c60d6c3948921130a015c063854302ae2664550801701124c3459a846b0165015e1b1805680831c340168033021a1c04014857f06fe1ca41b1835b00d60d841b492712a6219fc1e3824f1132010418281e900ce018c2348aa1025a1502020c24f2a62075414b852480431ca43308020805b1c34020802988a61ca401983632a6a0d84380870b012600b401292710042190404d8363038201dc0128029029e023423b836f2059026e2c985488127152ca9a803301360d8c58c90e5029e0d6c380870b096a12cc01780930c521704129810d078e54c204dc59306d1004e009809a826f004c3364135802618ea099c013051904c60098320825f) (ReplayFast.packedGroup 6 0x52148c7834d123103be022839f00da40442a686c101a603bc4178507024103be0368045073e153429584ce81a7011439d887e808b03bc545804500b60454004805b29ba2a3c0dd806d01f6044c08e826117ba511c2ad855d0db61b7454684f701a629b208ec0fb0da6031208ac06d0e7602f408a812080331cec05e806d003241dcac4411580f20ee40d09589003101160778a8b00120114929855b01f602443698a36812303ec0898260808b0114af288b10eea03bc545800901f628dc04887d4808b05840778a8b0ac201143bb8ae281df03ec03680ef0ab6045402d85510ac62a345478329054504562ad80fb0da201b408a8a8f0f1652741c3944714b504562a880fa81df03ec368806d0aa209841c38351151d01b60368a7101f627fc8a889cc80db03bc03694dd022a2a342ae8a8e822b0474077806d29ba016c2b08a8e80db29c407d806d00b604540a183ab1fda273208ac11501dd01b6036827f01dd0476ae5806c81df02340368061024101b652d8a7101f601b48558a3680db03bc01d806c822b537454740ef80da0024a6e811e80db03bc04681212522129c036846d271503be4e68a7101de296c1d280fb070e512487188b7259a0b442ad954f151600ec929812081df296c1c380ee822728dc04880fa820f24b41db858c81db15fca7a40bba49a52ca031c18d01761bac20184e100c5014e03b811d00a503a605d804a819305dc2c280af032603a402940c381860324433826f05320d9c1e380e901ea154c53540c390ce09bc581829906ce0f1c0748a8d0aa6030a035c1cd00d60692064c4a304de016c0a190010ab60a641cf82d121221fbc41991fb02da2e0a058c57f02ed02a604580d703ca0272040cfe3090a041c3e4407d817a0002037c6bd0d9604fa021c4bf0215001e003852b017900a60158000803f00a400f92010001007e014801f240201ba00fc029112e0294333804301ae48040a5801e808700a444b80a502c2010c03e9059025d01f661580c88087040c0148897014a03dc082839f076602e40a5805100860394a6e80e680871694333909d116a55fc42c824b11621b7432580ed0086202c16a82d30ba616bc346844508460acc03e401f912e029405c83ab247e3f7410780a901021ca400f40818806029405c83ab003e231c04e95fd0ac61b7c459883502cd007e21c80b905ae029407286af0266047c1c3835901022edc1488b210146007a054cc2b016101be015805b029601440148897014a199cae582b7013a045424f806f0e7a22cc41a84e280df1574073806f01c9011e023819e80df15b4a688549096a06c2027ca01015622f4555402b80b6077c015804f00de03fc1e489f70152082454186d106b6044c2a89535131d044e323839f17ba558436f88a910b211ec2f4813714e903fe0a68059017a14b400c40a9855a272a037c02b00b60ee453c805b2a6a00ac027805b077253ec538855314ed01562a88a72809f00ac02d804f077202e2027c05b03be013c0a680b900570d9c0ef8055017a016c015804f029601bca6b805101ca153c07d406f86ce077c02a80bd00b6052c0d7813280ab00ac0ef839f00b6044c02a810d05620ab41df94fb014a03d496688b30fe222d4333864b01f606ec052824b01ea227416886e1020a0d9c2bb95351f4e039407f839118ba051c0a2831f0b4e16a43b740558056077c05281130056077c02d953501ca015407d80090a9e014202ac57706ce0e7ca7d83c901e602a41c3818906b2042c037805501ad02a6125864b01521f6c441826b04ce069c04a81d70bd211dc27c94f30406179a0c4c1bb06b64794949956503d20fb2089c1030057077c1cf805b039607543338231001200ac4e381e7073e016c0ef81cb03aa199c11889d480570efc2968009077e17bc0ea839f0da20b5c1b3835b005615542a881e12b1100ae33382310c8e22f413091910ab61b7c36e81891376148c089802a83ab0e7cb1d83bf0012277c555955714d1072e0ef81e313be016c0ef81e300120e7c0f6801903960a0c14383bf00b62aac368954f0aa20eb416482d114de2b0c0eb81d506c907b6004805b155602f42a885551586531454d41e38cce0e7c118864706ce016c00489d503da271c1df81ef03e215542a881e283e3199c1188647117a26d20f7c367015622f44db41ed8cce08c402d81e7939e199c11883670da215442aa944703c727340f0d4c5131d077e13a805a83bb129c94892532716119c277846c83b31ca415c817483a701dc2e741d18dbe157436988ce82931d84393826f0aea06140078148805b0e1c0164099877a026201bc0370131000e342800280bb1a1402e404f8d0a013a0afc15f0131038e071809881d303a404c405f80be0262014c6850051014e029809881c31a140704087810e026201dc03b013104de3428136814f029c04c41cf890202620e6c1cf013104d6342813483971a1414041c9852a02620e3c9510131070e2fe8098837b0d4c04c40f981f202620b9c173013106d6239809883671a0404c41b18d0a18120d6d4d9013106ae2da80988353134404c403f807e02620d2c2bd013106863428396833b0fdc04c419b854e02620ccc33d0131065e1478098832b2bbc04c4107820e02620c9c987013106464738098831f1a7404c4015802a02620c6c6710131062e8618098830f)))) (q (q (ReplayFast.packedGroup 6 0x5404012403d800600f2021c003216e03fa01ac003006a00f655b84a3001a111c007800313be003400490b5149216ac56985a328ba05e4508920114d100d600780030a7200d42c6805b0ab60034323804313a2011454e8009216a28ec2d5838f28c2518c01e920114bd010e0068667000614e401a858d00b6156c2a8914b094622d445988b10eea01244e78ff3008628e2024c775162e1b7c006800f0e3a002485a85ab119e00cc4e189d711820bb40c14033801a1b7c004800f216a16ac4678387106a199c395871d1fe629042d18b73112617a432482c90fee19ec29586eb29da184438b8403066e13941be8101064a00ca01ac003001a15dc4ea8acd155e199c2a8914b154222c400487751fe628fa00fc00d0da21b4c0688a72800f0d9c007800d0c8e007c13a80350aee53ec0dd85990b3a001c02780458aa2003201ac01f04ea0d9c29c80bd029604ca00fc539003e0024099801f00120d9c00680350aa202aa01ac00f003e0024006801900b61abc223401f80b6050c1b3800f001a049c00f86d3059a00d400c86af029e277a01ac05b003e003402d82cd0da6050c0a789d4803f28fc007800d1386006452486670c9d006633f816f0291003e00680110aa60064007886715710066007811f001a003c00881390012006402d800d0092003c008801f00b203147f988a11fca01140dd8aad0ea6156c01a80070b3100d60a5803501c101660078120803f002402c801900b6007c49c95c700f9007e00480190092003c008800d0242154c0628a61003e1b2202cc00f002200342a9844a8033003402486670032003c0088553153e03344e98ff30c9e228453b8fe50b6257745308939155901462a980108093003c0088ac3008b154c006401f958647340374019801a004e2aa8010801f2d1400c400d81ce0124007800d0026007c021c39505b201048d1401f8026003402d8045013a003c05286df0cce02e435881c5070e47f407a4013801e0294022809d0cce019c009800f014a011404e800d0116040c02d80dd0172199c45a8b170fc6007c06b92010cf603cc08683b1049209ec0fb81a3291a17a48fa810a803f22d43f18b170026003c0528045013a0034045810300b6037405c908b0216007c02880430a9e0ec4008867901e5010e028800f014a003402d8045013a022c06e80b90e56004c37782df1fe2040c29c86670a9e004433c83f3299a197c079810d096e48cc124827b01e2028c0fb82f90685007e90090b501e601a400840138206022c006805b008a0274251800f014a01b436f86670e3e041407b80f50262004c62690210596144c45a88b30fbe1fc441a8043063a13941a4834b21da10943a780d7015252fc028906505ee0bcc85a82b30022025c132400d837615dc00680110a9e434c028400d8aee003400780a5008a0274333914b116620d445a88590fc606ec0b0806d0dbe041407b94fb020616742cc80f3021a0164325870d0e12069c43a80651d3e205c48b8431024500361cf800f014a011404e8667229622d43ef81bb00da15dc04886ef018e004422494fb0206007c2cc90d3017603cc0868059025614d4299870d0e12025405180a104922fb49fe807f0c6e00340b1864b04d1031e0078091073e06ec2a780510fc251e40954045801e0294022855b01ce148ca6e80e50ac2016c0dd859881230294087803502510116073804500df016c02bc52307150116081806f019e031c05c824b29ba039429180910c96003c05286672bca1abc45a88b1070e049c58b8ff500120d6ca7991e5008a014494985e903ae00442dc80570215033e00780bd003d031e037893900a2058429194dd01ca153c008856f0892561c59380bb082a02840a9926f0ab101be081800f014a199c07a902111623fd47fe80e503d602e407380c70a461bb404186e300de04ea063c0e70a4646cc07a808b05963ff4072800f014a199c81088b30dc21c7c02884a10db2010c8e3820b01ad024600780a501ce148cac381bb00b6031c097400f8dd21ffc00780ed0265003e00180b90206092c004812701160b34088873b001e03b40728275216a016c08591e3100a2c5c25584d480db15740244067a2960126a6e80e4801f003c0524045a30e3172007c0e700ce011400785790022036407a81f300b60e7ca6e8761013a004c07286e70abe110c06786a904b5011637987ff01cd0066a6e808c8023004454d886715210046548803b008a03ec00c8049002203bc0dd806d073e09841c3815880db01b402280ef002203ec00c80490c8e199c39d91d90226024435286df151a429c2b980d310fd004600880ef822a0112008c06d008a156c0dd80d300da011439d80ff00220ed4a614011808a01b401780fb0032012439d81132ac222847f290a510fe28c400889c681a706ec1dc94c2808b0114a6e8a9080931b443478544808b016c00c80fb15262a3c367856101a6296c022884500920984004811281a700645498a8f00b61c7c37085b11166048408f8009146e14ac25f91b309462a32022d20100d9006603680450032016c1d788452402296a00cc06d008a0e7c07d866723b2044c0778a8b0da255844508fe50032429c54686df0aa21a24547401980da034c01a801900da01141cf80d328ea1afc07d91d9022603bc54586d12ac222a442c90110c8e0aa4a1d847b0bd2) (ReplayFast.packedGroup 6 0x1acc4ea803910f90016001800d000e19bc0738aaf157229e4329855d000a0e1c04993fd238649bc16c8a63073e533caf480d5116a029c5634005801a2ae4557855d0dbe039c00293f5147d00162a88aa1000a1242004cab9001e039c00b85510002003c00a8aa113aa024c00493010b1a269c51f817d0022054456281f503b63bbc0a98180802f000400a80090b1a020c0e090e501b606a200ac00d00b62ae453c83ab02862abc30c812d06d9003e5a08132801b2b34000c00302ee1614075826f002a0004006800f078d005600080030dd202bc006807b002a073c388807300d5005600180b1015e0e14064801103e6030c03d8015153e155400180b101c90056298852f034a01ac0254001800602bc00a838500010056006800310ce02bc13780b1078e002498081bf0dd2001438a400f800602bc43380b10776002416c8395295206cc1c1400d8006219c05883c1015e0032004c0050006017c00a80030012003c090401580122a84001858d019205aa007c0770e56032c0ad85cf261a06aa004c005099e000c19b817f024100163958003001203ac002800f0a560062007c0050012000c01d80eb0e5616340e48118800b003c00180092022005c37f8031003a005400d8004803b0ad403b92cf010d006e00b852f0e561bfc004854d0c221f84018870d0e12404400191d908a206e40af80850e5613240e3815d007e0de4047913d009a007200bc70900120054001815f01d60214856901d0166065c00281b7222630fc0ce847d0331001637f872b02b2055c59a8005008d0026001801702be005400486ff0036007c008401b8e56000c0cd817501660dec00d401f802e00540be4009802e000c04c8008803b03e41f840178e56000c00b809b015e00662c681c90241005e00b8003010a1cac0ca801902ee06140b980110b3a269c00e888d010a2cd4abc81b4803b021442f818d01010066001803b0006005c2c680c9003202140ca8b35055e004408391b91216016a00cc157002f000c09e80170b221d24872938901d20f6c0de40178006038c01d950c802b000c04d88aa801322ac0048003002a0304001817d0316004200ac8ab0006057c01b802f02fa00540c98010802b2b340738aaf147e298c5638ab90ea215742518154801f000c0af88ab001b05f402980108013000c0af87e1076a51dc16f80b3203a3b6400a818e800f00bc4fb4003801a003c0048003002e007c003844d219a0d44968850f29ba1fec1c3855b073e0ee41308134800f002400b801f0006001c007800d0c8e2b0c4e9866700322984370844b147a1b4c7f991911152009c58b80df28ea20bc00e94cd1576422c8fa8abd0bd219f4026401f82c200ac8ec40198012000c0038ac30cce274c00b81610e56003c0068647214e0b7c9fe94772402017455680c50896091c31a8a052c361b7c369945d04aa1a9455d87e10dde075c2ad83f302d2458c88440178012000c003800f001a191c02d8019003e02f401282df002e2b0c4e98a3d0cce3fcc45488a121c221647f295dd155a008c1cf897100e202dc55e4023800e005c006805b0012000c56189d3003228f47f988a11fca577455686d3004a008c130909d0ab630e455e4017804a003400380190012000c00f80bd0046003c22690cd25a2143c00b87fb2402156c2c7839f1252558413085e91152277c43c8a10804b0024001801f017a5374006800700320024001802300b62b0c51e8a61239a1b22011c02d0895007e00c80090006003c006801f089a43341a892d10a1e1fec1c3855b073e0984a6e8acc803f006402d80090006001c0068ac313a628f40708ff311423f942d8920114c10066004800323b60104004c01f0066007c00680190046000401288c70296199c004864f00b600a4a6e84a4804b003400c80230296199c0048025139e212c52e4025804a22c43ba800d003e00249138033a9ba2752012c00d0032199c007801f001257dc4e3864f035e016a00cc019159a537400f4023803e0064a6e80bc803f00640038ac30cce0024006801f0032001c5618009001e0eac257805b29f62ae200fc23113a50066003801f11f21c9c004800f001a191c00c84b9019a4a3433f820d157602b44e94019803e04cc00c800e803f008c0074009800e29dca6e8a78800f003c003802514f2002400c8a828013001c012800d00aa001c0128009168229d2004c033001a199c0038025003e191c36f85510d4a29cc00481268067001c0128a790ab615742b08a7500b606ec3324025804a2d04012803300b6011402b8aa0806700d400680330c8e15842a887fb1472273c1c7946128c6178a019c033006b0e4c01240338006277c0068a491fe6000c5248033001e2b3401288a9162e29244ef872b0a72148c33c8ad302ca3fbc1f583e1228500ce001800f13be00341c786d3142258ec1248ff328ba0954454810915a500960018539001e00342248035007a0094021803313a228ec3698ff3071e22a445087df1fca013c44d90b703760124017404f801e003422488cf21ae1b845588a5f040e10449008141140601268698633012a02ea019c00d0cce15448a5855d094622d445988b10eea012451c89c300660312024c7750dbe00340078ff30faa273c1c390b5009202d402d90af138d010e0068aaf0126074451f4025806a002400784490086)) (q (ReplayFast.packedGroup 4 0x2ae407380050006074c02840078002002c02d869f00060034007800703b20232007c001159a001400186e10dba298c08d8ac6800f00040038a3f14f20b3409280e70da6184c566400d80c200040058729001a119c03c835106ea0faa006c00114c6001c51f8acd01ce42ac53c4007800e002e00595ad1541002e0018005030e05aa003cffd000e2a84002872901ce000c044800b0dde179c259802102f6004a005c001000e2a84557849f159a1b7c02d86b901ce1b44002950114f20eac394871d0006298c1e5810105a2471c56386eb00c61aac4198b711121001e00081dc800b00040038a3f140e2b34073800506fe0032003c001140e2b34003805b00162abc0b888b11fea0ec40738005000647b453c81d908ce0232005cffd0009001e002857d0002003c53180e7002228fc3698007158e281c5668005155e01d4005400f801e149c0024011801e0dfc002400f8002003a006c00d14f1001e0008007001f29e45038acd01ce00368a889d4800f000c4ea8007158a168c00080e70ca6281c1248005159a19bc38e800d115222843118fe508821a2484386df155d003607380051fe60dfc51f40078dd603540e1819127fa4a5a002c00f00060024003800513a9001e006800106ce1a645578ab9140e1b7c2ae866f0e8a22c40968ff501ce) (q (ReplayFast.packedGroup 1 0x2ae456680e7092608c4458866b0e822b1c2ae8117155d002e0008acd000a000c0058a79013e0eac02d811b00b201dc05f95cb035a11e407e400b800e) (ReplayFast.packedGroup 0 0xc01d89d50002001400180070012057c53c800f0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32286 : (runProg 6 (evenMask 217) (s32286,get4 s32286 0) p32286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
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
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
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
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h48 h64 h74 h77 h78 h86 h96 h103 h104 h110 h122 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32286 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3591,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z942,(R (R Z5237 u32 32) u96 96),Z942,Z942⟩,⟨Z1764,Z6526,Z1764,Z1764⟩,⟨(R u124 Z2697 124),Z7233,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨Z175,Z3823,Z175,Z175⟩,⟨Z1156,(R (R Z5519 u32 32) u96 96),Z1156,Z1156⟩,⟨(R u103 Z2022 103),(R Z6763 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2847 117),(R (R Z7396 u64 64) u77 77),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z512,(R (R (R Z4443 u32 32) u48 48) u96 96),Z512,Z512⟩,⟨Z1315,(R Z5818 u48 48),Z1315,Z1315⟩,⟨Z2233,(R Z6953 u104 104),Z2233,Z2233⟩,⟨(R u124 Z3085 124),(R (R Z7556 u64 64) u104 104),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z721,(R (R Z4939 u32 32) u96 96),Z721,Z721⟩,⟨(R Z1497 u77 77),(R Z6232 u64 64),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R u103 Z2442 103),(R (R Z7112 u74 74) u104 104),(R u103 Z2442 103),(R u103 Z2442 103)⟩,⟨Z3355,(R Z7735 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3647,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z978 4),(R Z5297 u48 48),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1822 4),(R Z6567 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2735 53),(R Z7278 u104 104),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3873,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1178,(R (R (R Z5610 u32 32) u48 48) u96 96),Z1178,Z1178⟩,⟨(R u57 Z2089 57),(R Z6828 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2909 u104 104),Z7432,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u4 Z548 4),Z4478,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1368,Z6044,Z1368,Z1368⟩,⟨Z2273,(R Z7000 u64 64),Z2273,Z2273⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7621 u104 104),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z753 u77 77),(R (R Z4990 u32 32) u96 96),(R Z753 u77 77),(R Z753 u77 77)⟩,⟨Z1564,Z6320,Z1564,Z1564⟩,⟨Z2507,(R (R Z7144 u64 64) u74 74),Z2507,Z2507⟩,⟨Z3417,(R Z7782 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3732,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z5346 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1871,Z6634,Z1871,Z1871⟩,⟨(R u117 Z2752 117),(R (R Z7306 u64 64) u77 77),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z328,(R Z4094 u48 48),Z328,Z328⟩,⟨(R (R Z1230 u86 86) u96 96),(R (R Z5630 u32 32) u96 96),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨(R u46 Z2147 46),(R Z6884 u74 74),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2939 121),(R Z7468 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z595 u74 74),Z4592,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1390,(R Z6114 u74 74),Z1390,Z1390⟩,⟨Z2321,(R Z7042 u74 74),Z2321,Z2321⟩,⟨(R Z3234 u64 64),Z7664,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z809 u96 96),(R Z5072 u86 86),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1597,Z6370,Z1597,Z1597⟩,⟨Z2599,(R Z7173 u77 77),Z2599,Z2599⟩,⟨Z3472,(R Z7821 u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3778,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1090,(R (R Z5435 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u46 Z1935 46),(R Z6688 u64 64),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2787 117),(R (R Z7352 u64 64) u77 77),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4318 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1276 121),Z5666,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2210,(R Z6916 u64 64),Z2210,Z2210⟩,⟨(R u57 Z3012 57),Z7510,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z705,(R Z4652 u48 48),Z705,Z705⟩,⟨(R u124 Z1435 124),(R (R Z6168 u64 64) u74 74),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2417,(R Z7080 u74 74),Z2417,Z2417⟩,⟨(R u124 Z3296 124),(R Z7696 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z888,(R (R Z5150 u48 48) u86 86),Z888,Z888⟩,⟨Z1712,Z6442,Z1712,Z1712⟩,⟨Z2660,Z7199,Z2660,Z2660⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3596,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z954,(R (R Z5241 u32 32) u96 96),Z954,Z954⟩,⟨Z1789,Z6537,Z1789,Z1789⟩,⟨(R u124 Z2706 124),Z7246,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u65 Z202 65),Z3829,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1161,Z5583,Z1161,Z1161⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6800 u104 104),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2871,Z7409,Z2871,Z2871⟩⟩,⟨⟨Z518,(R (R Z4452 u32 32) u96 96),Z518,Z518⟩,⟨(R (R Z1337 u74 74) u122 122),(R Z5846 u48 48),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨Z2237,Z6971,Z2237,Z2237⟩,⟨(R u124 Z3095 124),(R Z7572 u104 104),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z725,(R (R Z4966 u32 32) u96 96),Z725,Z725⟩,⟨Z1505,(R Z6262 u77 77),Z1505,Z1505⟩,⟨Z2446,(R (R Z7117 u64 64) u74 74),Z2446,Z2446⟩,⟨Z3373,(R Z7740 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z986 4),Z5308,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1831 4),Z6582,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2739 117),Z7285,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z302,Z3877,Z302,Z302⟩,⟨Z1182,(R (R Z5615 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u121 Z2117 121),Z6839,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2917 57),Z7442,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4486 u48 48),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1374,Z6061,Z1374,Z1374⟩,⟨Z2279,(R Z7016 u104 104),Z2279,Z2279⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7634,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z758,(R Z5029 u48 48),Z758,Z758⟩,⟨Z1568,Z6330,Z1568,Z1568⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7152 u74 74) u104 104),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3424,(R Z7797 u104 104),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3741,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z5351 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6652 u64 64),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2756 53),(R Z7320 u77 77),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4120,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1235,(R (R (R Z5634 u32 32) u48 48) u96 96),Z1235,Z1235⟩,⟨Z2156,(R (R Z6895 u74 74) u104 104),Z2156,Z2156⟩,⟨(R u121 Z2943 121),(R Z7476 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4620,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1394,(R Z6129 u74 74),Z1394,Z1394⟩,⟨(R (R Z2345 u77 77) u110 110),(R (R Z7052 u64 64) u74 74),(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,⟨Z3244,Z7670,Z3244,Z3244⟩⟩,⟨⟨(R u65 Z840 65),(R Z5100 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1601 u96 96),Z6394,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R Z2608 u122 122),(R Z7180 u77 77),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3491,(R Z7831 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3786,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1099,(R (R Z5442 u32 32) u96 96),Z1099,Z1099⟩,⟨Z1957,Z6719,Z1957,Z1957⟩,⟨(R u53 Z2810 53),(R Z7367 u77 77),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4414,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1282,(R Z5688 u48 48),Z1282,Z1282⟩,⟨Z2217,(R Z6924 u77 77),Z2217,Z2217⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7520,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z709,Z4694,Z709,Z709⟩,⟨Z1450,Z6178,Z1450,Z1450⟩,⟨(R u103 Z2429 103),(R (R Z7089 u74 74) u104 104),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R u124 Z3307 124),(R Z7706 u104 104),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z899,(R Z5179 u86 86),Z899,Z899⟩,⟨Z1738,Z6462,Z1738,Z1738⟩,⟨Z2666,Z7203,Z2666,Z2666⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z964,(R (R Z5246 u32 32) u96 96),Z964,Z964⟩,⟨(R u103 Z1797 103),Z6542,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2715,Z7255,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z214 65),Z3835,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1166,(R (R (R Z5591 u32 32) u48 48) u96 96),Z1166,Z1166⟩,⟨Z2042,Z6818,Z2042,Z2042⟩,⟨(R Z2883 u64 64),Z7421,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z535,(R (R Z4462 u32 32) u96 96),Z535,Z535⟩,⟨Z1341,Z5998,Z1341,Z1341⟩,⟨Z2241,(R Z6976 u104 104),Z2241,Z2241⟩,⟨(R u124 (R Z3099 u122 122) 124),(R Z7582 u104 104),(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨Z739,(R (R Z4979 u32 32) u96 96),Z739,Z739⟩,⟨(R (R Z1521 u14 14) u32 32),Z6294,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2487,(R Z7129 u74 74),Z2487,Z2487⟩,⟨Z3382,(R Z7754 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3696,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z999 68),Z5315,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1837 4),(R Z6608 u104 104),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2743 117),(R Z7292 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z307 u39 39),Z3882,(R Z307 u39 39),(R Z307 u39 39)⟩,⟨Z1195,(R (R Z5620 u32 32) u96 96),Z1195,Z1195⟩,⟨(R u121 Z2125 121),(R Z6868 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2922 57),Z7450,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4510,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1378,(R Z6080 u104 104),Z1378,Z1378⟩,⟨(R u124 Z2284 124),(R (R Z7026 u64 64) u104 104),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3199,Z7641,Z3199,Z3199⟩⟩,⟨⟨(R (R (R Z782 u14 14) u32 32) u48 48),Z5053,(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨Z1573,(R Z6346 u64 64),Z1573,Z1573⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7160 u74 74) u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3430,(R Z7806 u104 104),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3749,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u117 Z1064 117),(R Z5390 u48 48),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6666 u104 104),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2760 53),(R Z7334 u77 77),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4202 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1248 57),(R (R Z5641 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2186 u74 74) u122 122),Z6902,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u57 Z2952 57),(R Z7487 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z624 u14 14),Z4628,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R Z1418 u60 60),(R Z6138 u74 74),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u46 Z2354 46),(R (R Z7057 u74 74) u77 77),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3259,(R Z7675 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5118 u32 32) u86 86) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1659,Z6410,Z1659,Z1659⟩,⟨Z2623,Z7190,Z2623,Z2623⟩,⟨Z3500,(R (R Z7841 u64 64) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3794,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1129,(R (R Z5509 u32 32) u96 96),Z1129,Z1129⟩,⟨(R Z1973 u104 104),(R Z6736 u74 74),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2833 117),(R (R Z7377 u77 77) u104 104),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4431 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1300,(R Z5769 u48 48),Z1300,Z1300⟩,⟨Z2222,Z6934,Z2222,Z2222⟩,⟨(R u121 Z3036 121),(R Z7530 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z713,(R (R Z4914 u48 48) u86 86),Z713,Z713⟩,⟨Z1472,Z6197,Z1472,Z1472⟩,⟨Z2433,(R (R Z7101 u74 74) u104 104),Z2433,Z2433⟩,⟨Z3323,(R Z7718 u104 104),Z3323,Z3323⟩⟩,⟨⟨Z914,Z5207,Z914,Z914⟩,⟨Z1749,(R Z6490 u64 64),Z1749,Z1749⟩,⟨Z2673,(R Z7214 u64 64),Z2673,Z2673⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,Z5288,Z969,Z969⟩,⟨Z1805,Z6557,Z1805,Z1805⟩,⟨(R u53 Z2728 53),(R Z7264 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3854,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1174,(R (R Z5596 u32 32) u96 96),Z1174,Z1174⟩,⟨(R (R Z2055 u39 39) u48 48),(R Z6823 u104 104),(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨Z2903,Z7427,Z2903,Z2903⟩⟩,⟨⟨Z543,(R (R Z4466 u32 32) u96 96),Z543,Z543⟩,⟨Z1358,(R Z6030 u74 74),Z1358,Z1358⟩,⟨(R (R Z2267 u48 48) u60 60),(R Z6981 u64 64),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R u124 (R Z3104 u122 122) 124),(R Z7596 u64 64),(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨Z749,(R (R (R Z4984 u32 32) u48 48) u96 96),Z749,Z749⟩,⟨(R u78 Z1536 78),Z6306,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z7137 u74 74),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3390,(R Z7762 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3726,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z5342 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1854 68),Z6622,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2748 117),(R Z7299 u77 77),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z321,Z4055,Z321,Z321⟩,⟨(R Z1207 u32 32),(R (R (R Z5625 u32 32) u48 48) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2136,(R (R Z6873 u64 64) u104 104),Z2136,Z2136⟩,⟨(R u121 Z2935 121),Z7459,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4564 u48 48),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1386,(R Z6098 u64 64),Z1386,Z1386⟩,⟨Z2295,(R (R Z7037 u74 74) u77 77),Z2295,Z2295⟩,⟨(R (R Z3209 u110 110) u122 122),Z7649,(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨(R u78 Z786 78),(R Z5065 u86 86),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1593,Z6358,Z1593,Z1593⟩,⟨Z2582,(R (R Z7166 u64 64) u74 74),Z2582,Z2582⟩,⟨Z3446,(R Z7816 u64 64),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3756,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1070 u86 86),(R Z5424 u48 48),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u117 Z1917 117),Z6678,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2781 117),(R Z7341 u77 77),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4264 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1268 121),(R (R Z5648 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2194,Z6909,Z2194,Z2194⟩,⟨(R u57 Z2956 57),(R Z7500 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R u78 (R (R Z701 u74 74) u77 77) 78) u110 110),Z4642,(R (R u78 (R (R Z701 u74 74) u77 77) 78) u110 110),(R (R u78 (R (R Z701 u74 74) u77 77) 78) u110 110)⟩,⟨Z1423,(R Z6150 u74 74),Z1423,Z1423⟩,⟨(R (R u46 (R Z2372 u14 14) 46) u48 48),(R Z7070 u74 74),(R (R u46 (R Z2372 u14 14) 46) u48 48),(R (R u46 (R Z2372 u14 14) 46) u48 48)⟩,⟨(R u124 Z3291 124),(R Z7681 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z875,(R (R (R Z5122 u32 32) u86 86) u96 96),Z875,Z875⟩,⟨(R u65 Z1694 65),(R Z6426 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2647,Z7194,Z2647,Z2647⟩,Z3506⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3800,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1146,(R (R (R Z5514 u32 32) u48 48) u96 96),Z1146,Z1146⟩,⟨(R u103 Z2014 103),(R (R Z6747 u64 64) u74 74),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2843 117),(R (R Z7386 u77 77) u104 104),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z464,(R (R Z4439 u32 32) u96 96),Z464,Z464⟩,⟨Z1305,(R Z5800 u48 48),Z1305,Z1305⟩,⟨Z2226,Z6943,Z2226,Z2226⟩,⟨(R u121 Z3040 121),(R Z7551 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z717,Z4931,Z717,Z717⟩,⟨Z1478,Z6214,Z1478,Z1478⟩,⟨Z2437,(R (R Z7106 u64 64) u74 74),Z2437,Z2437⟩,⟨Z3341,Z7730,Z3341,Z3341⟩⟩,⟨⟨Z935,(R Z5228 u48 48),Z935,Z935⟩,⟨Z1760,Z6502,Z1760,Z1760⟩,⟨(R Z2691 u60 60),Z7228,(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3593,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z947,(R (R Z5238 u32 32) u96 96),Z947,Z947⟩,⟨Z1765,Z6528,Z1765,Z1765⟩,⟨(R u124 Z2700 124),Z7235,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u1 Z176 1),Z3826,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1157,(R (R Z5520 u32 32) u96 96),Z1157,Z1157⟩,⟨(R u103 Z2023 103),(R Z6767 u77 77),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z7397 u64 64) u77 77),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z514,(R (R (R Z4444 u32 32) u48 48) u96 96),Z514,Z514⟩,⟨Z1319,(R Z5821 u48 48),Z1319,Z1319⟩,⟨Z2234,(R Z6958 u64 64),Z2234,Z2234⟩,⟨(R u124 Z3086 124),(R Z7560 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z722,(R Z4945 u48 48),Z722,Z722⟩,⟨(R Z1498 u77 77),(R Z6238 u77 77),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2443,(R Z7113 u74 74),Z2443,Z2443⟩,⟨Z3357,Z7736,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z980 4),Z5299,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1825 4),(R Z6568 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2736 53),(R Z7280 u104 104),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3874,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1179,(R (R Z5611 u32 32) u96 96),Z1179,Z1179⟩,⟨(R u57 Z2095 57),(R Z6833 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2910 u104 104),(R Z7433 u64 64),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u4 Z551 4),Z4480,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1370,Z6046,Z1370,Z1370⟩,⟨(R u124 Z2274 124),Z7006,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7622 u64 64) u104 104),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z754 u77 77),Z4994,(R Z754 u77 77),(R Z754 u77 77)⟩,⟨Z1565,Z6322,Z1565,Z1565⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7146 u74 74) u104 104),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3418,(R Z7785 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3735,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z5347 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1879 53),Z6642,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2753,(R Z7308 u77 77),Z2753,Z2753⟩⟩,⟨⟨Z334,(R Z4096 u48 48),Z334,Z334⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R Z5631 u32 32) u96 96),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u46 Z2149 46),(R (R Z6885 u74 74) u77 77),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2940 121),Z7472,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z615,(R Z4594 u48 48),Z615,Z615⟩,⟨Z1391,(R Z6118 u74 74),Z1391,Z1391⟩,⟨Z2332,(R (R Z7047 u74 74) u104 104),Z2332,Z2332⟩,⟨(R Z3235 u64 64),Z7665,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z811,(R (R (R Z5075 u32 32) u86 86) u96 96),Z811,Z811⟩,⟨Z1598,Z6374,Z1598,Z1598⟩,⟨Z2602,(R Z7176 u77 77),Z2602,Z2602⟩,⟨Z3475,(R (R Z7822 u64 64) u104 104),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3780,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1093,(R (R (R Z5436 u32 32) u48 48) u96 96),Z1093,Z1093⟩,⟨Z1937,Z6702,Z1937,Z1937⟩,⟨(R Z2805 u86 86),(R Z7353 u77 77),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u68 Z377 68),Z4362,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1277 121),(R Z5680 u48 48),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2212,(R Z6917 u77 77),Z2212,Z2212⟩,⟨(R u57 Z3013 57),(R Z7511 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z706,(R Z4668 u48 48),Z706,Z706⟩,⟨(R u124 Z1436 124),(R Z6170 u77 77),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2420,(R (R Z7081 u64 64) u74 74),Z2420,Z2420⟩,⟨(R u124 Z3301 124),(R Z7699 u104 104),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z890,(R Z5161 u86 86),Z890,Z890⟩,⟨Z1729,(R Z6446 u64 64),Z1729,Z1729⟩,⟨Z2661,Z7200,Z2661,Z2661⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3603,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z956,(R (R Z5242 u32 32) u96 96),Z956,Z956⟩,⟨(R Z1790 u39 39),Z6538,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u124 Z2707 124),(R Z7247 u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u65 Z207 65),Z3830,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1163,(R (R Z5588 u32 32) u96 96),Z1163,Z1163⟩,⟨(R (R u103 Z2027 103) u104 104),Z6804,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2878,(R Z7410 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z525,(R (R Z4454 u32 32) u96 96),Z525,Z525⟩,⟨(R (R Z1338 u74 74) u122 122),Z5899,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z2238,Z6973,Z2238,Z2238⟩,⟨(R u124 Z3096 124),Z7575,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z736,(R Z4972 u48 48),Z736,Z736⟩,⟨Z1507,(R (R Z6270 u77 77) u104 104),Z1507,Z1507⟩,⟨(R u103 Z2447 103),(R (R Z7122 u74 74) u104 104),(R u103 Z2447 103),(R u103 Z2447 103)⟩,⟨Z3375,Z7743,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z987 4),Z5309,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1833 4),(R Z6600 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2740 117),(R Z7286 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z303 u39 39),Z3879,(R Z303 u39 39),(R Z303 u39 39)⟩,⟨Z1185,(R (R Z5616 u32 32) u96 96),Z1185,Z1185⟩,⟨(R u121 Z2119 121),(R Z6847 u64 64),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2918 57),(R Z7443 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4488 u48 48),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1375,Z6070,Z1375,Z1375⟩,⟨(R u124 Z2280 124),(R Z7021 u64 64),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7637 u104 104),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z5036 u48 48),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1569,Z6332,Z1569,Z1569⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7153 u74 74),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3425,Z7801,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3742,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),Z5357,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1903 117),(R Z6654 u104 104),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2757 53),(R Z7321 u77 77),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4138 u32 32) u86 86) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1239 57),(R (R (R Z5636 u32 32) u48 48) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2164,(R Z6899 u74 74),Z2164,Z2164⟩,⟨(R u121 Z2944 121),(R Z7477 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4622 u48 48),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1396,(R Z6130 u74 74),Z1396,Z1396⟩,⟨(R (R Z2346 u77 77) u110 110),(R (R Z7053 u74 74) u77 77),(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨Z3245,Z7671,Z3245,Z3245⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5102 u32 32) u86 86) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1602 u96 96),(R Z6398 u64 64),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R Z2610 u122 122),(R (R Z7182 u77 77) u104 104),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3493,(R Z7832 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3787,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1100,(R Z5447 u48 48),Z1100,Z1100⟩,⟨Z1969,(R Z6725 u104 104),Z1969,Z1969⟩,⟨(R u53 Z2817 53),(R Z7368 u77 77),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4422 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,(R Z5691 u48 48),Z1288,Z1288⟩,⟨Z2219,(R (R Z6926 u77 77) u104 104),Z2219,Z2219⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7521 u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z710,(R Z4904 u86 86),Z710,Z710⟩,⟨Z1469,Z6193,Z1469,Z1469⟩,⟨Z2430,(R Z7093 u74 74),Z2430,Z2430⟩,⟨(R Z3314 u96 96),Z7710,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨Z905,(R Z5188 u86 86),Z905,Z905⟩,⟨Z1743,(R Z6470 u104 104),Z1743,Z1743⟩,⟨Z2667,Z7208,Z2667,Z2667⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z966,Z5277,Z966,Z966⟩,⟨Z1799,(R Z6545 u104 104),Z1799,Z1799⟩,⟨(R u53 Z2721 53),(R Z7256 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z225 u77 77),Z3837,(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1167,(R (R Z5592 u32 32) u96 96),Z1167,Z1167⟩,⟨Z2046,Z6820,Z2046,Z2046⟩,⟨Z2894,Z7423,Z2894,Z2894⟩⟩,⟨⟨Z538,(R (R Z4463 u32 32) u96 96),Z538,Z538⟩,⟨Z1346,(R Z6006 u104 104),Z1346,Z1346⟩,⟨Z2242,Z6977,Z2242,Z2242⟩,⟨(R u124 (R Z3100 u122 122) 124),Z7586,(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩⟩,⟨⟨Z740,(R (R Z4981 u32 32) u96 96),Z740,Z740⟩,⟨(R (R Z1526 u14 14) u32 32),Z6298,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2490,(R Z7132 u74 74),Z2490,Z2490⟩,⟨Z3384,(R Z7756 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3718,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5320 u48 48),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1838 4),Z6610,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2744 117),(R Z7295 u77 77),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z310,Z3883,Z310,Z310⟩,⟨Z1198,(R (R Z5621 u32 32) u96 96),Z1198,Z1198⟩,⟨(R u121 Z2126 121),(R Z6869 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2927 57),(R Z7452 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4512,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1379,Z6082,Z1379,Z1379⟩,⟨(R u124 Z2285 124),Z7034,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R (R Z3205 u110 110) u122 122),(R Z7642 u64 64),(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R Z5057 u86 86),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1590,(R Z6348 u64 64),Z1590,Z1590⟩,⟨Z2560,(R (R Z7161 u74 74) u104 104),Z2560,Z2560⟩,⟨Z3441,(R (R Z7807 u64 64) u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3750,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u117 Z1065 117),(R Z5397 u48 48),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z6668 u104 104),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2762 53),(R (R Z7337 u77 77) u104 104),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4204 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1253 57),(R (R Z5642 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R Z2187 u74 74) u110 110) u122 122),Z6904,(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R (R Z2187 u74 74) u110 110) u122 122)⟩,⟨(R u57 Z2953 57),(R Z7488 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4630,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z6142 u74 74),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u46 Z2356 46),(R (R (R Z7062 u74 74) u77 77) u104 104),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3260,(R Z7676 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5119 u32 32) u86 86) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1663 1),Z6414,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,Z7191,Z2634,Z2634⟩,⟨Z3501,(R (R Z7842 u64 64) u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3795,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1134,(R (R Z5511 u32 32) u96 96),Z1134,Z1134⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6737 u74 74),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u117 Z2834 117),(R (R Z7382 u64 64) u77 77),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z436 u74 74) u77 77),(R (R Z4432 u32 32) u96 96),(R (R Z436 u74 74) u77 77),(R (R Z436 u74 74) u77 77)⟩,⟨Z1301,(R Z5772 u48 48),Z1301,Z1301⟩,⟨Z2223,Z6937,Z2223,Z2223⟩,⟨(R u121 Z3037 121),(R Z7538 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z714,Z4921,Z714,Z714⟩,⟨Z1473,Z6202,Z1473,Z1473⟩,⟨Z2434,(R Z7102 u74 74),Z2434,Z2434⟩,⟨Z3325,(R Z7720 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z5209 u32 32) u96 96),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1750,(R Z6492 u64 64),Z1750,Z1750⟩,⟨Z2678,Z7215,Z2678,Z2678⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z970,Z5290,Z970,Z970⟩,⟨(R u103 Z1808 103),Z6561,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2729 53),(R Z7266 u104 104),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3861,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1175,(R (R Z5597 u32 32) u96 96),Z1175,Z1175⟩,⟨(R Z2056 u48 48),Z6824,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R Z2906 u104 104),(R Z7428 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z544,(R (R Z4467 u32 32) u96 96),Z544,Z544⟩,⟨Z1363,Z6034,Z1363,Z1363⟩,⟨(R (R Z2268 u48 48) u60 60),(R Z6986 u104 104),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3105,Z7597,Z3105,Z3105⟩⟩,⟨⟨Z750,(R (R Z4985 u32 32) u96 96),Z750,Z750⟩,⟨(R u78 Z1545 78),Z6309,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2503 u110 110),(R (R Z7139 u74 74) u104 104),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3412,(R Z7767 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3727,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z5343 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1859 68),(R Z6626 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2749 117),(R (R Z7301 u77 77) u104 104),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u103 Z322 103),(R (R Z4070 u32 32) u96 96),(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1215,(R (R Z5626 u32 32) u96 96),Z1215,Z1215⟩,⟨(R u46 Z2137 46),Z6876,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u121 Z2936 121),(R Z7460 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4584,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1387,(R Z6100 u64 64),Z1387,Z1387⟩,⟨(R u46 Z2299 46),(R Z7038 u74 74),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3211,(R Z7651 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z788 78),(R Z5068 u86 86),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1594,Z6361,Z1594,Z1594⟩,⟨Z2583,(R Z7170 u74 74),Z2583,Z2583⟩,⟨Z3469,(R Z7817 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3757,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1077,(R (R Z5431 u32 32) u96 96),Z1077,Z1077⟩,⟨Z1924,Z6682,Z1924,Z1924⟩,⟨(R u117 Z2782 117),(R (R Z7342 u64 64) u77 77),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4266,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1270 121),(R (R Z5649 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2196,Z6910,Z2196,Z2196⟩,⟨Z2999,Z7501,Z2999,Z2999⟩⟩,⟨⟨(R (R u78 (R Z702 u77 77) 78) u110 110),Z4644,(R (R u78 (R Z702 u77 77) 78) u110 110),(R (R u78 (R Z702 u77 77) 78) u110 110)⟩,⟨(R u124 Z1424 124),(R Z6162 u74 74),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2401,(R Z7071 u74 74),Z2401,Z2401⟩,⟨Z3292,(R Z7686 u64 64),Z3292,Z3292⟩⟩,⟨⟨Z882,(R (R (R Z5123 u32 32) u86 86) u96 96),Z882,Z882⟩,⟨(R u65 Z1700 65),(R Z6428 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2648,Z7195,Z2648,Z2648⟩,Z3527⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3801,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1151,(R (R Z5515 u32 32) u96 96),Z1151,Z1151⟩,⟨(R u103 Z2016 103),Z6752,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R (R Z7387 u64 64) u77 77) u104 104),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R Z465 u14 14),(R (R Z4440 u32 32) u96 96),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1310,(R Z5801 u48 48),Z1310,Z1310⟩,⟨Z2228,Z6944,Z2228,Z2228⟩,⟨(R u121 Z3041 121),(R Z7552 u104 104),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z718,Z4933,Z718,Z718⟩,⟨Z1484,Z6216,Z1484,Z1484⟩,⟨(R u103 Z2438 103),(R Z7107 u74 74),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3351,(R Z7731 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z938,Z5231,Z938,Z938⟩,⟨Z1761,Z6506,Z1761,Z1761⟩,⟨(R Z2692 u60 60),Z7229,(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3594,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z950,(R (R Z5239 u32 32) u96 96),Z950,Z950⟩,⟨(R Z1787 u39 39),(R Z6532 u64 64),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u124 Z2701 124),(R Z7237 u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u1 Z180 1),Z3827,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1158,(R Z5566 u48 48),Z1158,Z1158⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z6773 u77 77) u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2859,Z7399,Z2859,Z2859⟩⟩,⟨⟨Z515,(R (R Z4446 u32 32) u96 96),Z515,Z515⟩,⟨Z1325,(R Z5822 u48 48),Z1325,Z1325⟩,⟨Z2235,Z6959,Z2235,Z2235⟩,⟨(R u124 Z3087 124),(R Z7566 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z723,(R (R Z4953 u32 32) u96 96),Z723,Z723⟩,⟨(R Z1499 u77 77),(R Z6250 u77 77),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u103 Z2444 103),(R Z7115 u74 74),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3359,Z7738,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z982 4),Z5302,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1827 4),Z6570,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2737 117),(R Z7281 u104 104),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z277 u86 86),Z3875,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1180,(R (R Z5612 u32 32) u96 96),Z1180,Z1180⟩,⟨(R u121 Z2112 121),Z6837,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2911 u104 104),Z7436,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u4 Z554 4),Z4482,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1372,Z6050,Z1372,Z1372⟩,⟨(R u124 Z2276 124),(R Z7008 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7625,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z755 u77 77),(R Z4995 u48 48),(R Z755 u77 77),(R Z755 u77 77)⟩,⟨Z1566,(R Z6326 u104 104),Z1566,Z1566⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7150 u74 74),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3420,(R (R Z7786 u64 64) u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3737,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1018,(R (R Z5348 u32 32) u96 96),Z1018,Z1018⟩,⟨(R u53 Z1888 53),Z6646,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2754 53),(R Z7318 u77 77),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4114,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1233 u96 96),(R (R (R Z5632 u32 32) u48 48) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2151,(R Z6886 u74 74),Z2151,Z2151⟩,⟨(R u121 Z2941 121),(R Z7473 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z618,Z4600,Z618,Z618⟩,⟨Z1392,(R Z6122 u74 74),Z1392,Z1392⟩,⟨(R Z2342 u110 110),(R Z7048 u74 74),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3237,(R Z7666 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u1 Z814 1),(R Z5076 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1599,(R Z6378 u104 104),Z1599,Z1599⟩,⟨Z2605,(R Z7178 u77 77),Z2605,Z2605⟩,⟨Z3488,Z7825,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3783,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1097,(R (R Z5439 u32 32) u96 96),Z1097,Z1097⟩,⟨(R u46 Z1939 46),(R Z6710 u64 64),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2807 53),(R Z7359 u77 77),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4370 u32 32) u96 96),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R u121 Z1279 121),Z5681,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2215,(R Z6920 u77 77),Z2215,Z2215⟩,⟨(R u57 Z3014 57),Z7512,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z707,(R Z4670 u48 48),Z707,Z707⟩,⟨(R Z1441 u96 96),Z6174,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R Z2423 u39 39) u48 48),(R Z7083 u74 74),(R (R Z2423 u39 39) u48 48),(R (R Z2423 u39 39) u48 48)⟩,⟨(R u124 Z3302 124),Z7703,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z892,(R (R Z5165 u48 48) u86 86),Z892,Z892⟩,⟨Z1734,Z6450,Z1734,Z1734⟩,⟨Z2663,(R Z7201 u64 64),Z2663,Z2663⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3613,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z958,(R (R Z5243 u32 32) u96 96),Z958,Z958⟩,⟨(R Z1791 u39 39),Z6540,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u124 Z2709 124),Z7248,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u65 Z208 65),Z3832,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1164,(R (R Z5589 u32 32) u96 96),Z1164,Z1164⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6805 u64 64),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R Z2880 u64 64),Z7411,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z531,(R (R Z4456 u32 32) u96 96),Z531,Z531⟩,⟨(R (R Z1339 u74 74) u122 122),Z5914,(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨Z2239,Z6974,Z2239,Z2239⟩,⟨(R u124 Z3097 124),Z7576,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z737,Z4975,Z737,Z737⟩,⟨Z1509,(R Z6276 u77 77),Z1509,Z1509⟩,⟨Z2450,(R Z7126 u74 74),Z2450,Z2450⟩,⟨Z3376,(R Z7747 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3692,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z989 4),Z5312,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1834 4),Z6602,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2741 117),Z7290,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z304 u39 39),Z3880,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1186,(R (R Z5617 u32 32) u96 96),Z1186,Z1186⟩,⟨(R u121 Z2121 121),Z6860,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2920 57),Z7444,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4490,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1376,Z6074,Z1376,Z1376⟩,⟨Z2281,(R Z7022 u104 104),Z2281,Z2281⟩,⟨Z3158,Z7638,Z3158,Z3158⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z5040 u48 48),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1571,Z6342,Z1571,Z1571⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7157 u64 64) u74 74),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3427,(R Z7803 u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3743,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5383 u48 48),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1905 117),(R Z6656 u104 104),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2758 53),(R Z7332 u77 77),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4140 u32 32) u86 86) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1242 57),(R (R (R Z5637 u32 32) u48 48) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z6900 u64 64) u74 74),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R (R u121 Z2945 121) u122 122),(R (R Z7478 u64 64) u104 104),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R Z622 u14 14),(R Z4624 u48 48),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1397,(R Z6132 u74 74),Z1397,Z1397⟩,⟨(R Z2347 u77 77),(R (R Z7055 u74 74) u77 77),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3247,(R Z7672 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5115 u32 32) u86 86) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1603 u96 96),Z6402,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2611 u122 122),(R Z7186 u77 77),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3495,(R Z7835 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3789,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1101,Z5449,Z1101,Z1101⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6730 u64 64),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u53 Z2819 53),(R (R Z7369 u64 64) u77 77),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4429 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1293,(R Z5761 u48 48),Z1293,Z1293⟩,⟨Z2220,(R Z6929 u77 77),Z2220,Z2220⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7522,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z711,(R (R (R Z4908 u32 32) u86 86) u96 96),Z711,Z711⟩,⟨Z1470,Z6194,Z1470,Z1470⟩,⟨Z2431,(R (R Z7094 u64 64) u74 74),Z2431,Z2431⟩,⟨Z3317,(R Z7711 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R Z911 u86 86),(R (R Z5195 u32 32) u96 96),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1744,Z6484,Z1744,Z1744⟩,⟨Z2669,(R Z7209 u104 104),Z2669,Z2669⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z967,Z5283,Z967,Z967⟩,⟨(R u103 Z1802 103),Z6549,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2725 53),(R Z7259 u104 104),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z228,Z3839,Z228,Z228⟩,⟨Z1169,(R (R Z5593 u32 32) u96 96),Z1169,Z1169⟩,⟨(R (R Z2052 u39 39) u48 48),Z6821,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨Z2898,Z7425,Z2898,Z2898⟩⟩,⟨⟨Z540,(R (R Z4464 u32 32) u96 96),Z540,Z540⟩,⟨Z1347,(R Z6026 u64 64),Z1347,Z1347⟩,⟨(R Z2264 u48 48),Z6979,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u124 (R Z3101 u122 122) 124),(R Z7587 u64 64),(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨Z741,(R (R Z4982 u32 32) u96 96),Z741,Z741⟩,⟨(R u78 Z1532 78),Z6300,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2499,(R Z7135 u74 74),Z2499,Z2499⟩,⟨Z3385,(R Z7757 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3719,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z5327 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1848 68),Z6612,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2745 117),(R Z7297 u77 77),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u103 Z316 103),Z3884,(R u103 Z316 103),(R u103 Z316 103)⟩,⟨(R Z1203 u32 32),(R (R Z5623 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2128 121),(R Z6871 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2928 57),(R Z7455 u104 104),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4556,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1381,Z6084,Z1381,Z1381⟩,⟨(R u124 Z2287 124),(R Z7035 u64 64),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R Z3206 u122 122),Z7643,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z5060 u32 32) u86 86) u96 96),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1591,Z6350,Z1591,Z1591⟩,⟨Z2576,(R (R (R Z7162 u64 64) u74 74) u104 104),Z2576,Z2576⟩,⟨Z3443,Z7810,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3753,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1067 117),(R Z5402 u48 48),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R (R Z6670 u64 64) u104 104),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2763 53),(R Z7338 u77 77),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4262 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1254 57),(R (R Z5645 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R (R Z2188 u74 74) u110 110) u122 122),Z6905,(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R (R Z2188 u74 74) u110 110) u122 122)⟩,⟨(R u57 Z2954 57),Z7492,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 (R (R Z699 u74 74) u77 77) 78),Z4632,(R u78 (R (R Z699 u74 74) u77 77) 78),(R u78 (R (R Z699 u74 74) u77 77) 78)⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R Z6146 u74 74) u104 104),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u46 Z2365 46),(R (R Z7066 u74 74) u77 77),(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3261,(R (R Z7677 u64 64) u104 104),Z3261,Z3261⟩⟩,⟨⟨Z859,(R (R (R (R Z5120 u32 32) u48 48) u86 86) u96 96),Z859,Z859⟩,⟨(R u65 Z1689 65),Z6416,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2635,Z7192,Z2635,Z2635⟩,⟨Z3503,(R Z7848 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3797,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1135,(R (R Z5512 u32 32) u96 96),Z1135,Z1135⟩,⟨(R Z1975 u110 110),(R (R Z6742 u74 74) u104 104),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z7383 u77 77) u104 104),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4434 u32 32) u96 96),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1302,(R Z5773 u48 48),Z1302,Z1302⟩,⟨Z2224,Z6938,Z2224,Z2224⟩,⟨(R u121 Z3038 121),(R Z7545 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z715,(R (R Z4924 u32 32) u96 96),Z715,Z715⟩,⟨Z1474,Z6206,Z1474,Z1474⟩,⟨(R u103 Z2435 103),(R Z7104 u74 74),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3331,(R Z7721 u104 104),Z3331,Z3331⟩⟩,⟨⟨(R Z916 u86 86),(R Z5215 u48 48),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1752,Z6493,Z1752,Z1752⟩,⟨Z2689,(R Z7221 u104 104),Z2689,Z2689⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z973 4),Z5291,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1815,Z6562,Z1815,Z1815⟩,⟨(R u53 Z2731 53),(R Z7271 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3866,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1176,(R (R Z5608 u32 32) u96 96),Z1176,Z1176⟩,⟨Z2083,Z6826,Z2083,Z2083⟩,⟨Z2907,Z7429,Z2907,Z2907⟩⟩,⟨⟨Z545,(R (R Z4468 u32 32) u96 96),Z545,Z545⟩,⟨Z1364,(R Z6038 u77 77),Z1364,Z1364⟩,⟨Z2269,Z6990,Z2269,Z2269⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7599 u104 104),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z751,(R (R Z4987 u32 32) u96 96),Z751,Z751⟩,⟨(R (R Z1548 u86 86) u96 96),Z6310,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z7140 u74 74),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3413,(R Z7768 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3729,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z5344 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1860 68),(R Z6628 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2750 117),(R Z7304 u77 77),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u103 Z323 103),Z4088,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1218,(R (R Z5627 u32 32) u96 96),Z1218,Z1218⟩,⟨(R u46 Z2143 46),(R Z6877 u64 64),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z2937 121),(R Z7462 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4586,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1388,(R (R Z6106 u74 74) u77 77),Z1388,Z1388⟩,⟨(R u46 Z2304 46),(R Z7040 u74 74),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R Z3232 u64 64),(R Z7659 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z797 78),(R Z5069 u86 86),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1595,Z6362,Z1595,Z1595⟩,⟨Z2585,(R (R Z7171 u64 64) u74 74),Z2585,Z2585⟩,⟨Z3470,(R Z7818 u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3775,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1087,(R (R Z5433 u32 32) u96 96),Z1087,Z1087⟩,⟨Z1928,Z6684,Z1928,Z1928⟩,⟨(R u117 Z2784 117),(R (R Z7347 u77 77) u104 104),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4287 u48 48),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1271 121),(R (R Z5652 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2198,(R Z6911 u104 104),Z2198,Z2198⟩,⟨(R u57 Z3010 57),(R Z7506 u104 104),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R u78 (R (R Z703 u74 74) u77 77) 78) u110 110),Z4646,(R (R u78 (R (R Z703 u74 74) u77 77) 78) u110 110),(R (R u78 (R (R Z703 u74 74) u77 77) 78) u110 110)⟩,⟨(R u124 Z1429 124),(R Z6164 u74 74),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2413,(R (R Z7076 u74 74) u104 104),Z2413,Z2413⟩,⟨Z3293,(R Z7687 u64 64),Z3293,Z3293⟩⟩,⟨⟨Z885,(R (R (R Z5125 u32 32) u86 86) u96 96),Z885,Z885⟩,⟨(R u65 Z1703 65),Z6430,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2649,(R Z7196 u104 104),Z2649,Z2649⟩,Z3530⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3803,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1153,(R (R Z5516 u32 32) u96 96),Z1153,Z1153⟩,⟨(R u103 Z2018 103),(R Z6758 u104 104),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2845 117),(R Z7390 u77 77),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z466 u14 14),(R (R (R Z4441 u32 32) u48 48) u96 96),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1313,Z5809,Z1313,Z1313⟩,⟨Z2230,(R Z6945 u64 64),Z2230,Z2230⟩,⟨(R u124 Z3083 124),(R Z7554 u104 104),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z719,Z4935,Z719,Z719⟩,⟨Z1495,Z6222,Z1495,Z1495⟩,⟨Z2440,(R Z7109 u74 74),Z2440,Z2440⟩,⟨Z3352,(R Z7732 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z940,Z5233,Z940,Z940⟩,⟨Z1762,(R Z6510 u104 104),Z1762,Z1762⟩,⟨Z2693,Z7230,Z2693,Z2693⟩,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3595,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z952,(R (R (R Z5240 u32 32) u48 48) u96 96),Z952,Z952⟩,⟨(R Z1788 u39 39),Z6533,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u124 Z2703 124),(R Z7242 u104 104),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u1 Z186 1),Z3828,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1160,(R Z5571 u48 48),Z1160,Z1160⟩,⟨(R (R u103 Z2025 103) u104 104),Z6794,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2866,(R Z7405 u104 104),Z2866,Z2866⟩⟩,⟨⟨Z517,(R (R Z4450 u32 32) u96 96),Z517,Z517⟩,⟨(R Z1336 u122 122),(R Z5843 u48 48),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2236,(R Z6970 u64 64),Z2236,Z2236⟩,⟨(R u124 Z3088 124),Z7567,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z724,(R Z4959 u48 48),Z724,Z724⟩,⟨Z1500,(R Z6253 u77 77),Z1500,Z1500⟩,⟨(R u103 Z2445 103),(R Z7116 u74 74),(R u103 Z2445 103),(R u103 Z2445 103)⟩,⟨Z3372,Z7739,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3689,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z984 4),Z5305,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1828 4),(R Z6578 u104 104),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2738 117),(R (R Z7282 u64 64) u104 104),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z281,Z3876,Z281,Z281⟩,⟨Z1181,(R (R Z5613 u32 32) u96 96),Z1181,Z1181⟩,⟨(R u121 Z2115 121),(R Z6838 u64 64),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2914 57),(R Z7438 u104 104),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4484,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1373,Z6058,Z1373,Z1373⟩,⟨(R u124 Z2278 124),(R Z7015 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7632 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z757 u77 77),(R Z5022 u48 48),(R Z757 u77 77),(R Z757 u77 77)⟩,⟨Z1567,(R Z6328 u104 104),Z1567,Z1567⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7151 u64 64) u74 74),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3422,(R Z7795 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3739,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,(R (R Z5350 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u53 Z1891 53),(R Z6650 u64 64),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2755 53),(R (R Z7319 u64 64) u77 77),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4118,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R (R Z5633 u32 32) u48 48) u96 96),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u46 Z2154 46),(R Z6889 u74 74),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2942 121),(R Z7474 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z619,Z4614,Z619,Z619⟩,⟨Z1393,(R Z6126 u74 74),Z1393,Z1393⟩,⟨(R (R Z2344 u77 77) u110 110),(R Z7051 u74 74),(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨Z3243,(R Z7667 u104 104),Z3243,Z3243⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5089 u32 32) u86 86) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1600 u96 96),Z6382,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2607 u122 122),(R Z7179 u77 77),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3489,Z7830,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3784,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1098,(R (R Z5441 u32 32) u96 96),Z1098,Z1098⟩,⟨(R u46 Z1942 46),(R Z6712 u64 64),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2808 53),(R (R Z7361 u64 64) u77 77),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z387,Z4374,Z387,Z387⟩,⟨(R u121 Z1280 121),(R Z5687 u48 48),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2216,(R Z6923 u77 77),Z2216,Z2216⟩,⟨(R u57 Z3015 57),(R Z7516 u104 104),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z708,(R Z4672 u48 48),Z708,Z708⟩,⟨Z1447,Z6176,Z1447,Z1447⟩,⟨(R (R Z2425 u39 39) u48 48),(R Z7087 u74 74),(R (R Z2425 u39 39) u48 48),(R (R Z2425 u39 39) u48 48)⟩,⟨Z3304,(R Z7704 u64 64),Z3304,Z3304⟩⟩,⟨⟨Z894,(R (R Z5176 u48 48) u86 86),Z894,Z894⟩,⟨Z1736,Z6453,Z1736,Z1736⟩,⟨Z2665,Z7202,Z2665,Z2665⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z961,(R (R Z5245 u32 32) u96 96),Z961,Z961⟩,⟨(R u103 Z1796 103),Z6541,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u124 Z2710 124),(R Z7251 u104 104),(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u65 Z213 65),Z3833,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1165,(R (R Z5590 u32 32) u96 96),Z1165,Z1165⟩,⟨(R u103 Z2029 103),Z6807,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2881 u64 64),Z7415,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z532,(R (R Z4461 u32 32) u96 96),Z532,Z532⟩,⟨(R (R Z1340 u74 74) u122 122),Z5989,(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨Z2240,Z6975,Z2240,Z2240⟩,⟨(R u124 Z3098 124),(R Z7577 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z738,Z4977,Z738,Z738⟩,⟨Z1518,(R Z6286 u77 77),Z1518,Z1518⟩,⟨Z2486,(R (R Z7127 u64 64) u74 74),Z2486,Z2486⟩,⟨Z3380,(R Z7753 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3694,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z990 4),(R (R Z5314 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1836 4),(R Z6606 u104 104),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2742 117),(R Z7291 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z306 u39 39),Z3881,(R Z306 u39 39),(R Z306 u39 39)⟩,⟨Z1192,(R (R (R Z5618 u32 32) u48 48) u96 96),Z1192,Z1192⟩,⟨(R u121 Z2123 121),(R Z6862 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2921 57),(R Z7447 u104 104),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4508,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1377,(R Z6078 u104 104),Z1377,Z1377⟩,⟨(R u124 Z2282 124),(R Z7025 u104 104),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R Z3180 u64 64),Z7640,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u32 32) u48 48),(R Z5041 u48 48),(R (R (R Z781 u14 14) u32 32) u48 48),(R (R (R Z781 u14 14) u32 32) u48 48)⟩,⟨Z1572,Z6344,Z1572,Z1572⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7158 u74 74) u104 104),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3428,(R Z7805 u104 104),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3745,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1062 117),Z5386,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1907 117),(R Z6662 u104 104),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2759 53),(R Z7333 u77 77),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4142 u86 86),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1245 57),(R (R Z5639 u32 32) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),(R Z6901 u77 77),(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,⟨(R u57 Z2951 57),Z7481,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z623 u14 14),Z4626,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R Z1415 u32 32),(R Z6134 u74 74),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u46 Z2353 46),(R (R Z7056 u74 74) u77 77),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3258,(R Z7673 u104 104),Z3258,Z3258⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5117 u32 32) u86 86) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1604 u96 96),Z6409,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2613,(R (R Z7187 u64 64) u77 77),Z2613,Z2613⟩,⟨Z3498,(R Z7840 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3793,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1102,(R Z5493 u48 48),Z1102,Z1102⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6734 u74 74),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u53 Z2821 53),(R (R Z7376 u64 64) u77 77),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4430 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1299,(R Z5768 u48 48),Z1299,Z1299⟩,⟨Z2221,(R (R Z6931 u64 64) u77 77),Z2221,Z2221⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7528,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨Z712,(R Z4909 u86 86),Z712,Z712⟩,⟨Z1471,Z6196,Z1471,Z1471⟩,⟨(R u103 Z2432 103),(R Z7095 u74 74),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3319,(R Z7712 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R Z913 u86 86),Z5206,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1746,Z6486,Z1746,Z1746⟩,⟨Z2670,Z7213,Z2670,Z2670⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z968,(R Z5285 u48 48),Z968,Z968⟩,⟨(R u103 Z1803 103),Z6552,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2726 53),Z7263,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z244,Z3841,Z244,Z244⟩,⟨Z1172,(R (R Z5594 u32 32) u96 96),Z1172,Z1172⟩,⟨(R Z2053 u39 39),Z6822,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2900,Z7426,Z2900,Z2900⟩⟩,⟨⟨Z541,(R (R Z4465 u32 32) u96 96),Z541,Z541⟩,⟨Z1349,(R Z6028 u64 64),Z1349,Z1349⟩,⟨(R Z2266 u60 60),Z6980,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 (R Z3102 u122 122) 124),Z7595,(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨Z748,(R (R Z4983 u32 32) u96 96),Z748,Z748⟩,⟨Z1533,Z6302,Z1533,Z1533⟩,⟨(R (R Z2501 u104 104) u110 110),(R (R Z7136 u64 64) u74 74),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3386,(R (R Z7758 u64 64) u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3725,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z5340 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1853 68),Z6618,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2747 117),(R Z7298 u77 77),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u103 Z317 103),Z3886,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1205,(R (R Z5624 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2131,(R Z6872 u104 104),Z2131,Z2131⟩,⟨(R u57 Z2929 57),Z7458,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4560,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1384,Z6094,Z1384,Z1384⟩,⟨Z2290,(R Z7036 u64 64),Z2290,Z2290⟩,⟨(R (R Z3207 u110 110) u122 122),(R Z7646 u104 104),(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨(R u78 Z785 78),(R Z5063 u86 86),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1592,Z6354,Z1592,Z1592⟩,⟨Z2581,(R Z7165 u74 74),Z2581,Z2581⟩,⟨Z3445,(R Z7811 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3754,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1069 117),(R (R Z5418 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1914 117),(R (R Z6672 u64 64) u104 104),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2780 117),(R Z7340 u77 77),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4263 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1265 121),(R (R Z5646 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2189,Z6908,Z2189,Z2189⟩,⟨(R u57 Z2955 57),Z7499,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R u78 (R (R Z700 u74 74) u77 77) 78) u110 110),Z4634,(R (R u78 (R (R Z700 u74 74) u77 77) 78) u110 110),(R (R u78 (R (R Z700 u74 74) u77 77) 78) u110 110)⟩,⟨Z1422,(R (R Z6148 u74 74) u104 104),Z1422,Z1422⟩,⟨(R (R u46 (R Z2370 u14 14) 46) u48 48),(R (R (R Z7067 u64 64) u74 74) u77 77),(R (R u46 (R Z2370 u14 14) 46) u48 48),(R (R u46 (R Z2370 u14 14) 46) u48 48)⟩,⟨Z3263,Z7679,Z3263,Z3263⟩⟩,⟨⟨Z864,(R (R (R Z5121 u32 32) u86 86) u96 96),Z864,Z864⟩,⟨(R u65 Z1692 65),Z6418,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2639,Z7193,Z2639,Z2639⟩,⟨Z3505,(R Z7852 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3799,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1137,(R (R Z5513 u32 32) u96 96),Z1137,Z1137⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6746 u74 74),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u117 Z2836 117),(R (R Z7385 u77 77) u104 104),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4438 u32 32) u96 96),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1303,(R Z5789 u48 48),Z1303,Z1303⟩,⟨Z2225,(R Z6940 u104 104),Z2225,Z2225⟩,⟨(R u121 Z3039 121),(R Z7546 u104 104),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z716,Z4929,Z716,Z716⟩,⟨Z1475,(R Z6210 u104 104),Z1475,Z1475⟩,⟨(R u103 Z2436 103),(R Z7105 u74 74),(R u103 Z2436 103),(R u103 Z2436 103)⟩,⟨Z3337,(R (R Z7722 u64 64) u104 104),Z3337,Z3337⟩⟩,⟨⟨Z917,(R (R Z5222 u32 32) u96 96),Z917,Z917⟩,⟨Z1755,Z6494,Z1755,Z1755⟩,⟨(R Z2690 u60 60),Z7227,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3645,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z976 4),(R Z5296 u48 48),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1818,(R Z6565 u64 64),Z1818,Z1818⟩,⟨(R u53 Z2732 53),(R Z7272 u104 104),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z256 78),Z3868,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1177,(R (R Z5609 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u57 Z2086 57),Z6827,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2908 u104 104),Z7431,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z546,Z4476,Z546,Z546⟩,⟨Z1367,Z6042,Z1367,Z1367⟩,⟨(R u124 Z2271 124),Z6992,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7616,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z752 u77 77),(R (R Z4989 u32 32) u96 96),(R Z752 u77 77),(R Z752 u77 77)⟩,⟨Z1553,Z6318,Z1553,Z1553⟩,⟨(R (R Z2506 u104 104) u110 110),(R Z7143 u74 74),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨Z3415,Z7771,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3730,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),(R (R (R Z5345 u32 32) u48 48) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1864 68),(R Z6630 u104 104),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2751 117),(R Z7305 u77 77),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u103 Z327 103),Z4092,(R u103 Z327 103),(R u103 Z327 103)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5628 u32 32) u96 96),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2145,(R Z6883 u64 64),Z2145,Z2145⟩,⟨(R u121 Z2938 121),Z7466,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4590,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1389,(R Z6110 u74 74),Z1389,Z1389⟩,⟨Z2310,(R Z7041 u74 74),Z2310,Z2310⟩,⟨(R Z3233 u64 64),(R Z7661 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z799 78),(R Z5071 u86 86),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1596,Z6364,Z1596,Z1596⟩,⟨Z2598,(R (R Z7172 u64 64) u74 74),Z2598,Z2598⟩,⟨Z3471,(R Z7820 u104 104),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3776,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1088,(R (R Z5434 u32 32) u96 96),Z1088,Z1088⟩,⟨Z1931,(R Z6686 u64 64),Z1931,Z1931⟩,⟨(R u117 Z2785 117),(R Z7351 u77 77),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4310,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1274 121),(R Z5665 u48 48),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2207,Z6914,Z2207,Z2207⟩,⟨(R u57 Z3011 57),Z7509,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),Z4648,(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨(R u124 Z1430 124),(R (R Z6166 u64 64) u74 74),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2414,(R Z7077 u74 74),Z2414,Z2414⟩,⟨(R u124 Z3295 124),Z7695,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z887,(R (R (R Z5126 u32 32) u86 86) u96 96),Z887,Z887⟩,⟨Z1706,Z6432,Z1706,Z1706⟩,⟨Z2659,Z7197,Z2659,Z2659⟩,Z3531⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3806,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1155,(R (R Z5517 u32 32) u96 96),Z1155,Z1155⟩,⟨(R u103 Z2021 103),Z6762,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7395 u77 77),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z493,(R (R (R Z4442 u32 32) u48 48) u96 96),Z493,Z493⟩,⟨Z1314,(R Z5817 u48 48),Z1314,Z1314⟩,⟨Z2232,Z6947,Z2232,Z2232⟩,⟨(R u124 Z3084 124),(R Z7555 u104 104),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z720,Z4936,Z720,Z720⟩,⟨(R Z1496 u77 77),Z6226,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u103 Z2441 103),(R Z7111 u74 74),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3353,Z7733,Z3353,Z3353⟩⟩,⟨⟨Z941,(R (R Z5235 u32 32) u96 96),Z941,Z941⟩,⟨Z1763,(R Z6512 u104 104),Z1763,Z1763⟩,⟨(R u124 Z2694 124),(R Z7232 u104 104),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3589⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32286 ok32286)
